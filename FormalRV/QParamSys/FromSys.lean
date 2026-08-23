/-
  FormalRV.QParamSys.FromSys
  ──────────────────────────
  **`sys_def name from "…/f.sysprog"` — DECLARE A CONSTANT AS THE PARSE OF A LISTING.**

  The system layer's analogue of `qec_def` (`QParamQEC/FromSys.lean`'s sibling), `qppm_file_def` and
  `qparmspec_def`, and it exists for the same reason all of those do: **the obligation must BE the
  parse.**  Until this command existed, a Lean statement about `10_DJ.sysprog` could only be a
  statement about the `SysProg` term that PRINTED it — the file itself was never read back, so text
  and term could drift with nothing to detect it.

  ⚠ `addAndCompile`, NOT `addDecl` — `addDecl` installs for the kernel only, and every downstream
  `#guard` then fails with *"Failed to find LCNF signature"*.  Same hard-won detail as `qec_def`.

  ⚠⚠ **THE STALENESS TRAP.**  Editing a `.sysprog` changes nothing Lake tracks, so importers REPLAY
  and a stale `olean` answers.  After editing a listing, make a CONTENT change to the `.lean` that
  reads it before believing any build result.

  ⚠ THE `ToExpr` FOR `IdxExpr` IS IMPORTED, NOT RE-DERIVED.  `QParamQEC.FromQec` already declares
  it; deriving it a second time here would clash the moment any module imported both.  The import
  direction is the compilation direction anyway — `.qec` lowers to `.sysprog`.
-/
import FormalRV.QParamSys.Parser
import FormalRV.QParamQEC.FromQec
import Lean.Elab.Command

namespace FormalRV.QParamSys

open Lean Lean.Elab FormalRV.System.SysProg FormalRV.QParamSys.Parser

/-! ## Reflection instances.

⚠ Derived HERE rather than by editing `System/SysProg.lean`, which sits under 40+ downstream
modules; an instance may live anywhere, so it lives with the command that needs it. -/
deriving instance Lean.ToExpr for TimeUnit
deriving instance Lean.ToExpr for Time
deriving instance Lean.ToExpr for RecordBand
deriving instance Lean.ToExpr for Reg
deriving instance Lean.ToExpr for Site
deriving instance Lean.ToExpr for SysOpKind
deriving instance Lean.ToExpr for SysOp
deriving instance Lean.ToExpr for SysProg
deriving instance Lean.ToExpr for SysHeader
deriving instance Lean.ToExpr for SysFile

/-! ## Structural equality.

Needed by every `#guard` that compares a parse against an expected program — including the
round-trip.  ⚠ `SysOp` carries an `IdxExpr` list and a `Time`; both already decide. -/
deriving instance DecidableEq for Time
deriving instance DecidableEq for RecordBand
deriving instance DecidableEq for SysOpKind
deriving instance DecidableEq for SysOp
deriving instance DecidableEq for SysProg

/-- `sys_def name from "FormalRV/System/Exercises/10_DJ.sysprog"` — declare `name : SysFile` AS THE
PARSE of that listing.  A parse error, or a missing file, is an elaboration error. -/
syntax (name := sysDef) "sys_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab sysDef]
def elabSysDef : CommandElab := fun stx => do
  match stx with
  | `(sys_def $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO)
        (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseFile src with
      | .error e => throwError s!"sys_def: {p} REFUSED — {e}"
      | .ok f =>
          let val := toExpr f
          liftTermElabM do
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``SysFile
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-! ## ★★ THE TEXT-LEVEL FIDELITY CHECK, RUN AT BUILD TIME.

`sys_def` proves a listing PARSES.  It does not prove the parse is FAITHFUL — a reader that dropped
every clause it did not recognise would still bind a term.  This command closes that: it re-prints
what it read and demands the ORIGINAL CHARACTERS back, line for line.

⚠ Nothing is stored.  The alternative — carrying the source text in the `olean` so a `#guard` could
compare it — would put half a megabyte of `60_GE2021.sysprog` into the build for a check that only
ever needs to run once, at the moment the file is read. -/

/-- The lines a listing's program occupies.  ⚠ Uses `Parser.isBodyLine` rather than repeating the
predicate: a second copy that drifted would make a listing fail to round-trip against itself. -/
private def bodyLines (src : String) : List String :=
  (src.splitOn "\n").filter Parser.isBodyLine

/-- `#sys_roundtrip "…/f.sysprog"` — parse it, re-print it, and REFUSE unless the text comes back
character-identical and the re-parse yields the same tree. -/
syntax (name := sysRoundTrip) "#sys_roundtrip " str : command

open Lean.Elab.Command in
@[command_elab sysRoundTrip]
def elabSysRoundTrip : CommandElab := fun stx => do
  match stx with
  | `(#sys_roundtrip $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseFile src with
      | .error e => throwError s!"#sys_roundtrip: {p} REFUSED — {e}"
      | .ok f =>
        -- ⚠ `prettySafe`, not `pretty`: the latter overflows the stack on 60_GE2021.
        --   RoundTrip.lean pins the two equal on everything small enough to compare.
        let printed := Parser.prettySafe f.body
        let orig := bodyLines src
        let back := bodyLines printed
        -- (1) THE TEXT.  Line counts first, so a mismatch names a line rather than dumping a file.
        if orig.length != back.length then
          throwError s!"#sys_roundtrip: {p} re-printed {back.length} lines, source has {orig.length}"
        match (orig.zip back).find? (fun q => q.1 != q.2) with
        | some (a, b) => throwError s!"#sys_roundtrip: {p} text differs\n  source: `{a}`\n  reprint: `{b}`"
        | none =>
          -- (2) THE TREE.  Re-parsing the reprint must give the same program back.
          match Parser.parseProg printed with
          | .error e => throwError s!"#sys_roundtrip: {p} reprint does NOT parse — {e}"
          | .ok q =>
            -- ★ COMPARED AGAINST `f.body` DIRECTLY, NOT `seqNorm f.body`, AND THAT IS STRICTER.
            --   `seqNorm` is needed when the program came from somewhere else, because the listing
            --   cannot carry `seq` association.  Here `f.body` IS parser output, and `spine` builds
            --   a right-nested spine (loop bodies included), so it is already in normal form.
            -- ⚠ AND IT IS COMPARED AS A FLATTENED INSTRUCTION LIST PLUS A LOOP COUNT, not with
            --   `==` on the trees: the DERIVED `DecidableEq SysProg` recurses once per `seq` node
            --   and overflows the stack at 9,728 instructions.  `opsOf` is the shared worklist
            --   flattener; together the two comparisons fix every instruction, in order, and the
            --   loop structure around them.
            if Parser.opsOf q != Parser.opsOf f.body
                 || Parser.countLoopsOf q != Parser.countLoopsOf f.body then
              throwError s!"#sys_roundtrip: {p} reprint parses to a DIFFERENT program"
            else
              -- ⚠ `opsOf`, not `SysProg.nodes`: `nodes` is itself a per-node recursion and would
              --   overflow on exactly the listing this check exists to cover.
              logInfo s!"✓ {p} round-trips: {orig.length} lines, \n                {(Parser.opsOf f.body).length} instructions, {Parser.countLoopsOf f.body} loops"
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSys
