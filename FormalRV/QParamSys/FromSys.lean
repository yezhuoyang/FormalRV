/-
  FormalRV.QParamSys.FromSys
  ──────────────────────────
  **`sys_def name from "…/f.sysprog"` — DECLARE A CONSTANT AS THE PARSE OF A LISTING.**

  The system layer's analogue of `qec_def` (`QParamQEC/FromSys.lean`'s sibling), `qppm_file_def` and
  `qparmspec_def`, and it exists for the same reason all of those do: **the obligation must BE the
  parse.**  Until this command existed, a Lean statement about `DJ.sysprog` could only be a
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
deriving instance Lean.ToExpr for CReg
deriving instance Lean.ToExpr for RecordBand
deriving instance Lean.ToExpr for Reg
deriving instance Lean.ToExpr for Site
deriving instance Lean.ToExpr for SysOpKind
deriving instance Lean.ToExpr for SysOp
deriving instance Lean.ToExpr for SysProg
-- ⚠ `SysGadget` MENTIONS `SysProg`, so it must be derived AFTER it — `deriving instance` resolves
--   in declaration order and a gadget table is a `List SysGadget`.
deriving instance Lean.ToExpr for Totals
deriving instance Lean.ToExpr for SysGadget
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
deriving instance DecidableEq for Totals
deriving instance DecidableEq for SysGadget
deriving instance DecidableEq for StructureEvent

/-- `sys_def name from "FormalRV/Examples/DJ/DJ.sysprog"` — declare `name : SysFile` AS THE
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
compare it — would put half a megabyte of `GE2021.sysprog` into the build for a check that only
ever needs to run once, at the moment the file is read. -/

/-- The lines a listing's program occupies.  ⚠ Uses `Parser.isBodyLine` rather than repeating the
predicate: a second copy that drifted would make a listing fail to round-trip against itself. -/
private def bodyLines (src : String) : List String :=
  -- ⚠⚠ `Parser.splitLines`, NOT `splitOn "\n"` — AND THIS EXACT BUG HAD ALREADY HAPPENED ONCE.
  --   `splitLines` is CRLF-tolerant and its own docstring records why: "a tool that rewrote a
  --   listing on Windows converted every line ending, and `#sys_roundtrip` then reported that the
  --   text differed while printing two lines that looked IDENTICAL".  This function bypassed it, so
  --   the check that exists to catch invisible differences was itself failing on one —
  --   `PhysExtraction_d3.sysprog` carries `\r` in its body and re-printed identically.
  Parser.significantLines src

namespace RoundTrip

structure Stats where
  lines : Nat := 0
  programOps : Nat := 0
  gadgetOps : Nat := 0
  gadgets : Nat := 0
  calls : Nat := 0
  loops : Nat := 0
  deriving BEq, Repr

/-- Acceptance binds the original parse to exact significant-line equality. -/
structure TextCertificate (src : String) where
  file : SysFile
  parsed : Parser.parseFile src = .ok file
  lines : Parser.significantLines src = Parser.significantLines (Parser.prettyFile file)

/-- The actual parser's factorization proves the full structural reparse result; it need
not be computed again, and no executable field is replaced by a count comparison. -/
theorem TextCertificate.reparse (certificate : TextCertificate src) :
    (Parser.parseFile (Parser.prettyFile certificate.file)).map Parser.programPart =
      .ok (Parser.programPart certificate.file) := by
  rw [← Parser.parseFile_same_lines src _ certificate.lines, certificate.parsed]
  rfl

def certifyText (src : String) : Except String (TextCertificate src) := do
  let f ← match parsed : Parser.parseFile src with
    | .error message => throw message
    | .ok file => pure (⟨file, parsed⟩ : {file // Parser.parseFile src = .ok file})
  let printed := Parser.prettyFile f.val
  let orig := bodyLines src
  let back := bodyLines printed
  if same : orig = back then
    return ⟨f.val, f.property, same⟩
  if orig.length != back.length then
    throw s!"re-printed {back.length} lines, source has {orig.length}"
  match (orig.zip back).find? (fun q ↦ q.1 != q.2) with
  | some (a, b) => throw s!"text differs\n  source: `{a}`\n  reprint: `{b}`"
  | none => throw "significant text differs"

/-- Check exact text once; `TextCertificate.reparse` supplies full structural fidelity. -/
def checkText (src : String) : Except String Stats := do
  let certificate ← certifyText src
  let f := certificate.file
  let gadgetOps := f.gadgets.flatMap (fun x ↦ Parser.opsOf x.body)
  return ⟨(bodyLines src).length, (Parser.opsOf f.body).length, gadgetOps.length,
    f.gadgets.length, Parser.countCallsOf f.body, Parser.countLoopsOf f.body⟩

/-- Only gadget bodies are discarded between checks. Their original header lines remain in
declaration order, so the ordinary parser still checks duplicates, self-calls, earlier-callee
lookup, argument counts, spans and declared capacities. This is a text regression check, not
a substitute for `sys_def` or a resource certificate. -/
def checkChunks (src : String) : Except String Stats := do
  let ls := bodyLines src
  let (preamble, rest) := ls.span fun l ↦
    Parser.indentOf l == 0 &&
      ((Parser.tr l).startsWith "params" || (Parser.tr l).startsWith "witness")
  let rec go (fuel : Nat) (remaining : List String) (headers : List String) (stats : Stats) :
      Except String Stats := do
    match fuel with
    | 0 => throw "chunk reader exhausted its line budget"
    | fuel + 1 =>
      match remaining with
      | [] =>
        -- An absent body must fail the same textual check as the whole-file path.
        let _ ← checkText (String.intercalate "\n" (preamble ++ headers))
        return stats
      | first :: tail =>
        if Parser.indentOf first == 0 && (Parser.tr first).startsWith "gadget " then
          let (body, later) := tail.span fun l ↦ Parser.indentOf l != 0
          let checked ← checkText (String.intercalate "\n"
            (preamble ++ headers ++ first :: body ++ ["skip"]))
          go fuel later (headers ++ [first, "  skip"])
            { stats with
              gadgetOps := stats.gadgetOps + checked.gadgetOps
              gadgets := stats.gadgets + 1 }
        else
          -- The entire remainder is one program. A late gadget/params/header cannot be
          -- hoisted into a fresh chunk and escape the ordinary top-level ordering check.
          let checked ← checkText (String.intercalate "\n" (preamble ++ headers ++ remaining))
          return { stats with
            programOps := checked.programOps
            calls := checked.calls
            loops := checked.loops }
  go (rest.length + 1) rest [] { lines := ls.length }

end RoundTrip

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
      let checked := if src.utf8ByteSize > 1000000 then
          RoundTrip.checkChunks src else RoundTrip.checkText src
      match checked with
      | .error message => throwError s!"#sys_roundtrip: {p} REFUSED — {message}"
      | .ok stats =>
        logInfo s!"✓ {p} round-trips: {stats.lines} lines, \
          {stats.programOps} program instructions, {stats.gadgetOps} in {stats.gadgets} gadgets, \
          {stats.calls} call sites, {stats.loops} loops"
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSys
