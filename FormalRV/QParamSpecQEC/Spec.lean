import FormalRV.QParamQEC.FromQec
-- Explicit, not inherited: §4's command reads the file itself, so the one file-inclusion meaning
--   this rail shares with the `.prog` rail must be named here rather than arrive by accident.
import FormalRV.QParamSpec.Core.SourceLoad

/-!
# Resource claims of `.qec` files and their check

This module lets a `.qec` file claim its own cost and holds it to that claim. `QECCost` and `costOf`
count the parsed program, `parseResource` and `declared` read the file's `resource` line, and
`specQECCostOK` checks every written key against the count; `resourceKeysPresent` lists the keys this
rail can check. The command `qec_resource_def` (`elabQecResourceDef`) declares the claim as the parse of
the file's own line.
-/

namespace FormalRV.QParamSpecQEC

open FormalRV.QEC.Kernel FormalRV.QParamQEC

/-! ## §1. The counted cost of a `.qec` program. -/

/-- The resource of a parsed `.qec` program.  Every field is a tree-walk over the statements the
parser produced — nothing here is declared, assumed, or transcribed. -/
structure QECCost where
  /-- Seams opened: one per `mergeOp`, `condMerge` **or** `mergeBatch`.  A batch is one seam —
  see `ppms` for the products it measures, and `stmtCost` for why this used to say otherwise. -/
  merges   : Nat
  /-- Logical Pauli products measured: 1 per `mergeOp`/`condMerge`, `ts.length` per
  `mergeBatch`.  This is the column a high-rate seam's width appears in; `merges` is not. -/
  ppms     : Nat
  /-- syndrome-extraction statements. -/
  extracts : Nat
  /-- decode statements. -/
  decodes  : Nat
  /-- patch allocations. -/
  allocs   : Nat
  /-- magic-state requests. -/
  magic    : Nat
  deriving DecidableEq, Repr

def QECCost.zero : QECCost := ⟨0, 0, 0, 0, 0, 0⟩

def QECCost.add (x y : QECCost) : QECCost :=
  ⟨x.merges + y.merges, x.ppms + y.ppms, x.extracts + y.extracts, x.decodes + y.decodes,
   x.allocs + y.allocs, x.magic + y.magic⟩

/-- One statement's contribution.  Field order: `merges, ppms, extracts, decodes, allocs, magic`.

**A `mergeBatch` is one merge, and the width goes in `ppms`.**  This arm used to read
`⟨tgts.length, …⟩` under a docstring asserting the opposite doctrine — *"`mergeBatch` contributes
one per target … counting the statement would price a batch as a single seam and make the whole
point of batching invisible in the number"*.  That flatly contradicted
`Kernel.Resource.stmtMerges`, which prices `.mergeBatch _ => 1` and is what
`QParamQEC.File.checkClaims` compares a `resource` line against: the same file would have needed
`merges: 1` on one rail and `merges: 3` on the other.  It was unreachable only because the ground
reader had no `mergeBatch` production at all, and it went live the moment that production landed.

The batching is visible — in the second column, which is the whole reason there are two.  Conflating
them into one number is what made the width unstatable in the first place. -/
def stmtCost : QECStmt → QECCost
  | .mergeOp _ _        => ⟨1, 1, 0, 0, 0, 0⟩
  | .condMerge _ _ _  => ⟨1, 1, 0, 0, 0, 0⟩
  | .mergeBatch tgts  => ⟨1, tgts.length, 0, 0, 0, 0⟩
  | .extract _ _        => ⟨0, 0, 1, 0, 0, 0⟩
  | .decode _ _         => ⟨0, 0, 0, 1, 0, 0⟩
  | .alloc _          => ⟨0, 0, 0, 0, 1, 0⟩
  | .magic _ _ _        => ⟨0, 0, 0, 0, 0, 1⟩
  | _                 => QECCost.zero

/-- **The read-off.**  Nothing is supplied; every field is counted. -/
def costOf : QecBody → QECCost
  | []     => QECCost.zero
  | s :: p => QECCost.add (stmtCost s) (costOf p)

/-! ## §2. The `resource` line, read off the same text.

The `.qec` parser skips `resource` (`ParserProgram.lean`) because this reader owns it — the same
two-reader split the `.prog` rail uses for its `define` column.  Skipped is not dropped: a file that
declares a wrong number is refused below. -/

/-- Strip a trailing comment. -/
private def noComment (s : String) : String := (s.splitOn "#").headD s

/-- Parse `resource { merges: 12, extracts: 12, ... }` into key/value text.  Tolerant of the block
being spread over lines: every `resource` line contributes its own pairs. -/
def parseResource (src : String) : List (String × Nat) :=
  -- `String.trim` yields a `String.Slice` in this toolchain, so every step is brought back to
  --   `String` explicitly.  Left implicit it type-errors deep inside the `filterMap`, far from the
  --   line that caused it.
  let tr : String → String := fun s => s.trimAscii.copy
  let ls : List String := (src.splitOn "\n").map (fun l => tr (noComment l))
  let bodies : List String := ls.filterMap (fun l =>
    if l.startsWith "resource" then
      let r := tr ((l.drop 8).toString)
      let r := if r.startsWith "{" then tr ((r.drop 1).toString) else r
      let r := if r.endsWith "}" then tr ((r.dropEnd 1).toString) else r
      some r
    else none)
  (bodies.flatMap (fun b => b.splitOn ",")).filterMap (fun kv =>
    match kv.splitOn ":" with
    | [k, v] => ((tr v).toNat?).map (fun n => (tr k, n))
    | _      => none)

/-! ## §3. The obligation. -/

/-- Look up a declared key. -/
def declared (rs : List (String × Nat)) (k : String) : Option Nat :=
  (rs.find? (fun p => p.1 == k)).map Prod.snd

/-- **Every key the file writes must equal what the program counts.**

A key the file does not write is not checked — so a file writing nothing passes.  That is why
`resourceKeysPresent` exists and why no file may be called "checked" without it. -/
def specQECCostOK (body : QecBody) (rs : List (String × Nat)) : Bool :=
  let c := costOf body
  let ok (k : String) (actual : Nat) : Bool :=
    match declared rs k with
    | some d => d == actual
    | none   => true
  ok "merges" c.merges && ok "ppms" c.ppms && ok "extracts" c.extracts && ok "decodes" c.decodes
    && ok "allocs" c.allocs && ok "magic" c.magic

/-- Which of the six keys the file actually writes.  The anti-vacuity companion: a file claiming
nothing satisfies `specQECCostOK` trivially.

**`ppmrank` is deliberately absent and must stay absent.**  `QParamQEC.File`'s rail carries it —
`dim⟨L⟩`, the honest operator count that a duplicated batch cannot inflate — but this rail's
`costOf : QecBody → QECCost` has no `env`, and `BatchRank.batchRank` is env-relative because two
syntactically different `IdxExpr`s can name the same site.  Feeding it `fun _ => 0` would be the
exact "an unbound name reads 0" trap.  So this list reports what this rail can actually check, and a
file wanting `ppmrank` checked must go through `File.checkClaims`. -/
def resourceKeysPresent (rs : List (String × Nat)) : List String :=
  (["merges", "ppms", "extracts", "decodes", "allocs", "magic"]).filter
    (fun k => (declared rs k).isSome)

/-! ## §4. The claim must be the file's own line — it was being transcribed.

`parseResource` (§2) had **zero callers**.  `Pins.lean` hand-wrote

    def djRes : List (String × Nat) := [("merges", 16), ("extracts", 46), …]

under a comment saying *"the declared numbers below are the ones written in `DJ.qec`"* — and
nothing checked that they were.  So the obligation compared a cost counted off the file against a
list typed by a human, and `DJ.qec:192`'s own `resource { … }` was read by nothing in the tree.
A file declaring `merges: 999` would have left every gate green.

That is the standing rule violated in the one place it is most expensive: this module's own header
claims *"the numbers are counted off the parsed program, never supplied"*.  True of the left
operand.  False of the right.

`qec_resource_def` closes it — the constant is the parse of the file's `resource` line, exactly as
`qec_def` is the parse of its program.  Both operands then come from the same bytes.

The staleness trap applies, as it does to `qec_def`: editing a `.qec` changes nothing Lake tracks,
so after such an edit make a content change to the reading `.lean` before believing any result. -/

-- A file-level `open`, not `open … in`: the latter scopes to the next declaration only, so the
--   elaborator below lost `toExpr`/`mkConst`/`throwUnsupportedSyntax`.  Same shape `FromQec.lean`
--   uses for `qec_def`.
open Lean Lean.Elab

/-- `qec_resource_def name from "…/f.qec"` — declare `name : List (String × Nat)` as the parse of
that file's `resource` line.  A missing file is an elaboration error; a file with no `resource` line
yields `[]`, which is exactly what `resourceKeysPresent` exists to make visible. -/
syntax (name := qecResourceDef) "qec_resource_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qecResourceDef]
def elabQecResourceDef : CommandElab := fun stx => do
  match stx with
  | `(qec_resource_def $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      let val := toExpr (parseResource src)
      liftTermElabM do
        Lean.addAndCompile (.defnDecl {
          name        := (← getCurrNamespace) ++ nm.getId
          levelParams := []
          type        := Lean.mkApp (mkConst ``List [Level.zero])
                           (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
                             (mkConst ``String) (mkConst ``Nat))
          value       := val
          hints       := .abbrev
          safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecQEC
