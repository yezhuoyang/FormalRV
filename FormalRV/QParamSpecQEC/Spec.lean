/-
  FormalRV.QParamSpecQEC.Spec
  ───────────────────────────
  **THE SPEC LANGUAGE OVER `QParamQEC` — what a `.qec` file may CLAIM about its own cost, and the
  check that holds it to it.**

  `QParamQEC` (the `.qec` language) already refuses a file that misstates its STRUCTURE: `[[n,k,d]]`
  against the constructed code, a merged block's `n` against its operands' data qubits, an `extract`
  range against `rounds × checks`, and the `program[q:,c:,anc:]` header against the body.  What it
  could not do is hold a file to a claim about its RESOURCE — `QParamQEC/ExampleCorpus.lean` says so
  in as many words:

  > ⚠ Binding a file only proves it PARSES to some statements.  The `resource` line does not exist
  > in the grammar yet, so nothing here checks a declared cost against a computed one — that is the
  > next piece of work, not a claim this file makes.

  This is that piece.  It is the `QParamQEC` analogue of `QParamSpecPPM/Spec.lean`, and it is built
  the same way, for the same reason: the numbers are COUNTED off the parsed program, never supplied.

  ## What a claim is worth here

  ⚠⚠ **AN ABSENT `resource` LINE PASSES VACUOUSLY**, exactly as it does at PPM.  `specQECCostOK` is
  a conjunction over the keys a file WRITES, so a file writing none satisfies it trivially.
  `resourceKeysPresent` is the companion that makes that visible, and no file should be quoted as
  checked without it.
-/
import FormalRV.QParamQEC.FromQec
-- ★ Explicit, not inherited: §4's command reads the file itself, so the one file-inclusion meaning
--   this rail shares with the `.prog` rail must be named here rather than arrive by accident.
import FormalRV.QParamSpec.Core.SourceLoad

namespace FormalRV.QParamSpecQEC

open FormalRV.QEC.Kernel FormalRV.QParamQEC

/-! ## §1. The counted cost of a `.qec` program. -/

/-- The resource of a parsed `.qec` program.  Every field is a TREE-WALK over the statements the
parser produced — nothing here is declared, assumed, or transcribed. -/
structure QECCost where
  /-- SEAMS opened: ONE per `mergeOp`, `condMerge` **or** `mergeBatch`.  ⚠ A batch is ONE seam —
  see `ppms` for the products it measures, and `stmtCost` for why this used to say otherwise. -/
  merges   : Nat
  /-- ★★ LOGICAL PAULI PRODUCTS MEASURED: 1 per `mergeOp`/`condMerge`, `ts.length` per
  `mergeBatch`.  This is the column a high-rate seam's WIDTH appears in; `merges` is not. -/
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

⚠⚠ **A `mergeBatch` IS ONE MERGE, AND THE WIDTH GOES IN `ppms`.**  This arm used to read
`⟨tgts.length, …⟩` under a docstring asserting the opposite doctrine — *"`mergeBatch` contributes
ONE PER TARGET … counting the statement would price a batch as a single seam and make the whole
point of batching invisible in the number"*.  That flatly CONTRADICTED
`Kernel.Resource.stmtMerges`, which prices `.mergeBatch _ => 1` and is what
`QParamQEC.File.checkClaims` compares a `resource` line against: the same file would have needed
`merges: 1` on one rail and `merges: 3` on the other.  It was unreachable only because the ground
reader had no `mergeBatch` production at all, and it went LIVE the moment that production landed.

The batching IS visible — in the SECOND column, which is the whole reason there are two.  Conflating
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

/-- **THE READ-OFF.**  Nothing is supplied; every field is counted. -/
def costOf : QecBody → QECCost
  | []     => QECCost.zero
  | s :: p => QECCost.add (stmtCost s) (costOf p)

/-! ## §2. The `resource` line, read off the same text.

⚠ The `.qec` PARSER skips `resource` (`ParserProgram.lean`) because THIS reader owns it — the same
two-reader split the `.prog` rail uses for its `define` column.  Skipped is not dropped: a file that
declares a wrong number is refused below. -/

/-- Strip a trailing comment. -/
private def noComment (s : String) : String := (s.splitOn "#").headD s

/-- Parse `resource { merges: 12, extracts: 12, ... }` into key/value text.  Tolerant of the block
being spread over lines: every `resource` line contributes its own pairs. -/
def parseResource (src : String) : List (String × Nat) :=
  -- ⚠ `String.trim` yields a `String.Slice` in this toolchain, so every step is brought back to
  --   `String` explicitly.  Left implicit it type-errors deep inside the `filterMap`, far from the
  --   line that caused it.
  let tr : String → String := fun s => s.trim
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

/-! ## §3. ★★ THE OBLIGATION. -/

/-- Look up a declared key. -/
def declared (rs : List (String × Nat)) (k : String) : Option Nat :=
  (rs.find? (fun p => p.1 == k)).map Prod.snd

/-- **EVERY KEY THE FILE WRITES MUST EQUAL WHAT THE PROGRAM COUNTS.**

⚠ A key the file does NOT write is not checked — so a file writing nothing passes.  That is why
`resourceKeysPresent` exists and why no file may be called "checked" without it. -/
def specQECCostOK (body : QecBody) (rs : List (String × Nat)) : Bool :=
  let c := costOf body
  let ok (k : String) (actual : Nat) : Bool :=
    match declared rs k with
    | some d => d == actual
    | none   => true
  ok "merges" c.merges && ok "ppms" c.ppms && ok "extracts" c.extracts && ok "decodes" c.decodes
    && ok "allocs" c.allocs && ok "magic" c.magic

/-- Which of the SIX keys the file actually writes.  ★ The anti-vacuity companion: a file claiming
nothing satisfies `specQECCostOK` trivially.

⚠⚠ **`ppmrank` IS DELIBERATELY ABSENT AND MUST STAY ABSENT.**  `QParamQEC.File`'s rail carries it —
`dim⟨L⟩`, the honest operator count that a duplicated batch cannot inflate — but this rail's
`costOf : QecBody → QECCost` has NO `env`, and `BatchRank.batchRank` is env-relative because two
syntactically different `IdxExpr`s can name the same site.  Feeding it `fun _ => 0` would be the
exact "an unbound name reads 0" trap.  So this list reports what this rail can actually CHECK, and a
file wanting `ppmrank` checked must go through `File.checkClaims`. -/
def resourceKeysPresent (rs : List (String × Nat)) : List String :=
  (["merges", "ppms", "extracts", "decodes", "allocs", "magic"]).filter
    (fun k => (declared rs k).isSome)

/-! ## §4. ⚠⚠ THE CLAIM MUST **BE** THE FILE'S OWN LINE — it was being TRANSCRIBED.

`parseResource` (§2) had **zero callers**.  `Pins.lean` hand-wrote

    def djRes : List (String × Nat) := [("merges", 16), ("extracts", 46), …]

under a comment saying *"the declared numbers below are the ones written in `10_DJ.qec`"* — and
nothing checked that they were.  So the obligation compared a cost COUNTED off the file against a
list TYPED BY A HUMAN, and `10_DJ.qec:192`'s own `resource { … }` was read by nothing in the tree.
A file declaring `merges: 999` would have left every gate green.

That is the standing rule violated in the one place it is most expensive: this module's own header
claims *"the numbers are COUNTED off the parsed program, never supplied"*.  True of the left
operand.  False of the right.

`qec_resource_def` closes it — the constant IS the parse of the file's `resource` line, exactly as
`qec_def` is the parse of its program.  Both operands then come from the same bytes.

⚠ THE STALENESS TRAP APPLIES, as it does to `qec_def`: editing a `.qec` changes nothing Lake tracks,
so after such an edit make a CONTENT change to the reading `.lean` before believing any result. -/

-- ⚠ A file-level `open`, NOT `open … in`: the latter scopes to the NEXT declaration only, so the
--   elaborator below lost `toExpr`/`mkConst`/`throwUnsupportedSyntax`.  Same shape `FromQec.lean`
--   uses for `qec_def`.
open Lean Lean.Elab

/-- `qec_resource_def name from "…/f.qec"` — declare `name : List (String × Nat)` AS the parse of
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
          type        := Lean.mkApp (mkConst ``List [levelZero])
                           (mkApp2 (mkConst ``Prod [levelZero, levelZero])
                             (mkConst ``String) (mkConst ``Nat))
          value       := val
          hints       := .abbrev
          safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecQEC
