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

namespace FormalRV.QParamSpecQEC

open FormalRV.QEC.Kernel FormalRV.QParamQEC

/-! ## §1. The counted cost of a `.qec` program. -/

/-- The resource of a parsed `.qec` program.  Every field is a TREE-WALK over the statements the
parser produced — nothing here is declared, assumed, or transcribed. -/
structure QECCost where
  /-- seams opened: `mergeOp`, `condMerge` and each target of a `mergeBatch`. -/
  merges   : Nat
  /-- syndrome-extraction statements. -/
  extracts : Nat
  /-- decode statements. -/
  decodes  : Nat
  /-- patch allocations. -/
  allocs   : Nat
  /-- magic-state requests. -/
  magic    : Nat
  deriving DecidableEq, Repr

def QECCost.zero : QECCost := ⟨0, 0, 0, 0, 0⟩

def QECCost.add (x y : QECCost) : QECCost :=
  ⟨x.merges + y.merges, x.extracts + y.extracts, x.decodes + y.decodes,
   x.allocs + y.allocs, x.magic + y.magic⟩

/-- One statement's contribution.

⚠ `mergeBatch` contributes ONE PER TARGET, not one.  A high-rate seam measuring several logical
products at once is several merges; counting the statement would price a batch as a single seam and
make the whole point of batching invisible in the number. -/
def stmtCost : KStmt → QECCost
  | .mergeOp _        => ⟨1, 0, 0, 0, 0⟩
  | .condMerge _ _ _  => ⟨1, 0, 0, 0, 0⟩
  | .mergeBatch tgts  => ⟨tgts.length, 0, 0, 0, 0⟩
  | .extract _        => ⟨0, 1, 0, 0, 0⟩
  | .decode _         => ⟨0, 0, 1, 0, 0⟩
  | .alloc _          => ⟨0, 0, 0, 1, 0⟩
  | .magic _ _        => ⟨0, 0, 0, 0, 1⟩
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
  ok "merges" c.merges && ok "extracts" c.extracts && ok "decodes" c.decodes
    && ok "allocs" c.allocs && ok "magic" c.magic

/-- Which of the five keys the file actually writes.  ★ The anti-vacuity companion: a file claiming
nothing satisfies `specQECCostOK` trivially. -/
def resourceKeysPresent (rs : List (String × Nat)) : List String :=
  (["merges", "extracts", "decodes", "allocs", "magic"]).filter
    (fun k => (declared rs k).isSome)

end FormalRV.QParamSpecQEC
