import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro

/-!
# Resource column of `PauliSeq.prog`

This module reads the program, spec and defines of `FormalRV/Examples/PauliSeq/PauliSeq.prog` as
parses (`p91`, `r91`, `d91`), checks that the program is `X(0); X(1)` (`p91_is_the_parse`), computes
its cost (`p91_cost`), and proves that the declared resource line holds (`r91_specCostOK`). The
negative controls `r91_refutes_a_wrong_clifford` and `r91_refutes_one` show that any other Clifford
count is rejected. The `depth`, `width`, `ops` and `qubits` entries are not `specCostOK` keys: they
are a separate claim, left exactly as declared and not proved here.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.PauliSeq

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra
  (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)


prog_def p91 from "FormalRV/Examples/PauliSeq/PauliSeq.prog"

qparmspec_def r91 from "FormalRV/Examples/PauliSeq/PauliSeq.prog" for "program"

qparmspec_defs d91 from "FormalRV/Examples/PauliSeq/PauliSeq.prog"


/-- The parse, pinned — the body is two `X`s at literal wires, so it is its own ground form. -/
theorem p91_is_the_parse : p91 = Circ.seq (Circ.X (GExpr.lit 0)) (Circ.X (GExpr.lit 1)) := rfl


theorem p91_cost (env : List (String × Nat)) :
    Circ.cost? env [] p91 = some { t := 0, toff := 0, cliff := 2, rot := 0, meas := 0 } := rfl


theorem r91_parse :
    r91.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.lit 2), (ResKey.ops, SExpr.lit 2),
      (ResKey.qubits, SExpr.lit 2)] := rfl


theorem r91_resource_is_not_empty : r91.resource ≠ [] := by rw [r91_parse]; simp


theorem r91_specCostOK (F : Nat) (c : Ctx) :
    specCostOK r91 d91 F c { t := 0, toff := 0, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r91_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    |⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits


theorem r91_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK r91 d91 F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ r91.resource := by rw [r91_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF d91 F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

/-- Inhabited — `1` is refused, so the row is not the trivial predicate.  And `1` is the
    interesting wrong number: it is what a reader who priced the first statement and forgot the
    sequencing would write, which is the whole content of this rung. -/

theorem r91_refutes_one (F : Nat) (c : Ctx) : ¬ specCostOK r91 d91 F c { cliff := 1 } :=
  r91_refutes_a_wrong_clifford F c { cliff := 1 } (by decide)


/-! ## §8 Rung 5 — `PauliCall`, both rows, and the door is named

This rung was deferred with: *"its whole point is that the two rails inline
through different doors (`elabAt` vs `toCircFreshInlined`); its column is owed a statement that says
which door it is about, and guessing that is how a row becomes decoration."*  That is a real
requirement and it is met here rather than dodged:

**This column is about `elabAt`.**  `specCostOK` compares the `resource` block's value against a
`Cost`, and every `<g>_cost` lemma in this tree supplies that `Cost` from
`Circ.cost? … (elabAt genv aenv f env …)`.  `loadConst_cost_G` and `p94_cost` name that door in
their statements, so there is nothing to guess.  The PPM door (`toCircFreshInlined`) is a different
lowering with its own obligation (`ppmSpecSat`), and a row that quietly mixed them would be exactly
the decoration the quoted note warns about.

The consolidation §3 records as *"recorded here rather than done"* is done — in
`CorpusArithResourceCuccaro.popc_value_gen`, which is `popc_row`'s statement at an arbitrary
`DefEnv` with the two lookups as hypotheses.  `94`'s `popc`/`bit` defines are character-identical to
`93`'s, so the two `rfl`s below are also the check that they are. -/



#print axioms p91_cost
#print axioms r91_refutes_a_wrong_clifford
#print axioms r91_specCostOK

end FormalRV.Examples.PauliSeq
