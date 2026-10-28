import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller

/-!
# The source outcome column on a caller's graph family

This module consumes the source outcome column of the readout row on a caller's graph family: it evaluates
the prepared input at each reading (`reading_input`), proves the uniform outcome weight (`uniform`), and
shows that on a caller's graph family every reading `m` has probability `1 / 2^W` (`graph`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphOutcomeConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Audit.Gidney2025.HoareReadoutContracts (Geometry evalF_div_any)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row inputKet bound recordBand)
open ReadoutGraphAssertions (Values names var_value)
open ReadoutGraphSemantic (reading values reading_values)
open ReadoutGraphChannel (inputState requires_of_geometry geometry_values)

theorem reading_input (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (m : Nat) (a b : Nat → ℂ) :
    PreparedState defs (F + 2) (reading c m a b) (v "dim") { ket := inputKet } =
      inputState v a b := by
  have h := ReadoutGraphDensity.input_density F (reading c m a b) (values v m)
    (reading_values c v hc m a b)
  simpa only [inputState, ReadoutGraphDensity.indices, ReadoutGraphAssertions.graphWord,
    reading, values, String.reduceEq, if_false, if_true, Ctx.lookupAmp, List.append_assoc,
    List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true, ↓reduceIte] using h

theorem uniform (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim"))
    (rows : underBinders defs (F + 2) row.binders c (fun cc ↦
      SProp'.holds defs (F + 2) cc row.requires →
        SourceSemanticAt row defs (F + 2) cc (v "dim") C))
    (a b : Nat → ℂ) (hv : ValidState (inputState v a b)) (m : Fin (2 ^ v "W")) :
    (bandReadsProb (v "dim") (strideWires (v "cb") 1 (v "W")) m.val
      (c_eval C (inputState v a b))).re = 1 / (2 : ℝ) ^ v "W" := by
  have hc' := reading_values c v hc m.val a b
  have hm : m.val < toN (SExpr.evalF defs (F + 2) c bound) := by
    rw [bound, valN_toN (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _)
      (var_value _ _ v hc _ (by simp [names])))]
    exact m.isLt
  rw [ReadoutGraphSourceCheck.binders] at rows
  have rr : SourceSemanticAt row defs (F + 2) (reading c m.val a b) (v "dim") C :=
    rows m.val hm a b
    (requires_of_geometry (F + 2) _ _ hc' (geometry_values v hg m.val) ht)
  have hp : StateAssertionHolds defs (F + 2) (reading c m.val a b) (v "dim") row.assumes
      (inputState v a b) := by
    rw [ReadoutGraphSourceCheck.input, ← reading_input F c v hc m.val a b]
    exact ⟨rfl, by simp [cregHolds]⟩
  have ho := (sourceSemantic_outcomes rr _ ⟨hv, hp⟩).2
  obtain ⟨hb, hlo, hhi⟩ := ReadoutGraphSource.endpoints (F + 2) _ _ hc' ht hr
  have hw : Band.wires defs (F + 2) (reading c m.val a b) recordBand =
      strideWires (v "cb") 1 (v "W") :=
    RecordPlacement.relative_range_wires _ _ _ _ _ _ _ hb hlo hhi
  have vm := valN_toN (var_value (F + 2) _ _ hc' "mr" (by simp [names]))
  have vp : SExpr.evalF defs (F + 2) (reading c m.val a b) bound =
      ((2 ^ v "W" : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _)
      (var_value _ _ _ hc' _ (by simp [names]))
  unfold specOutcomes at ho
  rw [ReadoutGraphSourceCheck.outcome] at ho
  change (bandReadsProb _ _ _ _).re = (SExpr.evalF _ _ _ _).re at ho
  rw [hw, vm, evalF_div_any, evalF_lit_any, vp] at ho
  have hfrac : (1 : ℂ) / ((2 ^ v "W" : Nat) : ℂ) =
      ((1 / (2 : ℝ) ^ v "W" : ℝ) : ℂ) := by
    push_cast
    rfl
  simpa only [values, if_true, Nat.cast_one, hfrac, Complex.ofReal_re] using ho

theorem graph (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim"))
    (rows : underBinders defs (F + 2) row.binders c (fun cc ↦
      SProp'.holds defs (F + 2) cc row.requires →
        SourceSemanticAt row defs (F + 2) cc (v "dim") C))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (f : ι → Nat → Bool) (beta : Nat → Nat)
    (hf : ∀ i ∈ S, ∀ k < v "W", f i (v "cb" + k) = false)
    (hw : ∀ i ∈ S, ∀ k < v "W", f i (v "base" + v "stride" * k) =
      (beta (ReadoutGraphCaller.canonical v (f i))).testBit k)
    (hv : ValidState (superOf (v "dim") S a f)) (m : Fin (2 ^ v "W")) :
    (bandReadsProb (v "dim") (strideWires (v "cb") 1 (v "W")) m.val
      (c_eval C (superOf (v "dim") S a f))).re = 1 / (2 : ℝ) ^ v "W" := by
  let label := fun i ↦ ReadoutGraphCaller.canonical v (f i)
  have hi := ReadoutGraphReindex.input_state v S a label (fun z ↦ (beta z : ℂ)) f
    (fun i _ ↦ ReadoutGraphCaller.canonical_mem v hg (f i)) (fun i hi ↦ ?_)
  · have hp := uniform F c v hc hr hg ht C rows (ReadoutGraphReindex.fiber S a label)
      (fun z ↦ (beta z : ℂ)) (by rw [hi]; exact hv) m
    rwa [hi] at hp
  · apply FormalRV.QParamSpec.Hoare.f_to_vec_congr
    intro q hq
    exact (ReadoutGraphCaller.input_bits v hg (f i) beta (hf i hi) (hw i hi) q hq).symm

#verify_clean reading_input
#verify_clean uniform
#verify_clean graph

end ReadoutGraphOutcomeConsume

end FormalRV.Audit.Gidney2025
