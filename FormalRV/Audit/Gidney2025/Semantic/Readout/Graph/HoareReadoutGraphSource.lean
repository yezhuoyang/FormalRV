import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphDensity
import FormalRV.QParamSpec.Hoare.SourceRows
import FormalRV.QParamSpec.Hoare.Record.RecordRelativePlacement

/-!
# The conditional readout row of the parsed specification

This module proves the conditional Hoare row owned by the actual parsed readout specification at the
implementation `mxChain`: the geometry it needs (`geometry`), the exact prepared input (`input_exact`), the
classicality of the record band (`classical`), and the row at each admitted reading (`row_at`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphSource

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareReadoutContracts (Geometry mxChain mx_comOK)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row inputKet outputKet fullBand recordBand)
open ReadoutGraphAssertions (Values names var_value graphWord)
open ReadoutGraphDensity (indices mem_indices)

theorem declaration_width : row.qWidth =
    some (.add (.var "base") (.mul (.var "stride") (.var "W"))) := rfl

theorem values_bind {c : Ctx} {v : String → Nat} (hc : Values c v)
    (name : String) (hn : name ∉ names) (z : ℂ) : Values (c.withVar name z) v := by
  intro s hs
  have hne : s ≠ name := by intro he; subst s; exact hn hs
  simpa [Ctx.withVar, Ctx.lookupVar, hne, Ne.symm hne] using! hc s hs

theorem geometry (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hreq : SProp'.holds defs F c row.requires) : Geometry v ∧ v "top" ≤ v "cb" := by
  rw [ReadoutGraphSourceCheck.new_guard] at hreq
  obtain ⟨hs, hf, hr, hsep, ht⟩ := hreq
  have vv (s : String) (h : s ∈ names) := var_value F c v hc s h
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv _ (by simp [names])) hs,
    ?_, le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ (by simp [names])) (vv _ (by simp [names])))
      (vv _ (by simp [names])) hr, ?_⟩,
    le_of_holds _ _ _ _ _ _ _ (vv _ (by simp [names])) (vv _ (by simp [names])) ht⟩
  · intro k hk
    have ck := values_bind hc "k" (by simp [names]) (k : ℂ)
    have vk := valN_var defs F (c.withVar "k" (k : ℂ)) "k" k
      (by simp [Ctx.withVar, Ctx.lookupVar])
    exact lt_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (var_value _ _ v ck _ (by simp [names]))
        (evalF_mul_nat _ _ _ _ _ _ _ (var_value _ _ v ck _ (by simp [names])) vk))
      (var_value _ _ v ck _ (by simp [names]))
      (hf k (by rwa [valN_toN (vv _ (by simp [names]))]))
  · intro i j hi hj
    have ci := values_bind hc "i" (by simp [names]) (i : ℂ)
    have cij := values_bind ci "j" (by simp [names]) (j : ℂ)
    have hij := hsep i (by rwa [valN_toN (vv _ (by simp [names]))]) j
      (by rwa [valN_toN (var_value _ _ v ci _ (by simp [names]))])
    exact ne_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (var_value _ _ v cij _ (by simp [names]))
        (evalF_mul_nat _ _ _ _ _ _ _ (var_value _ _ v cij _ (by simp [names]))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (evalF_add_nat _ _ _ _ _ _ _ (var_value _ _ v cij _ (by simp [names]))
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))) hij

theorem input_mem (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (q : Nat) (hq : q < v "dim") : q ∈ Ket.wires defs F c inputKet := by
  have hb : toN (SExpr.evalF defs F c (.pow (.lit 2) (.var "dim"))) = 2 ^ v "dim" :=
    valN_toN (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (var_value _ _ v hc _ (by simp [names])))
  have hd (z : ℂ) : SExpr.evalF defs F (c.withVar "z" z) (.var "dim") = (v "dim" : ℂ) :=
    var_value _ _ v (values_bind hc "z" (by simp [names]) z) _ (by simp [names])
  simp only [inputKet, Ket.wires, Writer.wires, fullBand, List.mem_flatMap]
  refine ⟨0, ?_, ?_⟩
  · simp [hb, List.mem_range]
    exact ⟨0, by positivity, by norm_num⟩
  · rw [wires_range_zero _ _ _ _ _ (hd 0)]
    exact List.mem_range.mpr hq

theorem input_rest (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) :
    restWires (v "dim") (Ket.wires defs F c inputKet) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  have h := FormalRV.QParamSpec.BasisForget.mem_restWires _ _ q hq
  exact h.2 (input_mem F c v hc q h.1)

theorem input_exact (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (rho : DensityMat (v "dim"))
    (hr : StateAssertionHolds defs F c (v "dim") row.assumes rho) :
    rho = PreparedState defs F c (v "dim") { ket := inputKet } := by
  have h := hr.1
  rw [ReadoutGraphSourceCheck.input] at h
  change forgetRest (v "dim") (restWires (v "dim") (Ket.wires defs F c inputKet)) rho =
    forgetRest (v "dim") (restWires (v "dim") (Ket.wires defs F c inputKet))
      (PreparedState defs F c (v "dim") { ket := inputKet }) at h
  rw [input_rest F c v hc] at h
  exact h

def lo : SExpr := .sub (.var "cb") (.var "top")
def hi : SExpr := .sub (.add (.var "cb") (.var "W")) (.var "top")

theorem endpoints (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (ht : v "top" ≤ v "cb") (hr : c.recBase = v "top") :
    c.recBase ≤ v "cb" ∧ toN (SExpr.evalF defs F c lo) = v "cb" - c.recBase ∧
      toN (SExpr.evalF defs F c hi) = v "cb" + v "W" - c.recBase := by
  have vv (s : String) (h : s ∈ names) := var_value F c v hc s h
  rw [hr]
  refine ⟨ht, ?_, ?_⟩
  · exact valN_toN (valN_sub _ _ _ _ _ _ _
      (vv _ (by simp [names])) (vv _ (by simp [names])) ht)
  · exact valN_toN (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ (by simp [names])) (vv _ (by simp [names])))
      (vv _ (by simp [names])) (by omega))

theorem classical (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) (hg : Geometry v) :
    RecordPartition.ClassicalOn (v "dim") (v "cb") (v "W")
      (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
        (PreparedState defs (F + 2) c (v "dim") { ket := inputKet })) := by
  rw [ReadoutGraphDensity.input_density F c v hc]
  apply HoareXReadoutBranches.chain_family_classical _ _ _ _ _
    hg.stride_pos hg.data_fit hg.record_fit hg.separated
  intro z hz k hk
  exact ReadoutGraphFamily.record_value _ _ _ _ _ _ _ hg.stride_pos hk hg.separated
    (fun j hj ↦ (((mem_indices v z).mp hz).2 j hj).1)
    (fun j hj ↦ (((mem_indices v z).mp hz).2 j hj).2)

theorem row_at (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hm : v "mr" < 2 ^ v "W")
    (hreq : SProp'.holds defs (F + 2) c row.requires) :
    SourceRowAt row defs (F + 2) c (v "dim")
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  obtain ⟨hg, ht⟩ := geometry (F + 2) c v hc hreq
  rw [sourceRowAt_some _ _ _ _ _ _ _ ReadoutGraphSourceCheck.condition]
  refine ⟨⟨_, ReadoutGraphSourceCheck.input, rfl⟩, ?_⟩
  intro rho hp
  rw [input_exact (F + 2) c v hc rho hp]
  obtain ⟨hb, hlo, hhi⟩ := endpoints (F + 2) c v hc ht hr
  let m : Fin (2 ^ v "W") := ⟨v "mr", hm⟩
  change ConditionalPost defs (F + 2) c (v "dim") (.range .c lo hi, .var "mr")
    row.ensures _
  rw [RecordPlacement.relative_conditionalPost defs (F + 2) c (v "dim") lo hi (.var "mr")
    (v "cb") (v "W") hb hlo hhi m
    (valN_toN (var_value _ _ v hc _ (by simp [names])))]
  refine ⟨⟨_, ReadoutGraphSourceCheck.output, rfl⟩, classical F c v hc hg, ?_⟩
  rw [ReadoutGraphDensity.selected F c v hc hg.stride_pos hg.data_fit hg.record_fit
    hg.separated m rfl, ReadoutGraphSourceCheck.output]
  exact ⟨rfl, by simp [cregHolds]⟩

#verify_clean declaration_width
#verify_clean geometry
#verify_clean input_mem
#verify_clean input_rest
#verify_clean input_exact
#verify_clean endpoints
#verify_clean classical
#verify_clean row_at

end ReadoutGraphSource

end FormalRV.Audit.Gidney2025
