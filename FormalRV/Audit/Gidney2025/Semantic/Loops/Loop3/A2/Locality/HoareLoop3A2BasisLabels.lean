import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2PostWriter

/-!
# A2 candidate writers on the parent's basis labels

This module shows that the candidate writers admit the existing parent's concrete cell state. The input
spectator is the complete incoming basis label (`input_exact`); output admission uses the parsed
writer's cells and the physical separation of the persistent record (`retained_subset`,
`retained_consistent`, `output_meets`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2BasisLabels

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3State
open HoareLoop3StepWriters (common common_mem)
open HoareLoop3StepValue (resultExpr)
open ResourceProof (gDefs)

theorem input_exact (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (f : BasisFn)
    (hz : v "z" = bitWord f (v "dim"))
    (hf : ∀ p ∈ state v true (v "x") (v "y") (v "addr") (v "b"), f p.1 = p.2)
    (q : Nat) (hq : q < v "dim") :
    basisOf gDefs F c HoareLoop3A2Family.input (fun _ ↦ false) q = f q := by
  have hc : ∀ p ∈ writerCells gDefs F c HoareLoop3StepWriters.input, f p.1 = p.2 := by
    intro p hp
    exact hf p ((HoareLoop3StepWriters.input_mem F c v hv p).mp hp)
  rw [HoareLoop3A2Input.input_shape, HoareLoop3A2Input.spectator_basis,
    basisOf_eq_foldl gDefs F c HoareLoop3StepWriters.input rfl,
    foldl_setAt_cells f _ _ hc q]
  split
  · rfl
  have vv (n : String) := valN_var gDefs F c n (v n) (hv n)
  simp only [basisOf, wires_range_q _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv "dim"),
    Nat.sub_zero, valN_toN (vv "z"), HoareConstAddCoherent.writeBits_ite1, Nat.zero_add]
  rw [ite_eq_left (show 0 ≤ q ∧ q < v "dim" from ⟨Nat.zero_le _, hq⟩), hz,
    testBit_bitWord f (v "dim") q hq]

theorem retained_subset (v : String → Nat) (x y ad b : Nat) :
    ∀ p ∈ state v false x y ad b, p ∈ state v true x y ad b := by
  intro p hp
  simp only [state, Bool.false_eq_true, ite_false, ite_true, List.append_nil,
    List.mem_append] at hp ⊢
  tauto

theorem retained_consistent (v : String → Nat) (h : StepLayout v) (x y ad b : Nat) :
    Consistent (state v false x y ad b) := by
  intro p hp q hq he
  exact HoareLoop3A2Input.state_consistent v h x y ad b p
    (retained_subset v x y ad b p hp) q (retained_subset v x y ad b q hq) he

theorem output_meets (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (b : Nat)
    (hb : SExpr.evalF gDefs F c resultExpr = (b : ℂ)) :
    ∀ p ∈ state v false (v "x") (v "y") (v "addr") b,
      basisOf gDefs F c HoareLoop3A2PostFamily.output (fun _ ↦ false) p.1 = p.2 := by
  have hcons : Consistent (writerCells gDefs F c (common resultExpr)) := by
    intro p hp q hq he
    exact retained_consistent v h _ _ _ b p ((common_mem F c v hv _ b hb p).mp hp)
      q ((common_mem F c v hv _ b hb q).mp hq) he
  intro p hp
  have hbefore := HoareLoop3A2PostWriter.state_before v h _ _ _ b p hp
  have hend := record_end v
  have hslot := h.arithmetic.scratch_before_slot
  have hne : p.1 ≠ v "rslot" := by omega
  rw [HoareLoop3A2PostWriter.source_shape]
  change writeBits (Band.wires gDefs F c (.one .q (.var "rslot")))
    (toN (SExpr.evalF gDefs F c (.var "m"))) _ p.1 = p.2
  rw [wires_one_q _ _ _ _ _ (valN_var _ _ _ _ _ (hv "rslot")),
    HoareConstAddCoherent.writeBits_one_ite, ite_eq_right hne,
    HoareLoop3A2PostWriter.prepend_basis]
  exact basisOf_meets gDefs F c (common resultExpr) rfl hcons _ p
    ((common_mem F c v hv _ b hb p).mpr hp)

#verify_clean input_exact
#verify_clean retained_subset
#verify_clean retained_consistent
#verify_clean output_meets

end FormalRV.Audit.Gidney2025.HoareLoop3A2BasisLabels
