import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2Footprint

/-!
# Basis-writer actions of the A2 conditional output

This module collects the basis-writer actions needed to compare the actual conditional output with the channel
labels, including spectator bits outside the named data cells. `basis_off` shows that a basis writer leaves
unnamed wires unchanged, `input_shape` spells the candidate input writer, `input_spectator` and
`spectator_value` read the spectator bits, and `output_action` gives the output writer's action outside the
record band.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2WriterAction

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open HoareLoop3StepWriters (common)
open HoareLoop3StepValue (resultExpr)
open HoareLoop3A2PostWriter (prepend spectator scratchEnd end_value)
open HoareLoop3State (recordCount)
open ResourceProof (gDefs)

theorem basis_off (F : Nat) (c : Ctx) (w : Writer) (hw : isBasisWriter w = true)
    (g : BasisFn) (q : Nat) (hq : q ∉ Writer.wires gDefs F c w) :
    basisOf gDefs F c w g q = g q := by
  rw [basisOf_eq_foldl gDefs F c w hw g]
  apply foldl_setAt_notMem
  intro p hp he
  apply hq
  rw [← writerCells_map_fst gDefs F c w hw]
  exact List.mem_map.mpr ⟨p, hp, he⟩

theorem input_shape : HoareLoop3A2Family.input =
    ((prepend (.ketE (.var "z") (.range .q (.lit 0) (.var "dim")))
      (common (.var "b"))).tensor (.ketConst false (.range .q (.var "cb") scratchEnd))).tensor
        (.ketConst false (.one .q (.var "rslot"))) := rfl

theorem input_spectator (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (q : Nat) (hfit : q < v "dim")
    (hs : ¬(v "cb" ≤ q ∧ q < v "cb" + recordCount v)) (hr : q ≠ v "rslot")
    (hq : q ∉ Writer.wires gDefs F c (common (.var "b"))) :
    basisOf gDefs F c HoareLoop3A2Family.input (fun _ ↦ false) q = (v "z").testBit q := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have hw := wires_range_q gDefs F c (.var "cb") scratchEnd _ _
    (vv "cb") (end_value F c v hv)
  have hf := wires_range_q gDefs F c (.lit 0) (.var "dim") _ _ (evalF_lit_any _ _ _ _) (vv "dim")
  have hm := wires_one_q gDefs F c (.var "rslot") _ (vv "rslot")
  rw [input_shape]
  simp only [basisOf, hm, List.foldl_cons, List.foldl_nil, setAt, beq_iff_eq, ite_eq_right hr]
  rw [hw, Nat.add_sub_cancel_left, HoareConstAddCoherent.clear_ite1, ite_eq_right hs,
    HoareLoop3A2PostWriter.prepend_basis, basis_off F c (common (.var "b")) rfl _ q hq]
  simp only [basisOf, hf, Nat.sub_zero, valN_toN (vv "z"),
    HoareConstAddCoherent.writeBits_ite1, Nat.zero_add, Nat.sub_zero]
  rw [ite_eq_left ⟨Nat.zero_le _, hfit⟩]

theorem spectator_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (q : Nat) (hfit : q < v "dim")
    (hs : ¬(v "cb" ≤ q ∧ q < v "cb" + recordCount v)) :
    basisOf gDefs F c spectator (fun _ ↦ false) q = (v "z").testBit q := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have he := end_value F c v hv
  have hlo := wires_range_q gDefs F c (.lit 0) (.var "cb") _ _ (evalF_lit_any _ _ _ _) (vv "cb")
  have hhi := wires_range_q gDefs F c scratchEnd (.var "dim") _ _ he (vv "dim")
  have hz := valN_toN (valN_shr gDefs F c (.var "z") scratchEnd _ _ (vv "z") he)
  simp only [spectator, basisOf, hlo, hhi, valN_toN (vv "z"), hz, Nat.sub_zero,
    HoareConstAddCoherent.writeBits_ite1, HoareConstAddCoherent.testBit_div_pow]
  by_cases hq : q < v "cb"
  · simp (disch := omega) only [ite_eq_right, ite_eq_left, Nat.sub_zero]
  · simp (disch := omega) only [ite_eq_right, ite_eq_left]
    congr 1
    omega

theorem output_action (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (f : BasisFn)
    (hf : ∀ p ∈ writerCells gDefs F c (common resultExpr), f p.1 = p.2)
    (q : Nat) (hfit : q < v "dim")
    (hs : ¬(v "cb" ≤ q ∧ q < v "cb" + recordCount v)) :
    basisOf gDefs F c HoareLoop3A2PostFamily.output (fun _ ↦ false) q =
      if q = v "rslot" then (v "m").testBit 0
      else if q ∈ Writer.wires gDefs F c (common resultExpr) then f q else (v "z").testBit q := by
  rw [HoareLoop3A2PostWriter.source_shape]
  change writeBits (Band.wires gDefs F c (.one .q (.var "rslot")))
    (toN (SExpr.evalF gDefs F c (.var "m")))
    (basisOf gDefs F c (prepend spectator (common resultExpr)) (fun _ ↦ false)) q = _
  rw [wires_one_q _ _ _ _ _ (valN_var _ _ _ _ _ (hv "rslot")),
    valN_toN (valN_var _ _ _ _ _ (hv "m")), HoareConstAddCoherent.writeBits_one_ite,
    HoareLoop3A2PostWriter.prepend_basis, basisOf_eq_foldl gDefs F c (common resultExpr) rfl,
    foldl_setAt_cells f _ _ hf q, writerCells_map_fst gDefs F c (common resultExpr) rfl,
    spectator_value F c v hv q hfit hs]

#verify_clean basis_off
#verify_clean input_shape
#verify_clean input_spectator
#verify_clean spectator_value
#verify_clean output_action

end FormalRV.Audit.Gidney2025.HoareLoop3A2WriterAction
