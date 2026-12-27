import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2ValueBridge
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2WorkAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2WriterAction
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2OutputState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2OutputScratch
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2CommonFrame

/-!
# A2 parsed output writer as the composed channel family

The actual parsed conditional output writer equals the composed channel family. The equality includes every
physical wire, with the forgotten scratch represented by zero. The main theorems are `source_cells` (the
source writer's cells at each family index), `retained` (the wires outside the record band) and `physical`
(the equality wire by wire below `dim`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2OutputIdentity

open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Family (Index indices context)
open HoareLoop3A2Admission (label)
open HoareLoop3A2Channel (output)
open HoareLoop3StepWriters (common common_mem)
open HoareLoop3StepValue (fuel resultExpr)
open HoareLoop3State (recordCount)
open ResourceProof (gDefs)

theorem source_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (p : Index) (hp : p ∈ indices v) :
    ∀ cell ∈ writerCells gDefs (fuel F v) (context c p) (common resultExpr),
      output v aenv (label (fuel F v) c p)
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2 (v "m") cell.1 =
          cell.2 := by
  intro cell hcell
  apply HoareLoop3A2OutputState.state_cells v aenv h _ _ _ _ _ _ _
    (HoareLoop3A2WorkAdmission.carry (fuel F v) c v hv h p)
    (HoareLoop3A2WorkAdmission.products (fuel F v) c v hv h p)
    (HoareLoop3A2Admission.copied_address (fuel F v) c v hv h p hp)
    (HoareLoop3A2Admission.address (fuel F v) c v hv h p)
    (fun high ↦ HoareLoop3A2Admission.control (fuel F v) c v hv h p high) cell
  exact (common_mem (fuel F v) (context c p) (HoareLoop3A2Contexts.values v p)
    (HoareLoop3A2Contexts.context_values c v p hv) resultExpr _
    (HoareLoop3A2ValueBridge.family_result F c v hv aenv ht p) cell).mp hcell

theorem retained (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (p : Index) (hp : p ∈ indices v) (q : Nat) (hfit : q < v "dim")
    (hs : ¬(v "cb" ≤ q ∧ q < v "cb" + recordCount v)) :
    basisOf gDefs (fuel F v) (context c p) HoareLoop3A2PostFamily.output (fun _ ↦ false) q =
      output v aenv (label (fuel F v) c p)
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2 (v "m") q := by
  rw [HoareLoop3A2WriterAction.output_action (fuel F v) (context c p)
    (HoareLoop3A2Contexts.values v p) (HoareLoop3A2Contexts.context_values c v p hv)
    _ (source_cells F c v hv h aenv ht p hp) q hfit hs]
  change (if q = v "rslot" then (v "m").testBit 0 else
    if q ∈ Writer.wires gDefs (fuel F v) (context c p) (common resultExpr) then _
    else p.1.testBit q) = _
  by_cases hr : q = v "rslot"
  · rw [ite_eq_left hr, hr]
    exact (HoareLoop3A2OutputWork.output_record v aenv h _ _ _ _).symm
  rw [ite_eq_right hr]
  by_cases hq : q ∈ Writer.wires gDefs (fuel F v) (context c p) (common resultExpr)
  · rw [ite_eq_left hq]
  rw [ite_eq_right hq]
  have hg := HoareLoop3A2CommonFrame.frame (fuel F v) (context c p)
    (HoareLoop3A2Contexts.values v p) (HoareLoop3A2Contexts.context_values c v p hv)
    resultExpr q hq
  have he := HoareLoop3State.record_end v
  rw [HoareLoop3A2Parameters.old_back_base] at he
  have hb : v "cb" ≤ HoareLoop3A2Lowering.backBase v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold HoareLoop3A2Lowering.backBase
    omega
  rw [HoareLoop3A2ExactFrame.output_off v aenv h _
    (HoareLoop3A2WorkAdmission.carry (fuel F v) c v hv h p)
    _ _ _ q hfit hg.1 hg.2.1 hg.2.2.2 (by omega) hr hg.2.2.1]
  exact (HoareLoop3A2WriterAction.input_spectator (fuel F v) (context c p)
    (HoareLoop3A2Contexts.values v p) (HoareLoop3A2Contexts.context_values c v p hv)
    q hfit hs hr hq).symm

theorem physical (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (p : Index) (hp : p ∈ indices v) (q : Nat) (hfit : q < v "dim") :
    basisOf gDefs (fuel F v) (context c p) HoareLoop3A2PostFamily.output (fun _ ↦ false) q =
      output v aenv (label (fuel F v) c p)
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2 (v "m") q := by
  by_cases hs : v "cb" ≤ q ∧ q < v "cb" + recordCount v
  · rw [HoareLoop3A2WriterAction.basis_off _ _ _ HoareLoop3A2PostFamily.output_basis _ q
      (by
        rw [HoareLoop3A2PostWriter.writer_mem (fuel F v) (context c p)
          (HoareLoop3A2Contexts.values v p) (HoareLoop3A2Contexts.context_values c v p hv)
          (HoareLoop3A2Contexts.layout v p h) q]
        exact fun hq ↦ hq.2 hs)]
    exact (HoareLoop3A2OutputScratch.scratch_zero v aenv h _
      (HoareLoop3A2WorkAdmission.carry (fuel F v) c v hv h p)
      (HoareLoop3A2WorkAdmission.fresh (fuel F v) c v hv h p)
      _ _ _ q hs.1 hs.2).symm
  · exact retained F c v hv h aenv ht p hp q hfit hs

#verify_clean source_cells
#verify_clean retained
#verify_clean physical

end FormalRV.Audit.Gidney2025.HoareLoop3A2OutputIdentity
