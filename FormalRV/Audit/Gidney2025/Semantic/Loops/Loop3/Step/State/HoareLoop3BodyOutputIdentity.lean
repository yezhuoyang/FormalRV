import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyValueBridge
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyWorkAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyWriterAction
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyOutputState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyOutputScratch
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyCommonFrame

/-!
# The step's parsed output writer as the composed channel family

The actual parsed conditional output writer equals the composed channel family. The equality
includes every physical wire, with the forgotten scratch represented by zero. The main theorems are
`source_cells` (the source writer's cells at each family index), `retained` (the wires outside the
record band) and `physical` (the equality wire by wire below `dim`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyOutputIdentity

open FormalRV.QParam.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3BodyFamily (Index indices context)
open HoareLoop3BodyAdmission (label)
open HoareLoop3BodyChannel (output)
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
  apply HoareLoop3BodyOutputState.state_cells v aenv h _ _ _ _ _ _ _
    (HoareLoop3BodyWorkAdmission.carry (fuel F v) c v hv h p)
    (HoareLoop3BodyWorkAdmission.products (fuel F v) c v hv h p)
    (HoareLoop3BodyAdmission.copied_address (fuel F v) c v hv h p hp)
    (HoareLoop3BodyAdmission.address (fuel F v) c v hv h p)
    (fun high ↦ HoareLoop3BodyAdmission.control (fuel F v) c v hv h p high) cell
  exact (common_mem (fuel F v) (context c p) (HoareLoop3BodyContexts.values v p)
    (HoareLoop3BodyContexts.context_values c v p hv) resultExpr _
    (HoareLoop3BodyValueBridge.family_result F c v hv aenv ht p) cell).mp hcell

theorem retained (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (p : Index) (hp : p ∈ indices v) (q : Nat) (hfit : q < v "dim")
    (hs : ¬(v "cb" ≤ q ∧ q < v "cb" + recordCount v)) :
    basisOf gDefs (fuel F v) (context c p) HoareLoop3BodyPostFamily.output (fun _ ↦ false) q =
      output v aenv (label (fuel F v) c p)
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2 (v "m") q := by
  rw [HoareLoop3BodyWriterAction.output_action (fuel F v) (context c p)
    (HoareLoop3BodyContexts.values v p) (HoareLoop3BodyContexts.context_values c v p hv)
    _ (source_cells F c v hv h aenv ht p hp) q hfit hs]
  change (if q = v "rslot" then (v "m").testBit 0 else
    if q ∈ Writer.wires gDefs (fuel F v) (context c p) (common resultExpr) then _
    else p.1.testBit q) = _
  by_cases hr : q = v "rslot"
  · rw [ite_eq_left hr, hr]
    exact (HoareLoop3BodyOutputWork.output_record v aenv h _ _ _ _).symm
  rw [ite_eq_right hr]
  by_cases hq : q ∈ Writer.wires gDefs (fuel F v) (context c p) (common resultExpr)
  · rw [ite_eq_left hq]
  rw [ite_eq_right hq]
  have hg := HoareLoop3BodyCommonFrame.frame (fuel F v) (context c p)
    (HoareLoop3BodyContexts.values v p) (HoareLoop3BodyContexts.context_values c v p hv)
    resultExpr q hq
  have he := HoareLoop3State.record_end v
  rw [HoareLoop3BodyParameters.handoff_backBase_eq] at he
  have hb : v "cb" ≤ HoareLoop3BodyLowering.backBase v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold HoareLoop3BodyLowering.backBase
    omega
  rw [HoareLoop3BodyExactFrame.output_off v aenv h _
    (HoareLoop3BodyWorkAdmission.carry (fuel F v) c v hv h p)
    _ _ _ q hfit hg.1 hg.2.1 hg.2.2.2 (by omega) hr hg.2.2.1]
  exact (HoareLoop3BodyWriterAction.input_spectator (fuel F v) (context c p)
    (HoareLoop3BodyContexts.values v p) (HoareLoop3BodyContexts.context_values c v p hv)
    q hfit hs hr hq).symm

theorem physical (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (p : Index) (hp : p ∈ indices v) (q : Nat) (hfit : q < v "dim") :
    basisOf gDefs (fuel F v) (context c p) HoareLoop3BodyPostFamily.output (fun _ ↦ false) q =
      output v aenv (label (fuel F v) c p)
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2 (v "m") q := by
  by_cases hs : v "cb" ≤ q ∧ q < v "cb" + recordCount v
  · rw [HoareLoop3BodyWriterAction.basis_off _ _ _ HoareLoop3BodyPostFamily.output_basis _ q
      (by
        rw [HoareLoop3BodyPostWriter.writer_mem (fuel F v) (context c p)
          (HoareLoop3BodyContexts.values v p) (HoareLoop3BodyContexts.context_values c v p hv)
          (HoareLoop3BodyContexts.layout v p h) q]
        exact fun hq ↦ hq.2 hs)]
    exact (HoareLoop3BodyOutputScratch.scratch_zero v aenv h _
      (HoareLoop3BodyWorkAdmission.carry (fuel F v) c v hv h p)
      (HoareLoop3BodyWorkAdmission.fresh (fuel F v) c v hv h p)
      _ _ _ q hs.1 hs.2).symm
  · exact retained F c v hv h aenv ht p hp q hfit hs

#verify_clean source_cells
#verify_clean retained
#verify_clean physical

end FormalRV.Audit.Gidney2025.HoareLoop3BodyOutputIdentity
