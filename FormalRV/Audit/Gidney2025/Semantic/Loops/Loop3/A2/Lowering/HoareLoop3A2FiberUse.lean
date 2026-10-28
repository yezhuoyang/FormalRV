import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2CoherentUse

/-!
# Coherent caller family reindexed into the A2 step row

This module reindexes a coherent caller family into the actual conditional third-step source row. The
fiber amplitude `fiberAmp` collects the caller's members by index (`fiberAmp_encode`,
`amplitude_fiber`), `prepared_input` and `prepared_output` read the row's columns at it, and
`row_on_family` gives the command's action on the family, with the supplied row as the only premise
about that action.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2FiberUse

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3A2Family (row Index indices context input ampIdx)
open HoareLoop3A2PostFamily (target output phase)
open HoareLoop3A2Delta (encode encode_injective amplitude_value)
open HoareModAddBackDelta (reading values reading_values)
open HoareConstAddConsume (superOf_reindex)
open ResourceProof (gDefs)

noncomputable def fiberAmp (v : String → Nat) {I : Type} (S : Finset I) (a : I → ℂ)
    (canon : I → Index) (n : Nat) : ℂ :=
  ∑ i ∈ S.filter (fun i ↦ encode v (canon i) = n), a i

theorem fiberAmp_encode (v : String → Nat) {I : Type} (S : Finset I) (a : I → ℂ)
    (canon : I → Index) (hcan : ∀ i ∈ S, canon i ∈ indices v) (p : Index)
    (hp : p ∈ indices v) :
    fiberAmp v S a canon (encode v p) = ∑ i ∈ S.filter (fun i ↦ canon i = p), a i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, encode_injective v _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

theorem amplitude_fiber (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) {I : Type} (S : Finset I) (a : I → ℂ)
    (canon : I → Index) (hcan : ∀ i ∈ S, canon i ∈ indices v) (m : Nat)
    (p : Index) (hp : p ∈ indices v) :
    SExpr.evalF gDefs F (context (reading c (fiberAmp v S a canon) m) p)
      (.amp "α" ampIdx) = ∑ i ∈ S.filter (fun i ↦ canon i = p), a i := by
  rw [amplitude_value F _ (values v m) (reading_values c v _ m hv)]
  change (reading c (fiberAmp v S a canon) m).lookupAmp "α" (encode v p) = _
  simp only [reading, Ctx.lookupAmp, List.find?_cons, beq_self_eq_true]
  exact fiberAmp_encode v S a canon hcan p hp

theorem prepared_input (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) {I : Type} (S : Finset I) (a : I → ℂ)
    (canon : I → Index) (hcan : ∀ i ∈ S, canon i ∈ indices v) (m : Nat) :
    PreparedState gDefs F (reading c (fiberAmp v S a canon) m) (v "dim")
      (row.assumes.getD { ket := .w input }) = superOf (v "dim") S a
        (fun i ↦ basisOf gDefs F (context (reading c (fiberAmp v S a canon) m) (canon i))
          input (fun _ ↦ false)) := by
  have he := HoareLoop3A2Family.prepared_input gDefs F
    (reading c (fiberAmp v S a canon) m) (values v m)
    (reading_values c v (fiberAmp v S a canon) m hv)
  change PreparedState gDefs F (reading c (fiberAmp v S a canon) m) (v "dim")
    (row.assumes.getD { ket := .w input }) = superOf (v "dim") (indices v) _ _ at he
  rw [he]
  rw [superOf_reindex (v "dim") S (indices v) a _
    (fun p ↦ basisOf gDefs F (context (reading c (fiberAmp v S a canon) m) p)
      input (fun _ ↦ false)) canon hcan (fun _ _ ↦ rfl)]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp _ _ _ _ _ (amplitude_fiber F c v hv S a canon hcan m)

theorem prepared_output (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) {I : Type} (S : Finset I) (a : I → ℂ)
    (canon : I → Index) (hcan : ∀ i ∈ S, canon i ∈ indices v) (m : Nat) :
    PreparedState gDefs F (reading c (fiberAmp v S a canon) m) (v "dim")
      (row.ensures.getD { ket := target }) = (1 / 2 : ℂ) • superOf (v "dim") S
        (fun i ↦ a i * SExpr.evalF gDefs F
          (context (reading c (fiberAmp v S a canon) m) (canon i)) phase)
        (fun i ↦ basisOf gDefs F (context (reading c (fiberAmp v S a canon) m) (canon i))
          output (fun _ ↦ false)) := by
  have he := HoareLoop3A2PostFamily.prepared_output gDefs F
    (reading c (fiberAmp v S a canon) m) (values v m)
    (reading_values c v (fiberAmp v S a canon) m hv)
  change PreparedState gDefs F (reading c (fiberAmp v S a canon) m) (v "dim")
    (row.ensures.getD { ket := target }) =
      (1 / 2 : ℂ) • superOf (v "dim") (indices v) _ _ at he
  rw [he]
  congr 1
  rw [superOf_reindex (v "dim") S (indices v) _ _
    (fun p ↦ basisOf gDefs F (context (reading c (fiberAmp v S a canon) m) p)
      output (fun _ ↦ false)) canon hcan (fun _ _ ↦ rfl)]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro p hp
  rw [amplitude_fiber F c v hv S a canon hcan m p hp, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- The supplied row is the only premise about the command's action on this family. -/
theorem row_on_family (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires) (hr : c.recBase = v "top")
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v) (C : BaseCom (v "dim"))
    (rows : SourceRow row gDefs F c (v "dim") C) :
    let ca := fun m ↦ reading c (fiberAmp v S a canon) m
    Triple (fun rho ↦ rho = superOf (v "dim") S a
      (fun i ↦ basisOf gDefs F (context (ca 0) (canon i)) input (fun _ ↦ false))) C
      (fun rho ↦ RecordPartition.ClassicalOn (v "dim") (v "rslot") 1 rho ∧
        ∀ m : Fin (2 ^ 1),
          forgetRest (v "dim") (restWires (v "dim") (Ket.wires gDefs F (ca m.val) target))
            (RecordPartition.branch (v "dim") (v "rslot") 1 m rho) =
          forgetRest (v "dim") (restWires (v "dim") (Ket.wires gDefs F (ca m.val) target))
            ((1 / 2 : ℂ) • superOf (v "dim") S
              (fun i ↦ a i * SExpr.evalF gDefs F (context (ca m.val) (canon i)) phase)
              (fun i ↦ basisOf gDefs F (context (ca m.val) (canon i)) output
                (fun _ ↦ false)))) := by
  dsimp only
  intro rho hrho
  have hi := prepared_input F c v hv S a canon hcan 0
  have hh := HoareLoop3A2CoherentUse.selected_from_source F c v hv hreq hr
    (fiberAmp v S a canon) C rows rho (hrho.trans hi.symm)
  refine ⟨hh.1, ?_⟩
  intro m
  have hs := (hh.2 m).1
  rw [HoareLoop3A2PostFamily.source_shape] at hs
  change forgetRest _ _ _ = forgetRest _ _
    (PreparedState gDefs F (reading c (fiberAmp v S a canon) m.val) (v "dim")
      (row.ensures.getD { ket := target })) at hs
  rw [prepared_output F c v hv S a canon hcan m.val] at hs
  exact hs

#verify_clean fiberAmp_encode
#verify_clean amplitude_fiber
#verify_clean prepared_input
#verify_clean prepared_output
#verify_clean row_on_family

end FormalRV.Audit.Gidney2025.HoareLoop3A2FiberUse
