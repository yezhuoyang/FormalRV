import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentInnerCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3StepClassical
import FormalRV.QParamSpec.Hoare.Record.RecordMarginalRow

/-!
# Coherent inner-call row applied with used scratch present

This module applies the actual coherent inner-call row with the scratch used by earlier calls still present.
`scratch` and `usedScratch` name the scratch bands, `used_before` and `used_outside` place the used scratch, and
`fixed_post` gives the call's output on a finite coherent family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InnerMarginal

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (values stepBase stepSize slot)
open HoareLoop3InnerState (inner)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3A2PostFamily (target output)
open HoareLoop3CoherentInnerCall (reading entry)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

def scratch (v : String → Nat) (j k : Nat) : List Nat :=
  (List.range (v "dim")).filter
    (fun q ↦ decide (stepBase v j k ≤ q ∧ q < stepBase v j k + stepSize v))

def usedScratch (v : String → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => scratch v j k ++ usedScratch v j k

theorem used_before (v : String → Nat) (j k q : Nat) (hq : q ∈ usedScratch v j k) :
    v "cb" ≤ q ∧ q < stepBase v j k := by
  induction k with
  | zero => simp [usedScratch] at hq
  | succ k ih =>
    rcases List.mem_append.mp hq with hq | hq
    · have hm := (of_decide_eq_true (List.mem_filter.mp hq).2)
      change stepBase v j k ≤ q ∧ q < stepBase v j k + stepSize v at hm
      unfold stepBase at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
    · have hm := ih hq
      unfold stepBase at *
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega

theorem used_outside (v : String → Nat) (h : HoareLoop3Layout.Layout v)
    (j k : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b")
    (hs : HoareLoop3LookupContract.StepLayout (values v j k)) :
    ∀ q ∈ usedScratch v j k, HoareLoop3A2Frame.Outside (values v j k) q := by
  obtain ⟨_, hl, hslot, _⟩ := HoareLoop3Layout.step_records v h j k hj0 hj hk
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpcb : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hp
  intro q hq
  obtain ⟨hlo, hhi⟩ := used_before v j k q hq
  refine ⟨Or.inr (by change v "helpBase" + 3 * (v "ell" + 2) ≤ q; omega),
    ?_, ?_, ?_, ?_, Or.inl hhi, ?_⟩
  · intro i hi
    have hc := HoareLoop3CoherentCopies.control_before (values v j k) hs true i hi
    change v "dlogBase" + 3 * (j * v "w3") + 1 + 3 * i < v "addrBase" at hc
    change q ≠ v "dlogBase" + 3 * (j * v "w3") + 1 + 3 * i
    omega
  · intro i hi
    have hc := HoareLoop3CoherentCopies.control_before (values v j k) hs false i hi
    change v "resBase" + 3 * (k * v "w3") + 1 + 3 * i < v "addrBase" at hc
    change q ≠ v "resBase" + 3 * (k * v "w3") + 1 + 3 * i
    omega
  · intro i hi
    change i < 2 * v "w3" at hi
    change q ≠ v "addrBase" + i
    omega
  · intro i hi
    change i < 2 ^ (2 * v "w3") at hi
    change q ≠ v "ppBase" + i
    omega
  · change q ≠ slot v j k
    omega

theorem reading_layout (v : String → Nat) (m : Nat)
    (h : HoareLoop3LookupContract.StepLayout v) :
    HoareLoop3LookupContract.StepLayout (HoareModAddBackDelta.values v m) := by
  rcases h with ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩
  exact ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩

theorem source_scratch (F : Nat) (c : Ctx) (v : String → Nat) (j k m : Nat)
    (hv : ∀ s, c.lookupVar s = (HoareModAddBackDelta.values (values v j k) m s : ℂ))
    (h : HoareLoop3LookupContract.StepLayout (values v j k)) :
    restWires (v "dim") (Ket.wires gDefs F c target) = scratch v j k := by
  unfold restWires scratch
  apply List.filter_congr
  intro q hq
  have hq' := List.mem_range.mp hq
  have hm := HoareLoop3A2Footprint.target_mem F c
    (HoareModAddBackDelta.values (values v j k) m) hv (reading_layout _ m h) q
  change (q ∈ Ket.wires gDefs F c target ↔ q < v "dim" ∧
    ¬(stepBase v j k ≤ q ∧ q < stepBase v j k + stepSize v)) at hm
  simp only [hm, hq', true_and, not_not]

noncomputable def selectedTarget (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat)
    (j k : Nat) {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (x r b : I → Nat) (m : Fin (2 ^ 1)) : DensityMat (v "dim") :=
  (1 / 2 : ℂ) • superOf (v "dim") S
    (fun i ↦ a i * (-1 : ℂ) ^ (m.val *
      HoareLoop3CoherentArithmetic.borrow T v j k (x i) (r i) (b i)))
    (fun i ↦ basisOf gDefs (HoareLoop3StepValue.fuel Q (values v j k))
      (entry c v j k S a f x r b m.val i) output (fun _ ↦ false))

theorem fixed_post (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (j k : Nat)
    (h : HoareLoop3LookupContract.StepLayout (values v j k)) {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (x r b : I → Nat)
    (rho : DensityMat (v "dim"))
    (row : HoareLoop3CoherentInnerCall.post T Q c v j k S a f x r b rho) :
    RecordPartition.ClassicalOn (v "dim") (slot v j k) 1 rho ∧
      ∀ m, forgetRest (v "dim") (scratch v j k)
          (RecordPartition.branch (v "dim") (slot v j k) 1 m rho) =
        forgetRest (v "dim") (scratch v j k) (selectedTarget T Q c v j k S a f x r b m) := by
  refine ⟨row.1, ?_⟩
  intro m
  have he := row.2 m
  have hs := source_scratch (HoareLoop3StepValue.fuel Q (values v j k))
    (reading c v j k S a f x r b m.val) v j k m.val
    (HoareModAddBackDelta.reading_values _ _ _ _
      (HoareLoop3CoherentInnerCall.call_context_values c v j k hv)) h
  simpa only [hs] using he


#verify_clean reading_layout
#verify_clean used_before
#verify_clean used_outside
#verify_clean source_scratch
#verify_clean fixed_post

end FormalRV.Audit.Gidney2025.HoareLoop3InnerMarginal
