import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4Specialize
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume
import FormalRV.QParamSpec.Hoare.Coherent.CoherentFrame

/-!
# Fourth-step row on a coherent caller family by fiber sums

This module consumes the fourth-step row on a finite coherent caller family by summing its fibers. `fiberAmp`
is the fiber amplitude, `inputLabel` and `outputLabel` the labels, and `row_on_family` shows that only the
supplied source row determines the retained result.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepConsume

open HoareDlogTables (Tables)

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ResourceProof (gDefs gL4StepReq)
open HoareLoop4Family
open HoareLoop4Window (family)
open HoareLoop4StepCells (fuel Layout guard_of_requires)
open HoareLoop4StepCells (framed_on_family framed_on_clean mem_rowIdx mem_stepBand
  stepBand layout state_meets_cells accW)
open HoareLoop4StepCoherent (lab0)
open HoareLoop4StepContract (contribution)
open HoareLoop1Contract (ampCtx ampCtx_values)
open HoareConstAddConsume (superOf_reindex)

noncomputable def fiberAmp (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) : Nat → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ encode v (canon i) = m), α i

theorem fiberAmp_encode (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) (hcan : ∀ i ∈ S, canon i ∈ indices v) (p : Index)
    (hp : p ∈ indices v) :
    fiberAmp v S α canon (encode v p) = ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, HoareLoop4Specialize.encode_injective v _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

theorem prepared_family (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v) (label : ι → Nat → Bool)
    (hlab : ∀ i ∈ S, basisOf gDefs F (context (ampCtx c v (fiberAmp v S α canon)) (canon i))
      w (fun _ ↦ false) = label i) :
    PreparedState gDefs F (ampCtx c v (fiberAmp v S α canon)) (v "dim") { ket := family w } =
      superOf (v "dim") S α label := by
  rw [family_density F _ v (ampCtx_values c v hv _) w hw]
  rw [superOf_reindex (v "dim") S (indices v) α label
    (fun p ↦ basisOf gDefs F (context (ampCtx c v (fiberAmp v S α canon)) p) w
      (fun _ ↦ false)) canon hcan hlab]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro p hp
  change (ampCtx c v (fiberAmp v S α canon)).lookupAmp "α" (encode v p) = _
  simp only [ampCtx, Ctx.lookupAmp, List.find?_cons, beq_self_eq_true]
  exact fiberAmp_encode v S α canon hcan p hp

def above (dim base : Nat) : List Nat := (List.range dim).filter (fun q ↦ decide (base ≤ q))

theorem rest_output (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) :
    restWires (v "dim") (Ket.wires gDefs F c (family output)) = above (v "dim") (v "cb") := by
  simp only [restWires, above]
  apply List.filter_congr
  intro q _
  simp only [source_output_mem F c v hv h q, not_lt]

def inputLabel (v : String → Nat) (p : Index) : Nat → Bool :=
  lab0 v (fun q ↦ p.1.testBit q) p.2.2 p.2.1

def outputLabel (T : Tables) (v : String → Nat) (p : Index) : Nat → Bool :=
  lab0 v (fun q ↦ p.1.testBit q)
    ((p.2.2 + contribution T v p.2.1) % v "trunc") p.2.1

/-- Only the supplied source row determines the retained result. -/
theorem row_on_family (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c) (hi : v "i" < v "P")
    (hpre : ∀ α : Nat → ℂ, SProp'.holds gDefs (fuel F v) (ampCtx c v α) gL4StepReq.requires)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v) (C : BaseCom (v "dim"))
    (hB : Block gL4StepReq gDefs (fuel F v) c (v "dim") C) :
    forgetRest (v "dim") (above (v "dim") (v "cb"))
        (c_eval C (superOf (v "dim") S α (fun i ↦ inputLabel v (canon i)))) =
      forgetRest (v "dim") (above (v "dim") (v "cb"))
        (superOf (v "dim") S α (fun i ↦ outputLabel T v (canon i))) := by
  have hr : SProp'.holds gDefs (fuel F v) (ampCtx c v 0) ResourceProof.gL4StepReq.requires := by
    exact hpre 0
  have h := layout v (guard_of_requires F _ v (ampCtx_values c v hv 0) hr)
  have hbd := h.band_dim
  have htc := h.top_cb
  exact framed_on_family F c v hv T hT hi hpre S α canon
    (fun i hi' ↦ by
      obtain ⟨hz, hres, ha⟩ := (HoareLoop4Family.mem_indices v _).mp (hcan i hi')
      exact (mem_rowIdx v _).mpr
        ⟨hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)), hres, ha⟩)
    _ (fun w hw ↦ by
      have := (mem_stepBand v w).mp hw
      simp only [HoareLoop4StepConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      omega)
    (fun w hw ↦ by
      simp only [HoareLoop4StepConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hw
      exact hw.1)
    C hB

#verify_clean fiberAmp_encode
#verify_clean prepared_family
#verify_clean rest_output
#verify_clean row_on_family

end FormalRV.Audit.Gidney2025.HoareLoop4StepConsume
