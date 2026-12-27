import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohTrip
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentInnerCall

/-!
# One step of a coherent gLoop3 trip as a branch stage

This module proves one step of the coherent `gLoop3` row's outer trip as a record-writing branch stage. The
step's parsed row, read at the parent's call context, moves every reading's branch from the trip family after
`k` steps to the family after `k + 1` steps: its saved reading is appended to the key, its borrow sign to the
amplitude, and its local record band joins the forgotten bands. `tripAmp` and `tripLab` are the trip family's
amplitudes and labels, and `step_stage` is the step from its parsed row alone.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3A2InnerInvariant (accumulator)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open ReadoutGraphSupport (Meets)
open HoareUnloop3StepCells (accW)

/-! ### Where the forgotten bands lie -/

/-- The bands forgotten before step `k` of trip `u`: local, below the step, off the records. -/
def BandOK (v : String → Nat) (u k : Nat) (B : List Nat) : Prop :=
  ∀ w ∈ B, v "cb" ≤ w ∧ w < HoareLoop3Layout.stepBase v (u + 2) k ∧ w ∉ recW v u k

/-- The trip family's amplitudes after `n` records. -/
noncomputable def tripAmp (T : Tables) (v : String → Nat) (n : Nat) (a : Idx → ℂ) : Nat → Idx → ℂ :=
  fun M p ↦ a p * ampAt T v n M p.2

/-- The trip family's labels during trip `u` after `k` steps. -/
noncomputable def tripLab (T : Tables) (v : String → Nat) (u k : Nat) : Nat → Idx → Nat → Bool :=
  fun M p ↦ labAt T v u k M p.1 p.2

theorem stepBase_succ (v : String → Nat) (j k : Nat) :
    HoareLoop3Layout.stepBase v j (k + 1) =
      HoareLoop3Layout.stepBase v j k + HoareLoop3Layout.stepSize v := by
  unfold HoareLoop3Layout.stepBase
  rw [Nat.add_mul, Nat.one_mul]
  omega

section geo
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

theorem span_eq : v "cb" + spanN v = HoareLoop3Layout.localEnd v := by
  unfold spanN HoareLoop3Layout.localEnd HoareLoop3Layout.roundSize HoareLoop3Layout.firstSize
    HoareLoop3Layout.stepSize HoareLoop3State.recordCount
  omega

theorem recW_lt_dim (u k : Nat) (hu : u < v "W3a" - 2) (hk : k ≤ v "W3b") :
    ∀ w ∈ recW v u k, w < v "dim" := by
  intro w hw
  have hf := h.persistent_fit; have hd := h.records_fit; have hl := h.local_fit
  have hs := h.local_before_persistent
  have hm := Nat.mul_le_mul_right (v "W3b") (show u + 1 ≤ v "W3a" - 2 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  have h0 := (HoareLoop3Layout.step_records v h (u + 2) 0 (by omega) (by omega)
    h.inner_pos).2.1
  rcases recW_where v h u k hu hk w hw with h1 | h1 <;> omega

theorem slot_notMem_recW (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    HoareLoop3Layout.slot v (u + 2) k ∉ recW v u k := by
  intro hm
  rw [mem_recW] at hm
  have hs := h.local_before_persistent
  have hrec := (HoareLoop3Layout.step_records v h (u + 2) k (by omega) (by omega) hk).2.2.1
  rcases hm with ⟨u', hu', k', hk', he⟩ | ⟨u', hu', b, hb, he⟩ | ⟨k', hk', he⟩
  · unfold HoareLoop3Layout.slot at he
    rw [show u + 2 - 2 = u by omega, show u' + 2 - 2 = u' by omega] at he
    have := Nat.mul_le_mul_right (v "W3b") (show u' + 1 ≤ u by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · have hrp := (HoareLoop3RoundCalls.record_partition v (u' + 2) (by omega)).1
    have h0 := (HoareLoop3Layout.step_records v h (u' + 2 + 1) 0 (by omega) (by omega)
      h.inner_pos).2.1
    omega
  · unfold HoareLoop3Layout.slot at he
    omega

/-- Every step cell is clean and lies on the helper, address or products, in the step's band,
or at its slot. -/
theorem stepCells_where (u k : Nat) (p : Nat × Bool) (hp : p ∈ stepCells (stepV v u k)) :
    p.2 = false ∧
      ((((v "helpBase" ≤ p.1 ∧ p.1 < v "addrBase" + 2 * v "w3") ∨
          (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ (2 * v "w3"))) ∧ p.1 < v "cb" ∧
          ∀ i < v "ell" + 1, p.1 ≠ v "helpBase" + 1 + 3 * i) ∨
        (HoareLoop3Layout.stepBase v (u + 2) k ≤ p.1 ∧
          p.1 < HoareLoop3Layout.stepBase v (u + 2) k + HoareLoop3Layout.stepSize v) ∨
        p.1 = HoareLoop3Layout.slot v (u + 2) k) := by
  have e4 := h.helper_address; have e5 := h.address_product; have e6 := h.product_records
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have v1 : stepV v u k "helpBase" = v "helpBase" := rfl
  have v2 : stepV v u k "ell" = v "ell" := rfl
  have v3 : stepV v u k "addrBase" = v "addrBase" := rfl
  have v4 : stepV v u k "ppBase" = v "ppBase" := rfl
  have v5 : stepV v u k "w3" = v "w3" := rfl
  have v6 : stepV v u k "cb" = HoareLoop3Layout.stepBase v (u + 2) k := rfl
  have v7 : stepV v u k "rslot" = HoareLoop3Layout.slot v (u + 2) k := rfl
  have v8 : HoareLoop3State.recordCount (stepV v u k) = HoareLoop3Layout.stepSize v := rfl
  simp only [stepCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hp
  rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hp | hp | hp | hp
  · exact ⟨rfl, Or.inl ⟨Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
      by dsimp only; omega, fun i' _ ↦ by dsimp only; omega⟩⟩
  · exact ⟨rfl, Or.inl ⟨Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
      by dsimp only; omega, fun i' _ ↦ by dsimp only; omega⟩⟩
  · subst hp
    exact ⟨rfl, Or.inl ⟨Or.inl ⟨by dsimp only; omega,
      by dsimp only; simp only [ModAddBackRow.flagW]; omega⟩,
      by dsimp only; simp only [ModAddBackRow.flagW]; omega,
      fun i' _ ↦ by dsimp only; simp only [ModAddBackRow.flagW]; omega⟩⟩
  · unfold HoareLoop3State.address HoareLoop1CopyCells.wordCells at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi := List.mem_range.mp hi
    exact ⟨Nat.zero_testBit _, Or.inl ⟨Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
      by dsimp only; omega, fun i' _ ↦ by dsimp only; omega⟩⟩
  · unfold HoareLoop3State.products at hp
    obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    change i < 2 ^ (2 * v "w3") at hi
    exact ⟨rfl, Or.inl ⟨Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
      by dsimp only; omega, fun i' _ ↦ by dsimp only; omega⟩⟩
  · unfold HoareLoop3State.records at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      exact ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
    · rw [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, Or.inr (Or.inr v7)⟩

end geo

#verify_clean stepBase_succ
#verify_clean span_eq
#verify_clean recW_lt_dim
#verify_clean slot_notMem_recW
#verify_clean stepCells_where

/-! ### The step on a trip family -/

section stage
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- A trip label meets the step's admission cells. -/
theorem labAt_meets (u k M z d : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") :
    Meets (stepCells (stepV v u k)) (labAt T v u k M z d) := by
  have e1 := h.dlog_residue; have e3 := h.residue_helper; have e4 := h.helper_address
  have e5 := h.address_product; have e6 := h.product_records
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have hs := h.local_before_persistent
  have hsr := HoareLoop3Layout.step_records v h (u + 2) k (by omega) (by omega) hk
  have hsp := span_eq v h
  have hloc : v "cb" ≤ HoareLoop3Layout.localEnd v := by
    unfold HoareLoop3Layout.localEnd; omega
  intro p hp
  obtain ⟨hp2, hw⟩ := stepCells_where v h u k p hp
  rw [hp2]
  have e2 := h.dlog_windows
  rcases hw with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | h1
  · rw [labAt_low F c v hv h aenv ht T hT hold u k M z d p.1 hu hk.le h2 (fun i hi ↦ h3 i hi), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite]
    split_ifs <;> first | rfl | omega
  · have hmono : HoareLoop3Layout.stepBase v (u + 2) 0 ≤
        HoareLoop3Layout.stepBase v (u + 2) k := by
      unfold HoareLoop3Layout.stepBase; omega
    unfold labAt
    rw [writeBits_notMem _ _ _ _ (fun hm ↦ by
        rcases recW_where v h u k hu hk.le _ hm with h3 | h3 <;> omega),
      rail1W, HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  · have hm := Nat.mul_le_mul_right (v "W3b") (show u + 1 ≤ v "W3a" - 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    have hsl : HoareLoop3Layout.slot v (u + 2) k = v "recBase" + u * v "W3b" + k := by
      unfold HoareLoop3Layout.slot; rw [show u + 2 - 2 = u by omega]
    have hsv : savedN v = (v "W3a" - 2) * v "W3b" := rfl
    rw [h1]
    unfold labAt
    rw [writeBits_notMem _ _ _ _ (slot_notMem_recW v h u k hu hk), rail1W,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), labR,
      HoareConstAddCoherent.writeBits_ite3, ite_eq_right (by omega), lab0_ite,
      ite_eq_left ⟨by omega, by omega⟩]

/-- The step's words read only wires below `cb`. -/
theorem stepWord_congr (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (f f' : Nat → Bool) (hff : ∀ q < v "cb", f q = f' q) :
    stepWord (stepV v u k) aenv f = stepWord (stepV v u k) aenv f' := by
  have e1 := h.dlog_residue; have e2 := h.dlog_windows; have e3 := h.residue_helper
  have e7 := h.padded_residue; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hjw : (u + 2) * v "w3" + v "w3" ≤ v "W3a" * v "w3" := by
    have := Nat.mul_le_mul_right (v "w3") (show u + 2 + 1 ≤ v "W3a" by omega)
    rwa [Nat.succ_mul] at this
  have hkw : k * v "w3" + v "w3" ≤ v "W3b" * v "w3" := by
    have := Nat.mul_le_mul_right (v "w3") (show k + 1 ≤ v "W3b" by omega)
    rwa [Nat.succ_mul] at this
  have h1 : dlogWin (stepV v u k) f = dlogWin (stepV v u k) f' := by
    unfold dlogWin
    apply FormalRV.QParamSpec.Hoare.bitWord_congr
    intro i hi
    change i < v "w3" at hi
    apply hff
    change v "dlogBase" + 3 * ((u + 2) * v "w3") + 1 + 3 * i < v "cb"
    omega
  have h2 : resWin (stepV v u k) f = resWin (stepV v u k) f' := by
    unfold resWin
    apply FormalRV.QParamSpec.Hoare.bitWord_congr
    intro i hi
    change i < v "w3" at hi
    apply hff
    change v "resBase" + 3 * (k * v "w3") + 1 + 3 * i < v "cb"
    omega
  have h3 : accW (stepV v u k) f = accW (stepV v u k) f' := by
    unfold accW
    apply FormalRV.QParamSpec.Hoare.bitWord_congr
    intro i hi
    change i < v "ell" + 1 at hi
    apply hff
    change v "helpBase" + (3 * i + 1) < v "cb"
    omega
  unfold stepWord
  rw [h1, h2, h3]

end stage

section band
variable (v : String → Nat) (h : HoareLoop3Layout.Layout v)
include h

/-- The step's band joins the forgotten bands below the next step. -/
theorem band_next (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") (B : List Nat)
    (hB : BandOK v u k B) :
    BandOK v u (k + 1) (HoareLoop3StepCells.band (stepV v u k) ++ B) := by
  have hs := h.local_before_persistent
  have hsr := HoareLoop3Layout.step_records v h (u + 2) k (by omega) (by omega) hk
  have hmono : HoareLoop3Layout.stepBase v (u + 2) 0 ≤ HoareLoop3Layout.stepBase v (u + 2) k := by
    unfold HoareLoop3Layout.stepBase; omega
  intro w hw
  rw [stepBase_succ]
  rcases List.mem_append.mp hw with hw | hw
  · rw [HoareLoop3StepCells.mem_band] at hw
    change HoareLoop3Layout.stepBase v (u + 2) k ≤ w ∧
      w < HoareLoop3Layout.stepBase v (u + 2) k + HoareLoop3Layout.stepSize v at hw
    refine ⟨by omega, by omega, fun hm ↦ ?_⟩
    rw [recW_succ, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · rcases recW_where v h u k hu hk.le w hm with h1 | h1 <;> omega
    · omega
  · obtain ⟨h1, h2, h3⟩ := hB w hw
    refine ⟨h1, by omega, fun hm ↦ ?_⟩
    rw [recW_succ, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact h3 hm
    · omega

end band

#verify_clean labAt_meets
#verify_clean stepWord_congr
#verify_clean band_next

/-! ### The step stage -/

section stage2
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- Step `k` of trip `u`: the trip family after `k` steps goes to the family after `k + 1`
steps, from the step's parsed row alone. -/
theorem step_stage (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") (B : List Nat)
    (hB : BandOK v u k B) (a : Idx → ℂ) (rho : DensityMat (v "dim"))
    (I : BrInv (recW v u k) B (S0 v) (tripAmp T v (recW v u k).length a) (tripLab T v u k) rho) :
    BrInv (recW v u (k + 1)) (HoareLoop3StepCells.band (stepV v u k) ++ B) (S0 v)
      (tripAmp T v (recW v u (k + 1)).length a) (tripLab T v u (k + 1))
      (c_eval (HoareLoop3A2Lowering.command (stepV v u k) aenv) rho) := by
  have hvs : ∀ s, (HoareLoop3A2ParentCall.context c v (u + 2) k).lookupVar s =
      (stepV v u k s : ℂ) := HoareLoop3CoherentInnerCall.call_context_values c v (u + 2) k hv
  have hts : ∀ n, (HoareLoop3A2ParentCall.context c v (u + 2) k).lookupArr "Tanf" n =
      (arrAt aenv "Tanf" n : ℂ) := fun n ↦ ht n
  have hrs : (HoareLoop3A2ParentCall.context c v (u + 2) k).recBase = stepV v u k "top" := rfl
  have hreq := HoareLoop3A2ParentCall.requires (HoareLoop3StepValue.fuel 0 (stepV v u k)) c v h
    hv (u + 2) k (by omega) (by omega) hk
  have hs := h.local_before_persistent; have hlf := h.local_fit; have hrf := h.records_fit
  have e3 := h.residue_helper; have e4 := h.helper_address; have e5 := h.address_product
  have e6 := h.product_records; have hpw := Nat.two_pow_pos (2 * v "w3")
  have hsr := HoareLoop3Layout.step_records v h (u + 2) k (by omega) (by omega) hk
  have hmono : HoareLoop3Layout.stepBase v (u + 2) 0 ≤ HoareLoop3Layout.stepBase v (u + 2) k := by
    unfold HoareLoop3Layout.stepBase; omega
  have v1 : stepV v u k "helpBase" = v "helpBase" := rfl
  have v2 : stepV v u k "ell" = v "ell" := rfl
  have v7 : stepV v u k "rslot" = HoareLoop3Layout.slot v (u + 2) k := rfl
  have hN : ∀ w, w ∈ strideWires (stepV v u k "rslot") 1 1 ↔
      w = HoareLoop3Layout.slot v (u + 2) k := by
    intro w
    simp only [strideWires, List.range_one, List.map_cons, List.map_nil, List.mem_singleton,
      Nat.mul_zero, Nat.add_zero]
    rfl
  have hRm : ∀ w, w ∈ HoareLoop3StepCells.band (stepV v u k) ↔
      HoareLoop3Layout.stepBase v (u + 2) k ≤ w ∧
        w < HoareLoop3Layout.stepBase v (u + 2) k + HoareLoop3Layout.stepSize v := fun w ↦
    HoareLoop3StepCells.mem_band _ w
  have hWd := recW_lt_dim v h u k hu hk.le
  have hBd : ∀ w ∈ B, w < v "dim" := fun w hw ↦ by have := hB w hw; omega
  have hcells : ∀ p ∈ stepCells (stepV v u k), p.1 < v "dim" ∧ p.1 ∉ B := by
    intro p hp
    obtain ⟨-, hw⟩ := stepCells_where v h u k p hp
    refine ⟨by rcases hw with ⟨-, h2, -⟩ | ⟨-, h2⟩ | h2 <;> omega, fun hpB ↦ ?_⟩
    have := hB p.1 hpB
    rcases hw with ⟨-, h2, -⟩ | ⟨h1, -⟩ | h2 <;> omega
  have hnotR (q : Nat) (hq : v "cb" ≤ q) : ¬ isRail1 (stepV v u k) q :=
    not_rail1 _ _ (Or.inr (Or.inl (by rw [v1, v2]; omega)))
  have I' := stage_branch (recW v u k) B (HoareLoop3StepCells.band (stepV v u k))
    (strideWires (stepV v u k "rslot") 1 1) hWd hBd
    (fun w hw ↦ by have := (hRm w).mp hw; omega)
    (fun w hw ↦ by rw [hN] at hw; omega)
    (fun w hw q hq he ↦ (hB w hw).2.2 (he ▸ hq))
    (fun w hw q hq he ↦ by
      have := (hRm w).mp hw
      rcases recW_where v h u k hu hk.le q hq with h1 | h1 <;> omega)
    (fun w hw q hq ↦ by have := hB w hw; rw [hN] at hq; omega)
    (fun w hw q hq ↦ by have := (hRm w).mp hw; rw [hN] at hq; omega)
    (S0 v) _ _ rho I (Meets (stepCells (stepV v u k)))
    (fun f f' hag hf p hp ↦ by
      rw [← hag p.1 (hcells p hp).1 (hcells p hp).2]; exact hf p hp)
    (fun m _ x _ ↦ labAt_meets F c v hv h aenv ht T hT hold u k m x.1 x.2 hu hk)
    (HoareLoop3A2Lowering.command (stepV v u k) aenv) (stepPhi (stepV v u k) aenv)
    (stepOut (stepV v u k) aenv)
    (fun s f _ w hw ↦ by
      have := hB w hw
      unfold stepOut
      rw [ite_eq_right (show ¬ w = stepV v u k "rslot" by rw [v7]; omega),
        ite_eq_right (hnotR w this.1)])
    (fun s f _ w hw ↦ by
      have hne : ¬ w = HoareLoop3Layout.slot v (u + 2) k := fun he ↦
        slot_notMem_recW v h u k hu hk (he ▸ hw)
      have hcb : v "cb" ≤ w := by
        rcases recW_where v h u k hu hk.le w hw with h1 | h1 <;> omega
      unfold stepOut
      rw [ite_eq_right (show ¬ w = stepV v u k "rslot" by rw [v7]; exact hne),
        ite_eq_right (hnotR w hcb)])
    (fun s hs f _ ↦ by
      unfold keyL
      apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ hs).mpr
      intro i hi
      have hi0 : i = 0 := by simp [strideWires] at hi; omega
      subst hi0
      simp [strideWires, stepOut])
    (fun s f f' _ _ hag w hw hwB ↦ by
      have hsr' : stepRes (stepV v u k) aenv f = stepRes (stepV v u k) aenv f' := by
        unfold stepRes
        rw [stepWord_congr F c v hv h aenv ht T hT hold u k hu hk f f' (fun q hq ↦
          hag q (by omega) (fun hqB ↦ by have := hB q hqB; omega))]
      unfold stepOut
      rw [hsr', hag w hw hwB])
    (fun s f f' _ _ hag ↦ by
      unfold stepPhi stepPh
      rw [stepWord_congr F c v hv h aenv ht T hT hold u k hu hk f f' (fun q hq ↦
        hag q (by omega) (fun hqB ↦ by have := hB q hqB; omega))])
    (fun f g hf hg ↦ step_classical 0 aenv (HoareLoop3A2ParentCall.context c v (u + 2) k)
      (stepV v u k) hvs hts hrs hreq f g hf hg)
    (fun s hs f g hf hg ↦ by
      rw [forgetRest_append, forgetRest_append]
      exact congrArg (forgetRest (v "dim") B)
        (step_pair 0 aenv (HoareLoop3A2ParentCall.context c v (u + 2) k) (stepV v u k) hvs hts
          hrs hreq s (by simpa [strideWires] using! hs) f g hf hg))
  have hWN : recW v u k ++ strideWires (stepV v u k "rslot") 1 1 = recW v u (k + 1) := by
    rw [recW_succ]
    simp only [strideWires, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero,
      Nat.add_zero]
    rfl
  rw [hWN] at I'
  have hlen : (recW v u (k + 1)).length = (recW v u k).length + 1 := by
    rw [recW_length, recW_length]; omega
  refine brInv_congr I' (recW_lt_dim v h u (k + 1) hu hk) (fun m hm x _ ↦ ?_)
    (fun m hm x _ q _ ↦ ?_)
  · unfold tripAmp tripLab
    rw [step_phi F c v hv h aenv ht T hT hold u k _ _ _ _ hu hk, mul_assoc,
      amp_step T v u k m x.2 hk (by rw [← hlen]; exact hm)]
  · unfold tripLab
    rw [step_label F c v hv h aenv ht T hT hold u k (m % 2 ^ (recW v u k).length) x.1 x.2
      (m / 2 ^ (recW v u k).length) hu hk (Nat.mod_lt _ (Nat.two_pow_pos _)) q,
      Nat.mod_add_div]

end stage2

#verify_clean step_stage

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
