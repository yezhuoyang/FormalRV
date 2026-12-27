import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftStagePairs
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureSteps
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohStages

/-!
# Spectator labels of the framed `gQftMeasure` family

This module defines the labels of the framed `gQftMeasure` family. A label is the retained readout label
`lab` on the row's named wires (gradient band, data word, record band) and the spectator word `z` on every
other wire (`labZ`). The kickback, the placed adder and the stage move only named wires (`FramesIn`), so the
retained trip identity (`trip_labels`) and stage identities (`update_stage_*`) hold on every spectator
(`trip_labZ`, `stage_labZ`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.QftMeasureFramed

open FormalRV.Framework
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA relA)
open HoareQftMeasureState (Inst Geo lab rail0 rail1 rail2 dataW ctrlW kickT kickR cellAct kickAct
  kickWord kickTrips_le trip_labels update_stage_lo update_stage_hi update_stage_self
  update_stage_rec lab_data_lo testBit_low_top testBit_top)
open HoareQftMeasureLowering (kickTrips)
open HoareLoop1Coherent (trunc trunc_lt trunc_of_high FramesIn writeAll
  writeAll_apply)
open HoareAddNoCarryLabels (addAct fwdAct fwdFold casFold revAct revAct0 revActI revPre0 revPreI
  revFold)

/-! ### Named and spectator wires -/

/-- the wires the row names: the gradient band, the data word and the record band -/
def Named (Q : Inst) (i : Nat) : Prop :=
  (Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g) ∨ (Q.base ≤ i ∧ i < Q.base + Q.w) ∨
    (Q.cb ≤ i ∧ i < Q.cb + (Q.w + (Q.w - 1) * (Q.g - 1)))

instance (Q : Inst) : DecidablePred (Named Q) := fun i ↦ by unfold Named; infer_instance

/-- the spectator wires of the register -/
def spectW (Q : Inst) : List Nat := (List.range Q.dim).filter (fun i ↦ !decide (Named Q i))

theorem mem_spectW (Q : Inst) (i : Nat) : i ∈ spectW Q ↔ i < Q.dim ∧ ¬ Named Q i := by
  simp [spectW]

/-- the readout label with spectator word `z` -/
def labZ (Q : Inst) (z sd sr x k : Nat) : Nat → Bool :=
  writeAll (spectW Q) z.testBit (lab Q sd sr x k)

theorem labZ_named (Q : Inst) (z sd sr x k i : Nat) (h : Named Q i) :
    labZ Q z sd sr x k i = lab Q sd sr x k i := by
  unfold labZ
  rw [writeAll_apply, ite_eq_right (fun hm ↦ ((mem_spectW Q i).mp hm).2 h)]

theorem labZ_spect (Q : Inst) (z sd sr x k i : Nat) (hi : i < Q.dim) (h : ¬ Named Q i) :
    labZ Q z sd sr x k i = z.testBit i := by
  unfold labZ
  rw [writeAll_apply, ite_eq_left ((mem_spectW Q i).mpr ⟨hi, h⟩)]

theorem lab_high (Q : Inst) (G : Geo Q) (sd sr x k i : Nat) (hsr : sr ≤ Q.w) (hi : Q.dim ≤ i) :
    lab Q sd sr x k i = false := by
  have := G.grad_sep; have := G.base_cb; have := G.cb_dim
  unfold lab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- a map that leaves every wire of `P` alone keeps a label false above the register -/
theorem writeAll_high (Q : Inst) (z : Nat) (L : Nat → Bool) (hL : ∀ i, Q.dim ≤ i → L i = false)
    (i : Nat) (hi : Q.dim ≤ i) : writeAll (spectW Q) z.testBit L i = false := by
  rw [writeAll_apply, ite_eq_right (fun hm ↦ by have := ((mem_spectW Q i).mp hm).1; omega), hL i hi]

/-! ### The label maps leave the spectators alone -/

theorem framesIn_update (P : Nat → Prop) (w : Nat) (b : Bool) (hw : ¬ P w) :
    FramesIn P (fun f ↦ update f w b) := by
  intro g s c hs
  have hne : s ≠ w := fun h ↦ hw (h ▸ hs)
  exact update_comm g s w c b hne

theorem framesIn_cxA (P : Nat → Prop) (x y : Nat) (hx : ¬ P x) (hy : ¬ P y) :
    FramesIn P (cxA x y) := by
  intro g s b hs
  have hsx : s ≠ x := fun h ↦ hx (h ▸ hs)
  have hsy : s ≠ y := fun h ↦ hy (h ▸ hs)
  unfold cxA
  rw [update_neq _ _ _ _ (Ne.symm hsy), update_neq _ _ _ _ (Ne.symm hsx)]
  exact update_comm _ _ _ _ _ hsy

theorem framesIn_foldl (P : Nat → Prop) (F : Nat → (Nat → Bool) → Nat → Bool) :
    ∀ n, (∀ m, m < n → FramesIn P (F m)) →
      FramesIn P (fun f ↦ (List.range n).foldl (fun f m ↦ F m f) f)
  | 0, _ => fun _ _ _ _ ↦ rfl
  | n + 1, h => by
    intro g s b hs
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := framesIn_foldl P F n (fun m hm ↦ h m (by omega)) g s b hs
    simp only at ih
    rw [ih]
    exact h n (by omega) _ s b hs

theorem framesIn_ccxA (P : Nat → Prop) (x y z : Nat) (hx : ¬ P x) (hy : ¬ P y) (hz : ¬ P z) :
    FramesIn P (ccxA x y z) := by
  intro g s b hs
  have hsx : s ≠ x := fun h ↦ hx (h ▸ hs)
  have hsy : s ≠ y := fun h ↦ hy (h ▸ hs)
  have hsz : s ≠ z := fun h ↦ hz (h ▸ hs)
  unfold ccxA
  rw [update_neq _ _ _ _ (Ne.symm hsz), update_neq _ _ _ _ (Ne.symm hsx),
    update_neq _ _ _ _ (Ne.symm hsy)]
  exact update_comm _ _ _ _ _ hsz

/-! ### The placed adder leaves every wire outside its band alone -/

section adderBand
variable (off J : Nat)

/-- the wires outside the band of an adder of width `J + 2` at `off` -/
def OffBand (s : Nat) : Prop := ¬ (off ≤ s ∧ s < off + 3 * (J + 2))

theorem offBand_not (i : Nat) (h1 : off ≤ i) (h2 : i < off + 3 * (J + 2)) : ¬ OffBand off J i :=
  fun h ↦ h ⟨h1, h2⟩

theorem framesIn_fwdAct (k : Nat) (hk : k ≤ J) : FramesIn (OffBand off J) (fwdAct off k) := by
  have h := offBand_not off J
  cases k with
  | zero =>
    exact FramesIn.comp (fun f ↦ cxA (off + 2) (off + 3) (ccxA (off + 0) (off + 1) (off + 2) f))
      (cxA (off + 2) (off + 4))
      (FramesIn.comp (ccxA (off + 0) (off + 1) (off + 2)) (cxA (off + 2) (off + 3))
        (framesIn_ccxA _ _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
          (h _ (by omega) (by omega)))
        (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))))
      (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))
  | succ K =>
    exact FramesIn.comp
      (fun f ↦ cxA (off + (3 * (K + 1) + 2)) (off + 3 * ((K + 1) + 1))
        (cxA (off + (3 * K + 2)) (off + (3 * (K + 1) + 2))
          (ccxA (off + 3 * (K + 1)) (off + (3 * (K + 1) + 1)) (off + (3 * (K + 1) + 2)) f)))
      (cxA (off + (3 * (K + 1) + 2)) (off + (3 * ((K + 1) + 1) + 1)))
      (FramesIn.comp
        (fun f ↦ cxA (off + (3 * K + 2)) (off + (3 * (K + 1) + 2))
          (ccxA (off + 3 * (K + 1)) (off + (3 * (K + 1) + 1)) (off + (3 * (K + 1) + 2)) f))
        (cxA (off + (3 * (K + 1) + 2)) (off + 3 * ((K + 1) + 1)))
        (FramesIn.comp
          (ccxA (off + 3 * (K + 1)) (off + (3 * (K + 1) + 1)) (off + (3 * (K + 1) + 2)))
          (cxA (off + (3 * K + 2)) (off + (3 * (K + 1) + 2)))
          (framesIn_ccxA _ _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
            (h _ (by omega) (by omega)))
          (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))))
        (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))))
      (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))

theorem framesIn_revAct (k : Nat) (hk : k ≤ J) : FramesIn (OffBand off J) (revAct off J k) := by
  have h := offBand_not off J
  intro g s b hs
  show revAct off J k (update g s b) = update (revAct off J k g) s b
  unfold revAct
  split_ifs
  · have H : FramesIn (OffBand off J) (revAct0 off) :=
      FramesIn.comp (revPre0 off) (relA (off + 2))
        (FramesIn.comp (cxA (off + 2) (off + 4)) (cxA (off + 2) (off + 3))
          (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))
          (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))))
        (framesIn_update _ _ _ (h _ (by omega) (by omega)))
    exact H g s b hs
  · have H : FramesIn (OffBand off J) (revActI off (J - k)) :=
      FramesIn.comp (revPreI off (J - k)) (relA (off + (3 * (J - k) + 2)))
        (FramesIn.comp
          (fun f ↦ cxA (off + (3 * (J - k) + 2)) (off + 3 * ((J - k) + 1))
            (cxA (off + (3 * (J - k) + 2)) (off + (3 * ((J - k) + 1) + 1)) f))
          (cxA (off + (3 * ((J - k) - 1) + 2)) (off + (3 * (J - k) + 2)))
          (FramesIn.comp (cxA (off + (3 * (J - k) + 2)) (off + (3 * ((J - k) + 1) + 1)))
            (cxA (off + (3 * (J - k) + 2)) (off + 3 * ((J - k) + 1)))
            (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))
            (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))))
          (framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega))))
        (framesIn_update _ _ _ (h _ (by omega) (by omega)))
    exact H g s b hs

/-- an adder of width `J + 2` at `off` leaves every wire outside `[off, off + 3(J + 2))` alone,
below the band as well as above it -/
theorem framesIn_addAct_out : FramesIn (OffBand off J) (addAct off J) := by
  have h := offBand_not off J
  have hfwd : FramesIn (OffBand off J) (fwdFold off (J + 1)) :=
    framesIn_foldl _ (fun k g ↦ fwdAct off k g) (J + 1)
      (fun k hk ↦ framesIn_fwdAct off J k (by omega))
  have hcas : FramesIn (OffBand off J) (casFold off (J + 2)) :=
    framesIn_foldl _ (fun k g ↦ cxA (off + 3 * k) (off + (3 * k + 1)) g) (J + 2)
      (fun k hk ↦ framesIn_cxA _ _ _ (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))
  have hrev : FramesIn (OffBand off J) (revFold off J (J + 1)) :=
    framesIn_foldl _ (fun k g ↦ revAct off J k g) (J + 1)
      (fun k hk ↦ framesIn_revAct off J k (by omega))
  exact FramesIn.comp _ (revFold off J (J + 1))
    (FramesIn.comp (fwdFold off (J + 1)) (casFold off (J + 2)) hfwd hcas) hrev

end adderBand

/-- the wires the kickback of any trip leaves alone: off rail 0 and the readout slots and
off the data word -/
def KickFree (Q : Inst) (s : Nat) : Prop :=
  ¬ (Q.gradBase ≤ s ∧ s < Q.gradBase + 3 * Q.g) ∧ ¬ (Q.base ≤ s ∧ s < Q.base + Q.w) ∧
    ¬ (Q.cb ≤ s ∧ s < Q.cb + Q.w)

theorem framesIn_kickAct (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) :
    FramesIn (KickFree Q) (kickAct Q u) := by
  have hkt := kickTrips_le Q u
  have := G.g2
  apply framesIn_foldl (KickFree Q) (fun m f ↦ cellAct Q u m f) (kickTrips Q.g u)
  intro m hm g s b hs
  have hR : s ≠ kickR Q u m := by
    intro he; apply hs.2.2; unfold kickR at he; omega
  have hC : ¬ KickFree Q (ctrlW Q u) := by
    intro h; apply h.2.1; unfold ctrlW; omega
  have hT : ¬ KickFree Q (kickT Q m) := by
    intro h; apply h.1; unfold kickT; omega
  dsimp only
  unfold cellAct
  rw [update_neq _ _ _ _ (Ne.symm hR)]
  split_ifs
  · exact framesIn_cxA _ _ _ hC hT g s b hs
  · rfl

theorem framesIn_addAct (Q : Inst) (G : Geo Q) :
    FramesIn (fun s ↦ ¬ (Q.gradBase ≤ s ∧ s < Q.gradBase + 3 * Q.g))
      (addAct Q.gradBase (Q.g - 2)) := by
  have hg := G.g2
  have h := framesIn_addAct_out Q.gradBase (Q.g - 2)
  exact fun g s b hs ↦ h g s b (by unfold OffBand; omega)

/-! ### The trip and the stage on spectator labels -/

theorem kickFree_spect (Q : Inst) (s : Nat) (hs : s ∈ spectW Q) : KickFree Q s := by
  have h := ((mem_spectW Q s).mp hs).2
  unfold Named at h
  exact ⟨fun h' ↦ h (Or.inl h'), fun h' ↦ h (Or.inr (Or.inl h')),
    fun h' ↦ h (Or.inr (Or.inr ⟨h'.1, by omega⟩))⟩

theorem trunc_writeAll (Q : Inst) (z : Nat) (L : Nat → Bool)
    (hL : ∀ i, Q.dim ≤ i → L i = false) :
    trunc Q.dim (writeAll (spectW Q) z.testBit L) = writeAll (spectW Q) z.testBit L :=
  trunc_of_high _ (fun i hi ↦ writeAll_high Q z L hL i hi)

/-- kick, adder, unkick on a spectator label: the gradient rail becomes
`(kickWord + k) % 2^g` and nothing else changes -/
theorem trip_labZ (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w)
    (z x k : Nat) :
    kickAct Q u (addAct Q.gradBase (Q.g - 2) (trunc Q.dim (kickAct Q u (labZ Q z u u x k)))) =
      labZ Q z u u x ((kickWord Q u x + k) % 2 ^ Q.g) := by
  have hK := framesIn_kickAct Q G u hu
  have hA := framesIn_addAct Q G
  have hspA : ∀ s ∈ spectW Q, ¬ (Q.gradBase ≤ s ∧ s < Q.gradBase + 3 * Q.g) :=
    fun s hs ↦ (kickFree_spect Q s hs).1
  unfold labZ
  rw [hK.write_all _ (kickFree_spect Q), trunc_writeAll Q z _ (fun i hi ↦ by
    rw [hK.fixes _ i ⟨by have := G.grad_sep; have := G.base_cb; have := G.cb_dim; omega,
      by have := G.base_cb; have := G.cb_dim; omega, by have := G.cb_dim; omega⟩]
    exact lab_high Q G u u x k i hu.le hi),
    hA.write_all _ hspA, hK.write_all _ (kickFree_spect Q), trip_labels Q G u hu x k]

/-- the stage's label map on the readout label, when the outcome is the next readout bit -/
theorem stage_lab (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k : Nat)
    (hx : x < 2 ^ (Q.w - 1 - u)) (hi : Bool) :
    update (update (lab Q u u ((if hi then 2 ^ (Q.w - 1 - u) else 0) + x) k) (dataW Q u)
        (Q.r.testBit u)) (Q.cb + u) (Q.r.testBit u) = lab Q (u + 1) (u + 1) x k := by
  cases hi
  · simp only [Bool.false_eq_true, ite_false, zero_add]
    rw [update_stage_lo Q G u hu x k hx, update_stage_self Q G u hu x k hx,
      update_stage_rec Q G u hu x k hx]
  · simp only [ite_true]
    rw [update_stage_hi Q G u hu x k hx, update_stage_self Q G u hu x k hx,
      update_stage_rec Q G u hu x k hx]

/-- the stage on a spectator label -/
theorem stage_labZ (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (z x k : Nat)
    (hx : x < 2 ^ (Q.w - 1 - u)) (hi : Bool) :
    update (update (labZ Q z u u ((if hi then 2 ^ (Q.w - 1 - u) else 0) + x) k) (dataW Q u)
        (Q.r.testBit u)) (Q.cb + u) (Q.r.testBit u) = labZ Q z (u + 1) (u + 1) x k := by
  have hD : ∀ s ∈ spectW Q, s ≠ dataW Q u := by
    intro s hs he
    apply ((mem_spectW Q s).mp hs).2
    subst he; unfold dataW; right; left; omega
  have hC : ∀ s ∈ spectW Q, s ≠ Q.cb + u := by
    intro s hs he
    apply ((mem_spectW Q s).mp hs).2
    subst he; right; right; omega
  unfold labZ
  have h1 := (framesIn_update (fun s ↦ s ∈ spectW Q) (dataW Q u) (Q.r.testBit u)
    (fun h ↦ hD _ h rfl)).write_all (spectW Q) (fun s hs ↦ hs) z.testBit
    (lab Q u u ((if hi then 2 ^ (Q.w - 1 - u) else 0) + x) k)
  have h2 := (framesIn_update (fun s ↦ s ∈ spectW Q) (Q.cb + u) (Q.r.testBit u)
    (fun h ↦ hC _ h rfl)).write_all (spectW Q) (fun s hs ↦ hs) z.testBit
    (update (lab Q u u ((if hi then 2 ^ (Q.w - 1 - u) else 0) + x) k) (dataW Q u)
      (Q.r.testBit u))
  simp only at h1 h2
  rw [h1, h2, stage_lab Q G u hu x k hx hi]

#verify_clean trip_labZ
#verify_clean stage_labZ

end FormalRV.Audit.Gidney2025.QftMeasureFramed
