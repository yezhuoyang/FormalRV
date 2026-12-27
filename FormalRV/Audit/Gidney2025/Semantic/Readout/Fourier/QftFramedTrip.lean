import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftFramedFamily

/-!
# Stages, kickbacks and adders of the framed `gQftMeasure` readout

This module treats the framed `gQftMeasure` readout as branch-invariant stages. The stage calls are read
through their rows (`StageRows`, from the framed `gQftStage` row), the adder calls through theirs
(`AdderRows`, from the placed `gidneyAddNoCarry` row); the kickback cells are the unit's own body. A stage
moves the canonical family of `u` stages to that of `u + 1` (`stage_step`, with `hcomb_core`); within a trip
the kickback moves labels by `kickAct` (`kick_step`) and the adder by `addAct`, its records joining the
forgotten wires (`adder_step`), and the trip moves the family to the pre-stage family (with `reindex_core`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.QftMeasureFramed

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf cif_pair_channel cifKappa cifSem)
open HoareQftMeasureState (Inst Geo lab dataW ctrlW kickT kickR cellAct kickAct kickTrips_le
  lab_rec kickWord)
open HoareQftMeasureLowering (kick kickCell kickTrips adderRec)
open HoareQftMeasureSteps (kickFold_rest amp preAmp)
open HoareAddNoCarryCoherent (cnot_pair)
open HoareAddNoCarryLabels (addAct)
open HoareAddNoCarryChain (recsD mem_recsD)
open HoareLoop3Coherent (BrInv keyL keyBranch keyL_congr stage_plain stage_branch)
open HoareLoop1Coherent (trunc trunc_lt trunc_of_high outerOf_trunc keep_of_framesIn pi_of_framesIn stage_keyed agree_of_key AdderAdm FramesIn)
open FormalRV.Examples.MeasAdder.Spec (cxA)

/-! ### The readout slots -/

/-- the readout slots written after `u` stages -/
def Wr (Q : Inst) (u : Nat) : List Nat := (List.range u).map (fun j ↦ Q.cb + j)

theorem Wr_succ (Q : Inst) (u : Nat) : Wr Q (u + 1) = Wr Q u ++ [Q.cb + u] := by
  simp [Wr, List.range_succ]

theorem Wr_length (Q : Inst) (u : Nat) : (Wr Q u).length = u := by simp [Wr]

theorem mem_Wr (Q : Inst) (u w : Nat) : w ∈ Wr Q u ↔ ∃ j, j < u ∧ w = Q.cb + j := by
  simp only [Wr, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem keyL_clab (Q : Inst) (G : Geo Q) (u M : Nat) (i : Idx) (hu : u ≤ Q.w)
    (hM : M < 2 ^ u) : keyL (Wr Q u) (clab Q u M i) = M := by
  have hMw : M < 2 ^ Q.w := lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hu)
  unfold keyL
  apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ (by rwa [Wr_length])).mpr
  intro j hj
  rw [Wr_length] at hj
  have hg : (Wr Q u).getD j 0 = Q.cb + j := by
    simp [Wr, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [hg]
  unfold clab
  rw [labZ_named _ _ _ _ _ _ _ (by right; right; unfold Qr; dsimp only; omega)]
  exact lab_rec (Qr Q M) (geo_r Q G M hMw) _ _ _ _ _ hj

/-! ### Rows of the callees, as the trip reads them -/

/-- the stage's rows at stage `u`: classical on its record, and each reading moves a pair -/
structure StageRows (Q : Inst) (u : Nat) (C : BaseCom Q.dim) : Prop where
  cl : ∀ f g, f (Q.cb + u) = false → g (Q.cb + u) = false →
    ClassicalOnWires Q.dim [Q.cb + u] (c_eval C (outerOf Q.dim f g))
  br : ∀ k < 2, ∀ f g, f (Q.cb + u) = false → g (Q.cb + u) = false →
    keyBranch Q.dim [Q.cb + u] k (c_eval C (outerOf Q.dim f g)) =
      (sφ (dataW Q u) k f * star (sφ (dataW Q u) k g)) •
        outerOf Q.dim (sπ (dataW Q u) (Q.cb + u) k f) (sπ (dataW Q u) (Q.cb + u) k g)

/-- the adder's rows at trip `u`: admitted pairs move to the pair of added labels once the
adder's records are forgotten -/
structure AdderRows (Q : Inst) (u : Nat) (C : BaseCom Q.dim) : Prop where
  rows : ∀ f g, AdderAdm (Q.g - 2) (adderRec Q.w Q.g Q.cb u) Q.gradBase f →
    AdderAdm (Q.g - 2) (adderRec Q.w Q.g Q.cb u) Q.gradBase g →
    forgetRest Q.dim (recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1))
        (c_eval C (outerOf Q.dim f g)) =
      forgetRest Q.dim (recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1))
        (outerOf Q.dim (addAct Q.gradBase (Q.g - 2) (trunc Q.dim f))
          (addAct Q.gradBase (Q.g - 2) (trunc Q.dim g)))

/-! ### A changed family with the same branch states -/

theorem brInv_family {dim : Nat} {ι ι' : Type} {W B : List Nat} {S : Finset ι}
    {a : Nat → ι → ℂ} {L : Nat → ι → Nat → Bool} {S' : Finset ι'} {a' : Nat → ι' → ℂ}
    {L' : Nat → ι' → Nat → Bool} {rho : DensityMat dim} (I : BrInv W B S a L rho)
    (he : ∀ m < 2 ^ W.length, superOf dim S (a m) (L m) = superOf dim S' (a' m) (L' m))
    (hk : ∀ m < 2 ^ W.length, ∀ x ∈ S', keyL W (L' m x) = m) : BrInv W B S' a' L' rho :=
  ⟨I.pos, I.cl, fun m hm ↦ by rw [I.br m hm, he m hm], hk⟩

/-- the non-gradient wires, which the adder leaves alone -/
def OffGrad (Q : Inst) (s : Nat) : Prop := ¬ (Q.gradBase ≤ s ∧ s < Q.gradBase + 3 * Q.g)

theorem bitWord_one (b : Nat → Bool) : bitWord b 1 = if b 0 then 1 else 0 := by
  cases h : b 0 <;> simp [bitWord, h]

theorem key_split (u M : Nat) (hM : M < 2 ^ (u + 1)) :
    M = M % 2 ^ u + 2 ^ u * (M / 2 ^ u) ∧ M % 2 ^ u < 2 ^ u ∧ M / 2 ^ u < 2 := by
  refine ⟨(Nat.mod_add_div M (2 ^ u)).symm, Nat.mod_lt _ (Nat.two_pow_pos u), ?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)).mpr
  rw [pow_succ] at hM; omega

section steps
variable (Q : Inst) (G : Geo Q) (α : Nat → ℂ)
include G

theorem Wr_lt (u : Nat) (hu : u ≤ Q.w) : ∀ w ∈ Wr Q u, w < Q.dim := by
  intro w hw
  obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u w).mp hw
  have := G.cb_dim; omega

/-! ### The stage -/

/-- The stage `u` moves the pre-stage family to the canonical family of `u + 1` stages. -/
theorem stage_step (u : Nat) (hu : u < Q.w) (B : List Nat)
    (hB : ∀ w ∈ B, Q.cb + Q.w ≤ w ∧ w < Q.dim) (C : BaseCom Q.dim) (R : StageRows Q u C)
    (rho : DensityMat Q.dim)
    (I : BrInv (Wr Q u) B (SS Q u) (pamp Q α u) (clab Q u) rho) :
    BrInv (Wr Q (u + 1)) B (SS Q (u + 1)) (camp Q α (u + 1)) (clab Q (u + 1))
      (c_eval C rho) := by
  have hcb := G.cb_dim; have hbc := G.base_cb; have hgb := G.grad_sep
  have hW := Wr_lt Q G u hu.le
  have hB' : ∀ w ∈ B, w < Q.dim := fun w hw ↦ (hB w hw).2
  have hN : ∀ w ∈ [Q.cb + u], w < Q.dim := by
    intro w hw; rw [List.mem_singleton] at hw; subst hw; omega
  have hWB : ∀ w ∈ B, ∀ q ∈ Wr Q u, q ≠ w := by
    intro w hw q hq he
    obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u q).mp hq
    have := (hB w hw).1; omega
  have hNB : ∀ w ∈ B, ∀ q ∈ [Q.cb + u], q ≠ w := by
    intro w hw q hq he
    rw [List.mem_singleton] at hq; subst hq
    have := (hB w hw).1; omega
  have hq : dataW Q u ∉ B := fun h ↦ by have := (hB _ h).1; unfold dataW at this; omega
  have hmb : Q.cb + u ∉ B := fun h ↦ by have := (hB _ h).1; omega
  have S := stage_branch (Wr Q u) B [] [Q.cb + u] hW hB' (fun w hw ↦ absurd hw List.not_mem_nil)
    hN hWB (fun w hw ↦ absurd hw List.not_mem_nil) hNB (fun w hw ↦ absurd hw List.not_mem_nil)
    (SS Q u) (pamp Q α u) (clab Q u) rho I (fun f ↦ f (Q.cb + u) = false)
    (fun f f2 hag hf ↦ by
      beta_reduce at hf ⊢
      rw [← hag _ (by omega) hmb]; exact hf)
    (fun m hm i hi ↦ by
      beta_reduce
      unfold clab
      rw [labZ_named _ _ _ _ _ _ _ (by right; right; unfold Qr; dsimp only; omega)]
      unfold lab Qr; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
    C (sφ (dataW Q u)) (sπ (dataW Q u) (Q.cb + u))
    (fun k f _ w hw ↦ by
      unfold sπ
      rw [update_neq _ _ _ _ (show w ≠ Q.cb + u from fun he ↦ hmb (he ▸ hw)),
        update_neq _ _ _ _ (show w ≠ dataW Q u from fun he ↦ hq (he ▸ hw))])
    (fun k f _ w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u w).mp hw
      unfold sπ
      rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by unfold dataW; omega)])
    (fun k hk f _ ↦ by
      have hk' : k < 2 := by simpa using! hk
      unfold keyL
      rw [List.length_singleton, bitWord_one]
      simp only [List.getD_cons_zero]
      unfold sπ
      rw [update_eq]
      interval_cases k <;> rfl)
    (fun k f f2 _ _ hag w hw hwB ↦ by
      unfold sπ
      by_cases h1 : w = Q.cb + u
      · subst h1; rw [update_eq, update_eq]
      · rw [update_neq _ _ _ _ h1, update_neq _ _ _ _ h1]
        by_cases h2 : w = dataW Q u
        · subst h2; rw [update_eq, update_eq]
        · rw [update_neq _ _ _ _ h2, update_neq _ _ _ _ h2]
          exact hag w hw hwB)
    (fun k f f2 _ _ hag ↦ by
      unfold sφ bit
      rw [hag (dataW Q u) (by unfold dataW; omega) hq])
    (fun f g hf hg ↦ R.cl f g hf hg)
    (fun k hk f g hf hg ↦ by
      rw [R.br k (by simpa using! hk) f g hf hg])
  rw [← Wr_succ] at S
  simp only [Wr_length] at S
  refine brInv_family S (fun M hM ↦ ?_) (fun M hM i _ ↦ ?_)
  · rw [Wr_length] at hM
    obtain ⟨hMe, hm, hk'⟩ := key_split u M hM
    rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket,
      FormalRV.QParamSpec.BasisTransport.superOf_eq_ket]
    have hv : ∑ i ∈ SS Q u, (pamp Q α u (M % 2 ^ u) i *
          sφ (dataW Q u) (M / 2 ^ u) (clab Q u (M % 2 ^ u) i)) •
          f_to_vec Q.dim (sπ (dataW Q u) (Q.cb + u) (M / 2 ^ u) (clab Q u (M % 2 ^ u) i)) =
        ∑ i ∈ SS Q (u + 1), camp Q α (u + 1) M i • f_to_vec Q.dim (clab Q (u + 1) M i) := by
      rw [sum_SS, sum_SS]
      refine Finset.sum_congr rfl (fun z _ ↦ Finset.sum_congr rfl (fun s hs ↦ ?_))
      rw [Finset.mem_range] at hs
      have e := hcomb_core Q G u hu s hs (M % 2 ^ u) (M / 2 ^ u) hm hk' z
        (α (z + 2 ^ Q.dim * s))
      rw [← hMe] at e
      exact e
    rw [hv]
  · rw [Wr_length] at hM
    exact keyL_clab Q G (u + 1) M i hu hM

/-! ### The kickback -/

theorem kick_pair (u : Nat) (hu : u < Q.w) (f g : Nat → Bool)
    (hfg : ∀ m, m < kickTrips Q.g u → f (kickR Q u m) = g (kickR Q u m)) :
    ∀ n, n ≤ kickTrips Q.g u →
      c_eval ((List.range n).foldl (fun acc k ↦ Com.useq acc
          (kickCell Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u (1 + k))) Com.cskip)
        (outerOf Q.dim f g) =
      outerOf Q.dim ((List.range n).foldl (fun f m ↦ cellAct Q u m f) f)
        ((List.range n).foldl (fun f m ↦ cellAct Q u m f) g)
  | 0, _ => by simp
  | n + 1, hn => by
    have hkt := kickTrips_le Q u
    have hg := G.g2; have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      kick_pair u hu f g hfg n (by omega)]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show c_eval (Com.meas (kickR Q u n) (Com.embedU (BaseUCom.CNOT (ctrlW Q u) (kickT Q n)))
      Com.cskip) _ = _
    rw [cif_pair_channel Q.dim (kickR Q u n) (by unfold kickR; omega) _
      (cxA (ctrlW Q u) (kickT Q n)) (fun _ _ ↦ 1)
      (fun f g ↦ by
        rw [cnot_pair Q.dim _ _ (by unfold ctrlW; omega) (by unfold kickT; omega)
          (by unfold ctrlW kickT; omega), one_smul])]
    have e1 : (List.range n).foldl (fun f m ↦ cellAct Q u m f) f (kickR Q u n) =
        (List.range n).foldl (fun f m ↦ cellAct Q u m f) g (kickR Q u n) := by
      rw [kickFold_rest Q u f n _ (fun m hm ↦ by unfold kickR kickT; omega),
        kickFold_rest Q u g n _ (fun m hm ↦ by unfold kickR kickT; omega)]
      exact hfg n (by omega)
    simp only [cifKappa, ite_eq_left e1, ite_self, one_smul]
    rfl

theorem kick_rows (u : Nat) (hu : u < Q.w) (f g : Nat → Bool)
    (hk : keyL (Wr Q u) f = keyL (Wr Q u) g) :
    c_eval (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u) (outerOf Q.dim f g) =
      outerOf Q.dim (kickAct Q u f) (kickAct Q u g) :=
  kick_pair Q G u hu f g (fun m hm ↦ agree_of_key _ f g hk (kickR Q u m)
    ((mem_Wr Q u (kickR Q u m)).mpr ⟨u - 1 - m, by have := kickTrips_le Q u; omega,
      by unfold kickR; have := kickTrips_le Q u; omega⟩)) _ le_rfl

theorem kickFree_B (B : List Nat) (hB : ∀ w ∈ B, Q.cb + Q.w ≤ w ∧ w < Q.dim) :
    ∀ w ∈ B, KickFree Q w := by
  intro w hw
  have := (hB w hw).1; have := G.grad_sep; have := G.base_cb
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The kickback of trip `u` on the invariant: labels move by `kickAct`. -/
theorem kick_step (u : Nat) (hu : u < Q.w) (B : List Nat)
    (hB : ∀ w ∈ B, Q.cb + Q.w ≤ w ∧ w < Q.dim) {ι : Type} (S : Finset ι)
    (a : Nat → ι → ℂ) (L : Nat → ι → Nat → Bool) (rho : DensityMat Q.dim)
    (I : BrInv (Wr Q u) B S a L rho) :
    BrInv (Wr Q u) B S a (fun m x ↦ kickAct Q u (trunc Q.dim (L m x)))
      (c_eval (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u) rho) := by
  have hW := Wr_lt Q G u hu.le
  have hB' : ∀ w ∈ B, w < Q.dim := fun w hw ↦ (hB w hw).2
  have hWB : ∀ w ∈ B, ∀ q ∈ Wr Q u, q ≠ w := by
    intro w hw q hq he
    obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u q).mp hq
    have := (hB w hw).1; omega
  have hK := framesIn_kickAct Q G u hu
  have hBK := kickFree_B Q G B hB
  have h := stage_keyed (Wr Q u) B [] hW hB' (fun w hw ↦ absurd hw List.not_mem_nil) hWB
    (fun w hw ↦ absurd hw List.not_mem_nil) S a L rho I (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u) (fun _ ↦ 1)
    (fun f ↦ kickAct Q u (trunc Q.dim f))
    (fun f _ w hw ↦ keep_of_framesIn B hB' (KickFree Q) hBK (kickAct Q u) hK f w hw)
    (fun f _ w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u w).mp hw
      have := G.grad_sep; have := G.base_cb; have := G.cb_dim; have := G.g2
      show kickAct Q u (trunc Q.dim f) (Q.cb + j) = f (Q.cb + j)
      unfold kickAct
      rw [kickFold_rest Q u _ _ _ (fun m hm ↦ by unfold kickT; omega),
        trunc_lt f (by omega)])
    (fun f f2 _ _ hag w _ hw ↦ pi_of_framesIn B hB' (KickFree Q) hBK (kickAct Q u) hK f f2
      hag w hw)
    (fun _ _ _ _ _ ↦ rfl)
    (fun m _ f g _ _ hf hg ↦ by
      rw [← outerOf_trunc Q.dim f g, kick_rows Q G u hu _ _ (by
        rw [keyL_congr _ _ f (fun q hq ↦ trunc_lt f (hW q hq)),
          keyL_congr _ _ g (fun q hq ↦ trunc_lt g (hW q hq)), hf, hg])]
      simp only [mul_one, star_one, one_smul])
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr h hW (fun m _ x _ ↦ mul_one _) (fun m _ x _ q _ ↦ rfl)

/-! ### The adder -/

theorem adderRec_ge (u : Nat) : Q.cb + Q.w ≤ adderRec Q.w Q.g Q.cb u := by
  unfold adderRec; omega

theorem adderRec_top (u : Nat) (hu : 1 ≤ u) (huw : u < Q.w) :
    adderRec Q.w Q.g Q.cb u + (Q.g - 2 + 1) ≤ Q.dim := by
  have hg := G.g2; have hcd := G.cb_dim
  unfold adderRec
  have : (u - 1) * (Q.g - 1) + (Q.g - 1) ≤ (Q.w - 1) * (Q.g - 1) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The adder of trip `u` on the invariant: labels move by `addAct`, its records join the
forgotten wires. -/
theorem adder_step (u : Nat) (hu : 1 ≤ u) (huw : u < Q.w)
    (B : List Nat) (hB : ∀ w ∈ B, Q.cb + Q.w ≤ w ∧ w < adderRec Q.w Q.g Q.cb u)
    (C : BaseCom Q.dim) (R : AdderRows Q u C) {ι : Type} (S : Finset ι) (a : Nat → ι → ℂ)
    (L : Nat → ι → Nat → Bool) (rho : DensityMat Q.dim) (I : BrInv (Wr Q u) B S a L rho)
    (hL : ∀ m < 2 ^ (Wr Q u).length, ∀ x ∈ S,
      AdderAdm (Q.g - 2) (adderRec Q.w Q.g Q.cb u) Q.gradBase (L m x)) :
    BrInv (Wr Q u) (recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1) ++ B) S a
      (fun m x ↦ addAct Q.gradBase (Q.g - 2) (trunc Q.dim (L m x))) (c_eval C rho) := by
  have hg := G.g2; have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim
  have htop := adderRec_top Q G u hu huw
  have hge := adderRec_ge Q G u
  have hW := Wr_lt Q G u huw.le
  have hB' : ∀ w ∈ B, w < Q.dim := fun w hw ↦ by have := (hB w hw).2; omega
  have hR : ∀ w ∈ recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1), w < Q.dim := by
    intro w hw; have := (mem_recsD _ _ _).mp hw; omega
  have hWB : ∀ w ∈ B, ∀ q ∈ Wr Q u, q ≠ w := by
    intro w hw q hq he
    obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u q).mp hq
    have := (hB w hw).1; omega
  have hWR : ∀ w ∈ recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1), ∀ q ∈ Wr Q u, q ≠ w := by
    intro w hw q hq he
    obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u q).mp hq
    have := (mem_recsD _ _ _).mp hw; omega
  have hA : FramesIn (OffGrad Q) (addAct Q.gradBase (Q.g - 2)) := framesIn_addAct Q G
  have hBP : ∀ w ∈ B, OffGrad Q w := fun w hw ↦ by
    have := (hB w hw).1; unfold OffGrad; omega
  have hWP : ∀ w ∈ Wr Q u, OffGrad Q w := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := (mem_Wr Q u w).mp hw; unfold OffGrad; omega
  have h := stage_plain (Wr Q u) B (recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1)) hW hB' hR
    hWB hWR S a L rho I (AdderAdm (Q.g - 2) (adderRec Q.w Q.g Q.cb u) Q.gradBase)
    (fun f f2 hag hf ↦ ⟨fun j hj ↦ by
        rw [← hag _ (by omega) (fun hm ↦ by have := (hB _ hm).1; omega)]; exact hf.1 j hj,
      fun k hk ↦ by
        rw [← hag _ (by omega) (fun hm ↦ by have := (hB _ hm).2; omega)]; exact hf.2 k hk⟩)
    hL C (fun _ ↦ 1) (fun f ↦ addAct Q.gradBase (Q.g - 2) (trunc Q.dim f))
    (fun f _ w hw ↦ keep_of_framesIn B hB' (OffGrad Q) hBP _ hA f w hw)
    (fun f _ w hw ↦ keep_of_framesIn (Wr Q u) hW (OffGrad Q) hWP _ hA f w hw)
    (fun f f2 _ _ hag w _ hw ↦ pi_of_framesIn B hB' (OffGrad Q) hBP _ hA f f2 hag w hw)
    (fun _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [forgetRest_append, forgetRest_append, R.rows f g hf hg]
      simp only [mul_one, star_one, one_smul])
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr h hW (fun m _ x _ ↦ mul_one _) (fun m _ x _ q _ ↦ rfl)

/-! ### The trip -/

theorem clab_high (u M : Nat) (hu : u ≤ Q.w) (hM : M < 2 ^ Q.w) (i : Idx) :
    ∀ q, Q.dim ≤ q → clab Q u M i q = false := by
  intro q hq
  unfold clab labZ
  exact writeAll_high (Qr Q M) i.1 _
    (fun q' hq' ↦ lab_high (Qr Q M) (geo_r Q G M hM) _ _ _ _ q' hu hq') q hq

theorem trip_labels_clab (u M : Nat) (huw : u < Q.w)
    (hM : M < 2 ^ Q.w) (i : Idx) :
    kickAct Q u (trunc Q.dim (addAct Q.gradBase (Q.g - 2) (trunc Q.dim
        (kickAct Q u (trunc Q.dim (clab Q u M i)))))) =
      labZ (Qr Q M) i.1 u u i.2.2.1 ((kickWord (Qr Q M) u i.2.2.1 + i.2.2.2) % 2 ^ Q.g) := by
  have hA : FramesIn (OffGrad Q) (addAct Q.gradBase (Q.g - 2)) := framesIn_addAct Q G
  have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim
  rw [trunc_of_high _ (clab_high Q G u M huw.le hM i)]
  have hhigh : ∀ q, Q.dim ≤ q →
      addAct Q.gradBase (Q.g - 2) (trunc Q.dim (kickAct Q u (clab Q u M i))) q = false := by
    intro q hq
    rw [hA.fixes _ q (by unfold OffGrad; omega)]
    unfold trunc; rw [ite_eq_right (by omega)]
  rw [trunc_of_high _ hhigh]
  exact trip_labZ (Qr Q M) (geo_r Q G M hM) u huw i.1 i.2.2.1 i.2.2.2

end steps

#verify_clean stage_step
#verify_clean kick_step
#verify_clean adder_step
#verify_clean trip_labels_clab

end FormalRV.Audit.Gidney2025.QftMeasureFramed
