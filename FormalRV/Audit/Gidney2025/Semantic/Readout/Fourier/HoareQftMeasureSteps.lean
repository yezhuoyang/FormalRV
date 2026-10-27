import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureState

/-!
# State families and channels of the `gQftMeasure` readout

This module keeps the label algebra of the `gQftMeasure` readout: the state family (`S`, `amp`, `state`,
`preState`, `midState`), channels on a label family (`superOf_map`, `kick_superOf`), the kickback cells and
the label reads the trip needs (`kickAct_kickR`, `kick_avoids_rec`), the gradient reindexing (`reindex`),
the stage's Hadamard combination (`H_pair`, `H_vec`), and the record lists (`partialRecs`, `allRecs`). It
does not prove the caller composition through callee bodies or callee-body locality; that composition is to
be rebuilt through the parsed pre/postconditions.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareQftMeasureSteps

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cif_pair_channel cifKappa cifSem)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket conj_outer)
open FormalRV.QParamSpec.Hoare (writeCell_pair_clean ComAvoids)
open FormalRV.QParamSpec.Basis (mix mix_smul mix_append mix_nil cEval_mix XCov)
open FormalRV.Examples.MeasAdder.Spec (cxA)
open HoareAddNoCarryCoherent (cnot_pair XCov_of_avoids recs mem_recs addNoCarry_superposition)
open HoareAddNoCarryLabels (addAct final_rest)
open HoareQftMeasureLowering (kickTrips adderRec kickCell kick trip trips command OutsideTrip)
open HoareQftStageContract (stageCom stage_avoids sqrt_two_ne_zero)
open HoareQftMeasureState

/-! ## §1 THE STATE FAMILY -/

/-- the index set after `s` stages: the unmeasured data word and the gradient value -/
def S (Q : Inst) (s : Nat) : Finset (Nat × Nat) :=
  Finset.range (2 ^ (Q.w - s)) ×ˢ Finset.range (2 ^ Q.g)

/-- the normalisation `1/(√2^(w-s) √2^g)` -/
noncomputable def nrm (Q : Inst) (s : Nat) : ℂ :=
  1 / ((Real.sqrt (2 ^ (Q.w - s)) : ℂ) * (Real.sqrt (2 ^ Q.g) : ℂ))

noncomputable def amp (Q : Inst) (s x k : Nat) : ℂ := ω Q (-(P Q s x : ℤ) - k) * nrm Q s

/-- the amplitude after trip `u`'s phase kick, before its stage -/
noncomputable def preAmp (Q : Inst) (u x k : Nat) : ℂ := ω Q (kickWord Q u x) * amp Q u x k

noncomputable def state (Q : Inst) (s : Nat) : DensityMat Q.dim :=
  superOf Q.dim (S Q s) (fun p ↦ amp Q s p.1 p.2) (fun p ↦ lab Q s s p.1 p.2)

noncomputable def preState (Q : Inst) (u : Nat) : DensityMat Q.dim :=
  superOf Q.dim (S Q u) (fun p ↦ preAmp Q u p.1 p.2) (fun p ↦ lab Q u u p.1 p.2)

/-- after the stage's `H`, before its record write -/
noncomputable def midState (Q : Inst) (u : Nat) : DensityMat Q.dim :=
  superOf Q.dim (S Q (u + 1)) (fun p ↦ amp Q (u + 1) p.1 p.2)
    (fun p ↦ lab Q (u + 1) u p.1 p.2)

theorem mem_S (Q : Inst) (s : Nat) (p : Nat × Nat) :
    p ∈ S Q s ↔ p.1 < 2 ^ (Q.w - s) ∧ p.2 < 2 ^ Q.g := by
  simp [S, Finset.mem_product]

/-! ## §2 CHANNELS ON A LABEL FAMILY -/

theorem superOf_map {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (C : BaseCom dim) (π : (Nat → Bool) → Nat → Bool)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      c_eval C (outerOf dim (F x) (F y)) = outerOf dim (π (F x)) (π (F y))) :
    c_eval C (superOf dim S α F) = superOf dim S α (fun x ↦ π (F x)) := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, h x hx y hy]

theorem superOf_congr_amp {ι : Type} (dim : Nat) (S : Finset ι) (α β : ι → ℂ)
    (F : ι → Nat → Bool) (h : ∀ x ∈ S, α x = β x) : superOf dim S α F = superOf dim S β F := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

theorem superOf_congr_lab {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F G : ι → Nat → Bool) (h : ∀ x ∈ S, F x = G x) : superOf dim S α F = superOf dim S α G := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

/-- a record-controlled unitary on a family whose record is deterministic -/
theorem cif_superOf {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (n : Nat) (hn : n < dim) (T : BaseCom dim) (π : (Nat → Bool) → Nat → Bool)
    (hT : ∀ f g, c_eval T (outerOf dim f g) = outerOf dim (π f) (π g)) (b : Bool)
    (hF : ∀ x ∈ S, F x n = b) :
    c_eval (Com.meas n T Com.cskip) (superOf dim S α F) =
      superOf dim S α (fun x ↦ if b then π (F x) else F x) := by
  refine superOf_map dim S α F _ (fun f ↦ if b then π f else f) (fun x hx y hy ↦ ?_)
  rw [cif_pair_channel dim n hn T π (fun _ _ ↦ 1) (fun f g ↦ by rw [hT, one_smul])]
  cases b <;> simp [cifKappa, cifSem, hF x hx, hF y hy]

/-- the record write on a family whose stage wire is deterministic and whose record is fresh -/
theorem writeCell_superOf {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F : ι → Nat → Bool) (q r : Nat) (hq : q < dim) (hr : r < dim) (b : Bool)
    (hFq : ∀ x ∈ S, F x q = b) (hFr : ∀ x ∈ S, F x r = false) :
    c_eval (writeCell dim q r) (superOf dim S α F) =
      superOf dim S α (fun x ↦ update (F x) r b) := by
  refine superOf_map dim S α F _ (fun f ↦ update f r b) (fun x hx y hy ↦ ?_)
  rw [writeCell_pair_clean dim q r hq hr _ _ (hFr x hx) (hFr y hy), hFq x hx, hFq y hy,
    if_pos rfl, one_smul]

/-! ### the kickback cells -/

theorem kickCell_superOf (Q : Inst) (G : Geo Q) (u m : Nat) (hu : u < Q.w)
    (hm : m < kickTrips Q.g u) (S : Finset (Nat × Nat)) (α : Nat × Nat → ℂ)
    (F : Nat × Nat → Nat → Bool) (b : Bool) (hF : ∀ x ∈ S, F x (kickR Q u m) = b) :
    c_eval (kickCell Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u (1 + m)) (superOf Q.dim S α F) =
      superOf Q.dim S α (fun x ↦ cellAct Q u m (F x)) := by
  have hkt := kickTrips_le Q u
  have hg := G.g2; have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim
  show c_eval (Com.meas (kickR Q u m)
    (Com.embedU (BaseUCom.CNOT (ctrlW Q u) (kickT Q m))) Com.cskip) _ = _
  rw [cif_superOf Q.dim S α F (kickR Q u m) (by unfold kickR; omega) _
    (cxA (ctrlW Q u) (kickT Q m))
    (fun f g ↦ cnot_pair Q.dim _ _ (by unfold ctrlW; omega) (by unfold kickT; omega)
      (by unfold ctrlW kickT; omega) f g) b hF]
  refine superOf_congr_lab _ _ _ _ _ (fun x hx ↦ ?_)
  unfold cellAct
  rw [hF x hx]

theorem kickFold_rest (Q : Inst) (u : Nat) (f : Nat → Bool) :
    ∀ n i, (∀ m, m < n → i ≠ kickT Q m) →
      (List.range n).foldl (fun f m ↦ cellAct Q u m f) f i = f i
  | 0, i, _ => rfl
  | n + 1, i, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := kickFold_rest Q u f n i (fun m hm ↦ hi m (by omega))
    rw [cellAct]
    split
    · rw [cxA, update_neq _ _ _ _ (hi n (by omega)), ih]
    · exact ih

theorem kickFold_superOf (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w)
    (S : Finset (Nat × Nat)) (α : Nat × Nat → ℂ) (F : Nat × Nat → Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ m, m < kickTrips Q.g u → F x (kickR Q u m) = Q.r.testBit (u - 1 - m)) :
    ∀ n, n ≤ kickTrips Q.g u →
      c_eval ((List.range n).foldl (fun acc k ↦ Com.useq acc
          (kickCell Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u (1 + k))) Com.cskip)
        (superOf Q.dim S α F) =
      superOf Q.dim S α (fun x ↦ (List.range n).foldl (fun f m ↦ cellAct Q u m f) (F x)) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      ih (by omega)]
    rw [kickCell_superOf Q G u n hu (by omega) S α _ (Q.r.testBit (u - 1 - n)) (fun x hx ↦ ?_)]
    · refine superOf_congr_lab _ _ _ _ _ (fun x hx ↦ ?_)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · have := kickTrips_le Q u
      have := G.grad_sep; have := G.base_cb
      rw [kickFold_rest Q u (F x) n (kickR Q u n) (fun m hm ↦ by unfold kickR kickT; omega)]
      exact hrec x hx n (by omega)

theorem kick_superOf (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w)
    (S : Finset (Nat × Nat)) (α : Nat × Nat → ℂ) (F : Nat × Nat → Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ m, m < kickTrips Q.g u → F x (kickR Q u m) = Q.r.testBit (u - 1 - m)) :
    c_eval (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u) (superOf Q.dim S α F) =
      superOf Q.dim S α (fun x ↦ kickAct Q u (F x)) :=
  kickFold_superOf Q G u hu S α F hrec _ le_rfl

/-! ### the label reads the trip needs -/

theorem lab_kickR (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k m : Nat)
    (hm : m < kickTrips Q.g u) : lab Q u u x k (kickR Q u m) = Q.r.testBit (u - 1 - m) := by
  have := kickTrips_le Q u
  have : kickR Q u m = Q.cb + (u - 1 - m) := by unfold kickR; omega
  rw [this, lab_rec Q G _ _ _ _ _ (by omega)]

theorem kickAct_kickR (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k m : Nat)
    (hm : m < kickTrips Q.g u) :
    kickAct Q u (lab Q u u x k) (kickR Q u m) = Q.r.testBit (u - 1 - m) := by
  have := kickTrips_le Q u
  have := G.grad_sep; have := G.base_cb
  rw [(kickAct_spec Q G u hu _ (fun m' hm' ↦ lab_kickR Q G u hu x k m' hm')).1 _
    (fun m' hm' ↦ by unfold kickR kickT; omega), lab_kickR Q G u hu x k m hm]

theorem kickAct_carry (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k j : Nat)
    (hj : j < Q.g) : kickAct Q u (lab Q u u x k) (Q.gradBase + 3 * j + 2) = false := by
  rw [(kickAct_spec Q G u hu _ (fun m' hm' ↦ lab_kickR Q G u hu x k m' hm')).1 _
    (fun m hm ↦ by unfold kickT; omega)]
  exact lab_rail2 Q G _ _ _ _ _ hj

theorem kickAct_adderRec (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k i : Nat)
    (hi : i < Q.g - 1) :
    kickAct Q u (lab Q u u x k) (adderRec Q.w Q.g Q.cb u + i) = false := by
  have := G.grad_sep; have := G.base_cb
  rw [(kickAct_spec Q G u hu _ (fun m' hm' ↦ lab_kickR Q G u hu x k m' hm')).1 _
    (fun m hm ↦ by unfold kickT adderRec; omega)]
  exact lab_zero Q _ _ _ _ _ (fun j hj ↦ by unfold adderRec; omega)
    (fun j hj ↦ by unfold adderRec; omega) (fun j hj ↦ by unfold adderRec; omega)

theorem addAct_kickR (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k m : Nat)
    (hm : m < kickTrips Q.g u) :
    addAct Q.gradBase (Q.g - 2) (kickAct Q u (lab Q u u x k)) (kickR Q u m) =
      Q.r.testBit (u - 1 - m) := by
  have hg := G.g2; have := G.grad_sep; have := G.base_cb
  have := kickTrips_le Q u
  obtain ⟨J, hJ⟩ : ∃ J, Q.g = J + 2 := ⟨Q.g - 2, by omega⟩
  rw [show Q.g - 2 = J by omega]
  rw [final_rest Q.gradBase J _ (fun j hj ↦ kickAct_carry Q G u hu x k j (by omega)) _
    (fun j hj ↦ ⟨by unfold kickR; omega, by unfold kickR; omega, by unfold kickR; omega⟩)]
  exact kickAct_kickR Q G u hu x k m hm

/-! ### the kickback avoids the adder's records -/

theorem kick_avoids_rec (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (i : Nat)
    (hi : i < Q.g - 1) :
    ComAvoids (adderRec Q.w Q.g Q.cb u + i) (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u) := by
  have := kickTrips_le Q u; have := G.grad_sep; have := G.base_cb
  refine ComAvoids.foldl_range _ _ _ (fun k hk ↦ ?_)
  refine .meas _ (by unfold adderRec; omega)
    (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨by unfold adderRec; omega,
      by unfold adderRec; omega⟩)) .cskip

/-! ## §3 THE GRADIENT REINDEXING -/

/-- a cyclic shift of the gradient index is the phase `ω(c)` -/
theorem shift_sum {M : Type} [AddCommGroup M] [Module ℂ M] (Q : Inst) (PP : ℤ) (c : Nat)
    (z : ℂ) (V : Nat → M) :
    ∑ k ∈ Finset.range (2 ^ Q.g), (ω Q (PP - k) * z) • V ((c + k) % 2 ^ Q.g) =
      ∑ k ∈ Finset.range (2 ^ Q.g), (ω Q c * ω Q (PP - k) * z) • V k := by
  have hN : 0 < 2 ^ Q.g := Nat.two_pow_pos Q.g
  refine Finset.sum_bij' (fun k _ ↦ (c + k) % 2 ^ Q.g)
    (fun k' _ ↦ (k' + (2 ^ Q.g - c % 2 ^ Q.g)) % 2 ^ Q.g) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro k hk
    rw [Finset.mem_range] at hk
    show ((c + k) % 2 ^ Q.g + (2 ^ Q.g - c % 2 ^ Q.g)) % 2 ^ Q.g = k
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 := Nat.mod_add_div c (2 ^ Q.g)
    have h2 := Nat.mod_lt c hN
    rw [show c + k + (2 ^ Q.g - c % 2 ^ Q.g) = k + 2 ^ Q.g * (c / 2 ^ Q.g + 1) by
      rw [Nat.mul_add, mul_one]; omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  · intro k hk
    rw [Finset.mem_range] at hk
    show (c + (k + (2 ^ Q.g - c % 2 ^ Q.g)) % 2 ^ Q.g) % 2 ^ Q.g = k
    rw [Nat.add_mod_mod]
    have h1 := Nat.mod_add_div c (2 ^ Q.g)
    have h2 := Nat.mod_lt c hN
    rw [show c + (k + (2 ^ Q.g - c % 2 ^ Q.g)) = k + 2 ^ Q.g * (c / 2 ^ Q.g + 1) by
      rw [Nat.mul_add, mul_one]; omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  · intro k _
    have hle : 2 ^ Q.g * ((c + k) / 2 ^ Q.g) ≤ c + k := Nat.mul_div_le _ _
    have hm : (((c + k) % 2 ^ Q.g : ℕ) : ℤ) =
        ((c + k : ℕ) : ℤ) - ((2 ^ Q.g : ℕ) : ℤ) * (((c + k) / 2 ^ Q.g : ℕ) : ℤ) := by
      rw [Nat.mod_def, Nat.cast_sub hle, Nat.cast_mul]
    have hph : ω Q c * ω Q (PP - ((c + k) % 2 ^ Q.g : ℕ)) = ω Q (PP - k) := by
      rw [← ω_add]
      have : (c : ℤ) + (PP - (((c + k) % 2 ^ Q.g : ℕ) : ℤ)) =
          (PP - k) + 2 ^ Q.g * (((c + k) / 2 ^ Q.g : ℕ) : ℤ) := by
        rw [hm]; push_cast; ring
      rw [this, ω_period]
    show (ω Q (PP - k) * z) • V ((c + k) % 2 ^ Q.g) =
      (ω Q c * ω Q (PP - ((c + k) % 2 ^ Q.g : ℕ)) * z) • V ((c + k) % 2 ^ Q.g)
    rw [hph]

/-- the trip's output family is the pre-stage family: the kicked word becomes a phase -/
theorem reindex (Q : Inst) (u : Nat) :
    superOf Q.dim (S Q u) (fun p ↦ amp Q u p.1 p.2)
        (fun p ↦ lab Q u u p.1 ((kickWord Q u p.1 + p.2) % 2 ^ Q.g)) =
      preState Q u := by
  unfold preState
  rw [superOf_eq_ket, superOf_eq_ket]
  have hV : (∑ p ∈ S Q u, amp Q u p.1 p.2 •
        f_to_vec Q.dim (lab Q u u p.1 ((kickWord Q u p.1 + p.2) % 2 ^ Q.g))) =
      ∑ p ∈ S Q u, preAmp Q u p.1 p.2 • f_to_vec Q.dim (lab Q u u p.1 p.2) := by
    unfold S
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    simp only [amp, preAmp]
    have := shift_sum Q (-(P Q u x : ℤ)) (kickWord Q u x) (nrm Q u)
      (fun k ↦ f_to_vec Q.dim (lab Q u u x k))
    simp only at this
    rw [this]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [mul_assoc]
  rw [hV]

/-! ## §4 THE STAGE -/

theorem amp_split (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x : Nat)
    (hx : x < 2 ^ (Q.w - 1 - u)) (k : Nat) :
    preAmp Q u x k = amp Q u x k ∧
    preAmp Q u (2 ^ (Q.w - 1 - u) + x) k =
      (if Q.r.testBit u then (-1 : ℂ) else 1) * amp Q u x k := by
  have hg := G.g2
  obtain ⟨hP1, hP2⟩ := P_split Q u hu x hx
  constructor
  · unfold preAmp kickWord
    rw [testBit_low_top _ _ hx, if_neg Bool.false_ne_true, Nat.cast_zero, ω_zero, one_mul]
  · unfold preAmp kickWord amp
    rw [testBit_top _ _ hx, if_pos rfl, hP2, hP1]
    have : ω Q (a Q u) * ω Q (-((term Q u + P Q (u + 1) x : ℕ) : ℤ) - k) =
        (if Q.r.testBit u then (-1 : ℂ) else 1) * ω Q (-(P Q (u + 1) x : ℤ) - k) := by
      rw [← ω_sign Q (by omega) (Q.r.testBit u), ← ω_add, ← ω_add]
      congr 1
      unfold term bitN
      push_cast
      ring
    rw [← mul_assoc, this, mul_assoc]

theorem amp_succ (Q : Inst) (u : Nat) (hu : u < Q.w) (x k : Nat)
    (hP : P Q u x = P Q (u + 1) x) :
    amp Q (u + 1) x k = (Real.sqrt 2 : ℂ) * amp Q u x k := by
  unfold amp nrm
  rw [hP]
  have h2 : Real.sqrt (2 ^ (Q.w - u)) = Real.sqrt 2 * Real.sqrt (2 ^ (Q.w - (u + 1))) := by
    rw [show Q.w - u = (Q.w - (u + 1)) + 1 by omega, pow_succ', Real.sqrt_mul (by norm_num)]
  rw [h2]
  push_cast
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := sqrt_two_ne_zero
  have h1 : ((Real.sqrt (2 ^ (Q.w - (u + 1))) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have h3 : ((Real.sqrt (2 ^ Q.g) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  field_simp

theorem H_combine {M : Type} [AddCommGroup M] [Module ℂ M] (c s t0 t1 : ℂ) (v0 v1 : M) :
    c • ((Real.sqrt 2 / 2 : ℂ) • v0 + (t0 * (Real.sqrt 2 / 2 : ℂ)) • v1) +
      (s * c) • ((Real.sqrt 2 / 2 : ℂ) • v0 + (t1 * (Real.sqrt 2 / 2 : ℂ)) • v1) =
    ((1 + s) * c * (Real.sqrt 2 / 2 : ℂ)) • v0 +
      ((t0 + s * t1) * c * (Real.sqrt 2 / 2 : ℂ)) • v1 := by
  module

/-- one stage wire's pair of branches collapses to the outcome `r_u` -/
theorem H_pair (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x : Nat)
    (hx : x < 2 ^ (Q.w - 1 - u)) (k : Nat) :
    preAmp Q u x k • (uc_eval (BaseUCom.H (dataW Q u) : BaseUCom Q.dim) *
        f_to_vec Q.dim (lab Q u u x k)) +
      preAmp Q u (2 ^ (Q.w - 1 - u) + x) k • (uc_eval (BaseUCom.H (dataW Q u) : BaseUCom Q.dim) *
        f_to_vec Q.dim (lab Q u u (2 ^ (Q.w - 1 - u) + x) k)) =
      amp Q (u + 1) x k • f_to_vec Q.dim (lab Q (u + 1) u x k) := by
  have hq : dataW Q u < Q.dim := by
    unfold dataW; have := G.base_cb; have := G.cb_dim; omega
  obtain ⟨h1, h2⟩ := amp_split Q G u hu x hx k
  rw [h1, h2, f_to_vec_H_uc_eval Q.dim _ hq, f_to_vec_H_uc_eval Q.dim _ hq,
    lab_stage_lo Q G u hu x k hx, lab_stage_hi Q G u hu x k hx,
    update_stage_lo Q G u hu x k hx, update_stage_lo Q G u hu x k hx,
    update_stage_hi Q G u hu x k hx, update_stage_hi Q G u hu x k hx,
    amp_succ Q u hu x k (P_split Q u hu x hx).1, H_combine]
  rw [if_neg Bool.false_ne_true, if_pos rfl]
  cases hb : Q.r.testBit u
  · have hv := update_stage_self Q G u hu x k hx
    rw [hb] at hv
    rw [if_neg Bool.false_ne_true, hv]
    module
  · have hv := update_stage_self Q G u hu x k hx
    rw [hb] at hv
    rw [if_pos rfl, hv]
    module

theorem H_vec (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) :
    uc_eval (BaseUCom.H (dataW Q u) : BaseUCom Q.dim) *
        (∑ p ∈ S Q u, preAmp Q u p.1 p.2 • f_to_vec Q.dim (lab Q u u p.1 p.2)) =
      ∑ p ∈ S Q (u + 1), amp Q (u + 1) p.1 p.2 • f_to_vec Q.dim (lab Q (u + 1) u p.1 p.2) := by
  unfold S
  rw [Finset.sum_product, Finset.sum_product, Matrix.mul_sum]
  have hsplit : 2 ^ (Q.w - u) = 2 ^ (Q.w - 1 - u) + 2 ^ (Q.w - 1 - u) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [hsplit, Finset.sum_range_add, ← Finset.sum_add_distrib,
    show Q.w - (u + 1) = Q.w - 1 - u by omega]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [Finset.mem_range] at hx
  rw [Matrix.mul_sum, Matrix.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Matrix.mul_smul, Matrix.mul_smul]
  exact H_pair Q G u hu x hx k


/-! ## §5 THE TRIP -/


/-! ## §6 THE WHOLE UNIT -/

/-- the adder records of trips `1 … n` -/
def partialRecs (Q : Inst) (n : Nat) : List Nat :=
  (List.range n).flatMap (fun t ↦ recs (adderRec Q.w Q.g Q.cb (1 + t)) (Q.g - 1))

def allRecs (Q : Inst) : List Nat := partialRecs Q (Q.w - 1)

theorem partialRecs_succ (Q : Inst) (n : Nat) :
    partialRecs Q (n + 1) = partialRecs Q n ++ recs (adderRec Q.w Q.g Q.cb (1 + n)) (Q.g - 1) := by
  unfold partialRecs
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem mem_partialRecs (Q : Inst) (n q : Nat) :
    q ∈ partialRecs Q n ↔
      ∃ t i, t < n ∧ i < Q.g - 1 ∧ q = adderRec Q.w Q.g Q.cb (1 + t) + i := by
  unfold partialRecs
  simp only [List.mem_flatMap, List.mem_range, mem_recs]
  constructor
  · rintro ⟨t, ht, i, hi, rfl⟩; exact ⟨t, i, ht, hi, rfl⟩
  · rintro ⟨t, i, ht, hi, rfl⟩; exact ⟨t, ht, i, hi, rfl⟩

theorem recs_length (CB n : Nat) : (recs CB n).length = n := by simp [recs]

theorem partialRecs_length (Q : Inst) (n : Nat) : (partialRecs Q n).length = n * (Q.g - 1) := by
  induction n with
  | zero => simp [partialRecs]
  | succ n ih => rw [partialRecs_succ, List.length_append, ih, recs_length]; ring

theorem allRecs_length (Q : Inst) : (allRecs Q).length = (Q.w - 1) * (Q.g - 1) :=
  partialRecs_length Q _

theorem mem_allRecs (Q : Inst) (q : Nat) :
    q ∈ allRecs Q ↔ ∃ t i, t < Q.w - 1 ∧ i < Q.g - 1 ∧ q = adderRec Q.w Q.g Q.cb (1 + t) + i :=
  mem_partialRecs Q _ q


#verify_clean kick_superOf
#verify_clean shift_sum
#verify_clean reindex
#verify_clean H_pair

end FormalRV.Audit.Gidney2025.HoareQftMeasureSteps
