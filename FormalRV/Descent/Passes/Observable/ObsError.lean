import FormalRV.Shor.ProgramAdapters.BaseComCPTP
import FormalRV.QParamSpecPPM.Capsules.ConditionalCapsule
import FormalRV.QParamSpecPPM.Semantics.ResourceLocal
import FormalRV.QParamSpecPPM.Semantics.LoweringComposition
import FormalRV.QParamPPM.Quarter.GenericQuarterChannel

/-!
# Observable error

The operator-norm capsules (`ApproximateRegionComposition.Capsule`) compose an error through two
amplification factors, and a measurement or a reset can double each factor.  So a program's
error there is not the sum of its approximations' errors.

Here an error is what an observable of norm at most one can see, `‖tr (M Δ)‖`, on a positive
input, relative to the input's trace.  This is the trace distance.  Every channel contracts it:
the dual of a channel maps observables to observables.  So the errors of a sequence ADD.

`Chan I` is what a map needs for this: it preserves positivity, does not increase trace, and has
a dual on observables.  Every well-formed `BaseCom` is a `Chan` (`chan_c_eval`), and so are the
resource junk maps of the PPM gadgets: `mixOn` and a conditional junk.  The Loewner order does
all the work; no norm of a matrix is ever computed.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving c_eval_psd_preserving)
open FormalRV.QParamSpecPPM.Junk (mixOn)
open FormalRV.QParamSpecPPM.ConditionalCapsule (conditionalJ)
open FormalRV.QParamPPM.MeasureResetCore (σx_conjTranspose)
open Matrix
open scoped ComplexOrder

variable {dim : Nat}

/-! ## Observables -/

/-- An observable of norm at most one: `-1 ≤ M ≤ 1` in the Loewner order. -/
def Obs (M : Square dim) : Prop := (1 - M).PosSemidef ∧ (1 + M).PosSemidef

theorem obs_zero : Obs (0 : Square dim) := by
  simp only [Obs, sub_zero, add_zero]
  exact ⟨PosSemidef.one, PosSemidef.one⟩

theorem half_psd {A : Square dim} (h : A.PosSemidef) : ((1 / 2 : ℂ) • A).PosSemidef :=
  h.smul (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- Congruence by a two-sided decomposition of the identity preserves observables. -/
theorem obs_pinch {A B : Square dim} (hA : Obs A) (hB : Obs B) (P Q : Square dim)
    (hPQ : Pᴴ * P + Qᴴ * Q = 1) : Obs (Pᴴ * A * P + Qᴴ * B * Q) := by
  have e1 : 1 - (Pᴴ * A * P + Qᴴ * B * Q) = Pᴴ * (1 - A) * P + Qᴴ * (1 - B) * Q := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; rw [← hPQ]; abel
  have e2 : 1 + (Pᴴ * A * P + Qᴴ * B * Q) = Pᴴ * (1 + A) * P + Qᴴ * (1 + B) * Q := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; rw [← hPQ]; abel
  exact ⟨e1 ▸ (hA.1.conjTranspose_mul_mul_same P).add (hB.1.conjTranspose_mul_mul_same Q),
    e2 ▸ (hA.2.conjTranspose_mul_mul_same P).add (hB.2.conjTranspose_mul_mul_same Q)⟩

theorem obs_conj {M : Square dim} (h : Obs M) (U : Square dim) (hU : Uᴴ * U = 1) :
    Obs (Uᴴ * M * U) := by
  have := obs_pinch h obs_zero U 0 (by simpa using hU)
  simpa using this

theorem obs_half {A B : Square dim} (hA : Obs A) (hB : Obs B) :
    Obs ((1 / 2 : ℂ) • (A + B)) := by
  have e1 : 1 - (1 / 2 : ℂ) • (A + B) = (1 / 2 : ℂ) • ((1 - A) + (1 - B)) := by module
  have e2 : 1 + (1 / 2 : ℂ) • (A + B) = (1 / 2 : ℂ) • ((1 + A) + (1 + B)) := by module
  exact ⟨e1 ▸ half_psd (hA.1.add hB.1), e2 ▸ half_psd (hA.2.add hB.2)⟩

theorem re_trace_nonneg {ρ : Square dim} (h : ρ.PosSemidef) : 0 ≤ ρ.trace.re :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

/-! ## Channels in the observable sense -/

/-- ★ **A channel for the observable error**: positive, trace non-increasing, with a dual that
maps observables to observables. -/
structure Chan (I : Square dim → Square dim) : Prop where
  psd : ∀ ρ, ρ.PosSemidef → (I ρ).PosSemidef
  trace_le : ∀ ρ, ρ.PosSemidef → (I ρ).trace.re ≤ ρ.trace.re
  dual : ∀ M, Obs M → ∃ M', Obs M' ∧ ∀ X, (M * I X).trace = (M' * X).trace

theorem chan_id : Chan (id : Square dim → Square dim) :=
  ⟨fun _ h ↦ h, fun _ _ ↦ le_rfl, fun M h ↦ ⟨M, h, fun _ ↦ rfl⟩⟩

theorem Chan.comp {I₂ I₁ : Square dim → Square dim} (h₂ : Chan I₂) (h₁ : Chan I₁) :
    Chan (I₂ ∘ I₁) := by
  refine ⟨fun ρ h ↦ h₂.psd _ (h₁.psd ρ h), fun ρ h ↦ (h₂.trace_le _ (h₁.psd ρ h)).trans
    (h₁.trace_le ρ h), fun M hM ↦ ?_⟩
  obtain ⟨M₂, h2, e2⟩ := h₂.dual M hM
  obtain ⟨M₁, h1, e1⟩ := h₁.dual M₂ h2
  exact ⟨M₁, h1, fun X ↦ (e2 _).trans (e1 X)⟩

/-- A map pointwise equal to a channel is one. -/
theorem Chan.congr {I I' : Square dim → Square dim} (h : Chan I) (e : ∀ ρ, I' ρ = I ρ) :
    Chan I' := by
  have : I' = I := funext e
  exact this ▸ h

/-- Conjugation by a unitary. -/
theorem chan_conj (U : Square dim) (hU : Uᴴ * U = 1) : Chan (fun ρ ↦ U * ρ * Uᴴ) := by
  refine ⟨fun ρ h ↦ by simpa using h.conjTranspose_mul_mul_same Uᴴ, fun ρ _ ↦ ?_,
    fun M hM ↦ ⟨Uᴴ * M * U, obs_conj hM U hU, fun X ↦ ?_⟩⟩
  · rw [trace_mul_comm (U * ρ), ← Matrix.mul_assoc, hU, Matrix.one_mul]
  · rw [show M * (U * X * Uᴴ) = M * U * X * Uᴴ by simp only [Matrix.mul_assoc],
      trace_mul_comm (M * U * X), show Uᴴ * (M * U * X) = Uᴴ * M * U * X by
        simp only [Matrix.mul_assoc]]

/-- ★ **The measurement branch**: a projective split on wire `r`, each branch a channel.  On or
off the device (off it both projectors vanish). -/
theorem chan_branch (r : Nat) {I₁ I₀ : Square dim → Square dim} (h₁ : Chan I₁) (h₀ : Chan I₀) :
    Chan (fun ρ ↦ I₁ (BaseUCom.proj r dim true * ρ * (BaseUCom.proj r dim true)ᴴ) +
      I₀ (BaseUCom.proj r dim false * ρ * (BaseUCom.proj r dim false)ᴴ)) := by
  set P := BaseUCom.proj r dim true
  set Q := BaseUCom.proj r dim false
  have hPh : Pᴴ = P := BaseUCom.proj_conjTranspose r dim true
  have hQh : Qᴴ = Q := BaseUCom.proj_conjTranspose r dim false
  have hPP : P * P = P := BaseUCom.proj_mul_proj r dim true
  have hQQ : Q * Q = Q := BaseUCom.proj_mul_proj r dim false
  have psdP : ∀ ρ : Square dim, ρ.PosSemidef → (P * ρ * Pᴴ).PosSemidef := fun ρ h ↦ by
    simpa using h.conjTranspose_mul_mul_same Pᴴ
  have psdQ : ∀ ρ : Square dim, ρ.PosSemidef → (Q * ρ * Qᴴ).PosSemidef := fun ρ h ↦ by
    simpa using h.conjTranspose_mul_mul_same Qᴴ
  have trP : ∀ X : Square dim, (P * X * Pᴴ).trace = (P * X).trace := fun X ↦ by
    rw [trace_mul_comm (P * X), ← Matrix.mul_assoc, hPh, hPP]
  have trQ : ∀ X : Square dim, (Q * X * Qᴴ).trace = (Q * X).trace := fun X ↦ by
    rw [trace_mul_comm (Q * X), ← Matrix.mul_assoc, hQh, hQQ]
  refine ⟨fun ρ h ↦ (h₁.psd _ (psdP ρ h)).add (h₀.psd _ (psdQ ρ h)), fun ρ h ↦ ?_,
    fun M hM ↦ ?_⟩
  · rw [trace_add, Complex.add_re]
    have a := h₁.trace_le _ (psdP ρ h)
    have b := h₀.trace_le _ (psdQ ρ h)
    rw [trP] at a
    rw [trQ] at b
    by_cases hr : r < dim
    · have hsum : P + Q = 1 := BaseUCom.proj_true_add_proj_false r dim hr
      have : (P * ρ).trace.re + (Q * ρ).trace.re = ρ.trace.re := by
        rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, hsum, Matrix.one_mul]
      linarith
    · have hP0 : P = 0 := pad_u_ill_typed _ (Nat.le_of_not_lt hr)
      have hQ0 : Q = 0 := pad_u_ill_typed _ (Nat.le_of_not_lt hr)
      simp only [hP0, hQ0, Matrix.zero_mul, trace_zero, Complex.zero_re] at a b ⊢
      linarith [re_trace_nonneg h]
  · obtain ⟨A, hA, eA⟩ := h₁.dual M hM
    obtain ⟨B, hB, eB⟩ := h₀.dual M hM
    have hdual : ∀ X : Square dim, (M * (I₁ (P * X * Pᴴ) + I₀ (Q * X * Qᴴ))).trace =
        ((Pᴴ * A * P + Qᴴ * B * Q) * X).trace := fun X ↦ by
      rw [Matrix.mul_add, trace_add, eA, eB, Matrix.add_mul, trace_add]
      congr 1
      · rw [show A * (P * X * Pᴴ) = A * P * X * Pᴴ by simp only [Matrix.mul_assoc],
          trace_mul_comm (A * P * X), show Pᴴ * (A * P * X) = Pᴴ * A * P * X by
            simp only [Matrix.mul_assoc]]
      · rw [show B * (Q * X * Qᴴ) = B * Q * X * Qᴴ by simp only [Matrix.mul_assoc],
          trace_mul_comm (B * Q * X), show Qᴴ * (B * Q * X) = Qᴴ * B * Q * X by
            simp only [Matrix.mul_assoc]]
    by_cases hr : r < dim
    · have hsum : P + Q = 1 := BaseUCom.proj_true_add_proj_false r dim hr
      exact ⟨_, obs_pinch hA hB P Q (by rw [hPh, hQh, hPP, hQQ, hsum]), hdual⟩
    · have hP0 : P = 0 := pad_u_ill_typed _ (Nat.le_of_not_lt hr)
      have hQ0 : Q = 0 := pad_u_ill_typed _ (Nat.le_of_not_lt hr)
      refine ⟨0, obs_zero, fun X ↦ ?_⟩
      rw [hdual, hP0, hQ0]
      simp

/-- ★★ **Every well-formed command is a channel for the observable error.** -/
theorem chan_c_eval : ∀ {C : BaseCom dim}, ComOK C → Chan (c_eval C) := by
  intro C h
  induction h with
  | cskip => exact chan_id
  | @embedU u hu => exact chan_conj (uc_eval u) (uc_eval_unitary_of_wellTyped u hu)
  | useq _ _ ih₁ ih₂ => exact ih₂.comp ih₁
  | @meas n c₁ c₂ _ _ _ ih₁ ih₂ => exact chan_branch n ih₁ ih₂

/-- The twirl that forgets a wire. -/
theorem chan_mixOn (A : Nat) : Chan (mixOn dim A) := by
  set X := pad_u dim A σx
  have hXh : Xᴴ = X := by rw [pad_u_conjTranspose, σx_conjTranspose]
  have hmix : ∀ σ : Square dim, mixOn dim A σ = (1 / 2 : ℂ) • (σ + X * σ * Xᴴ) := fun σ ↦ by
    rw [hXh]; rfl
  refine Chan.congr ?_ hmix
  by_cases hA : A < dim
  · have hXX : Xᴴ * X = 1 := pad_u_unitary dim A σx hA (by
      rw [σx_conjTranspose, σx_mul_σx, σi_eq_one])
    have hc := chan_conj X hXX
    refine ⟨fun ρ h ↦ half_psd (h.add (hc.psd ρ h)), fun ρ h ↦ ?_, fun M hM ↦ ?_⟩
    · rw [trace_smul, trace_add, smul_eq_mul]
      have e : (X * ρ * Xᴴ).trace = ρ.trace := by
        rw [trace_mul_comm (X * ρ), ← Matrix.mul_assoc, hXX, Matrix.one_mul]
      rw [e, ← two_mul, ← mul_assoc]
      norm_num
    · refine ⟨(1 / 2 : ℂ) • (M + Xᴴ * M * X), obs_half hM (obs_conj hM X hXX), fun Y ↦ ?_⟩
      obtain ⟨M', _, e⟩ := hc.dual M hM
      rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, Matrix.smul_mul, trace_smul,
        Matrix.add_mul, trace_add]
      congr 2
      rw [show M * (X * Y * Xᴴ) = M * X * Y * Xᴴ by simp only [Matrix.mul_assoc],
        trace_mul_comm (M * X * Y), show Xᴴ * (M * X * Y) = Xᴴ * M * X * Y by
          simp only [Matrix.mul_assoc]]
  · have hX0 : X = 0 := pad_u_ill_typed _ (Nat.le_of_not_lt hA)
    have e : ∀ σ : Square dim, (1 / 2 : ℂ) • (σ + X * σ * Xᴴ) = (1 / 2 : ℂ) • σ := fun σ ↦ by
      rw [hX0]; simp
    refine Chan.congr ?_ e
    refine ⟨fun ρ h ↦ half_psd h, fun ρ h ↦ ?_, fun M hM ↦
      ⟨(1 / 2 : ℂ) • (M + 0), obs_half hM obs_zero, fun Y ↦ ?_⟩⟩
    · rw [trace_smul, smul_eq_mul, Complex.mul_re]
      have := re_trace_nonneg h
      norm_num
      linarith
    · simp [trace_smul]

/-- A junk applied only on the branch where a record reads one. -/
theorem chan_conditionalJ (r : Nat) {J : Square dim → Square dim} (hJ : Chan J) :
    Chan (conditionalJ r J) := by
  refine Chan.congr (chan_branch r hJ chan_id) (fun σ ↦ ?_)
  simp only [conditionalJ, BaseUCom.proj_conjTranspose, id]

/-! ## Observables on the data, and the dual of a command -/

open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamSpecPPM.Junk (ComFresh)

/-- ★ **An observable on the data**: norm at most one, and trivial on every wire from `D` on. -/
def DObs (D : Nat) (O : Square dim) : Prop := Obs O ∧ ∀ w, D ≤ w → CommutesAt O w

/-- The Heisenberg dual of a command. -/
noncomputable def dualC : BaseCom dim → Square dim → Square dim
  | .cskip, M => M
  | .embedU u, M => (uc_eval u)ᴴ * M * uc_eval u
  | .useq a b, M => dualC a (dualC b M)
  | .meas n a b, M =>
      (BaseUCom.proj n dim true)ᴴ * dualC a M * BaseUCom.proj n dim true +
        (BaseUCom.proj n dim false)ᴴ * dualC b M * BaseUCom.proj n dim false

theorem trace_mul_conj (M A X : Square dim) :
    (M * (A * X * Aᴴ)).trace = (Aᴴ * M * A * X).trace := by
  rw [show M * (A * X * Aᴴ) = M * A * X * Aᴴ by simp only [Matrix.mul_assoc],
    trace_mul_comm (M * A * X), show Aᴴ * (M * A * X) = Aᴴ * M * A * X by
      simp only [Matrix.mul_assoc]]

/-- ★ The dual is the dual: `tr (M · C(X)) = tr (dual C M · X)`. -/
theorem trace_dualC : ∀ (C : BaseCom dim) (M X : Square dim),
    (M * c_eval C X).trace = (dualC C M * X).trace
  | .cskip, M, X => rfl
  | .embedU u, M, X => trace_mul_conj M (uc_eval u) X
  | .useq a b, M, X => by
      show (M * c_eval b (c_eval a X)).trace = _
      rw [trace_dualC b, trace_dualC a]; rfl
  | .meas n a b, M, X => by
      show (M * (c_eval a (BaseUCom.proj n dim true * X * (BaseUCom.proj n dim true)ᴴ) +
        c_eval b (BaseUCom.proj n dim false * X * (BaseUCom.proj n dim false)ᴴ))).trace = _
      rw [Matrix.mul_add, trace_add, trace_dualC a, trace_dualC b, trace_mul_conj, trace_mul_conj,
        ← trace_add, ← Matrix.add_mul]
      rfl

/-- The dual of a well-formed command keeps observables observables. -/
theorem obs_dualC : ∀ {C : BaseCom dim}, ComOK C → ∀ {M : Square dim}, Obs M →
    Obs (dualC C M) := by
  intro C h
  induction h with
  | cskip => exact fun hM ↦ hM
  | @embedU u hu => exact fun hM ↦ obs_conj hM _ (uc_eval_unitary_of_wellTyped u hu)
  | useq _ _ ih₁ ih₂ => exact fun hM ↦ ih₁ (ih₂ hM)
  | @meas n c₁ c₂ hn _ _ ih₁ ih₂ =>
      intro M hM
      exact obs_pinch (ih₁ hM) (ih₂ hM) _ _ (by
        rw [BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose, BaseUCom.proj_mul_proj,
          BaseUCom.proj_mul_proj, BaseUCom.proj_true_add_proj_false n dim hn])

theorem conjTranspose_commutesAt {U : Square dim} {w : Nat}
    (h : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim w V * U = U * pad_u dim w V) :
    ∀ V : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim w V * Uᴴ = Uᴴ * pad_u dim w V := by
  intro V
  have := congrArg conjTranspose (h Vᴴ)
  simpa [conjTranspose_mul, pad_u_conjTranspose] using this.symm

/-- ★ **The dual of a command fresh on `w` keeps an operator trivial on `w`.** -/
theorem commutesAt_dualC {w : Nat} (hw : w < dim) :
    ∀ (C : BaseCom dim), ComFresh w C → ∀ {M : Square dim}, CommutesAt M w →
      CommutesAt (dualC C M) w
  | .cskip, _, M, hM => hM
  | .embedU u, h, M, hM => by
      intro V
      have hu := FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh w u h
      have hu' := conjTranspose_commutesAt hu
      show (uc_eval u)ᴴ * M * uc_eval u * pad_u dim w V =
        pad_u dim w V * ((uc_eval u)ᴴ * M * uc_eval u)
      rw [Matrix.mul_assoc, ← hu V, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, hM V,
        ← Matrix.mul_assoc, ← hu' V]
      simp only [Matrix.mul_assoc]
  | .useq a b, h, M, hM => commutesAt_dualC hw a h.1 (commutesAt_dualC hw b h.2 hM)
  | .meas n a b, h, M, hM => by
      intro V
      have ha := commutesAt_dualC hw a h.2.1 hM V
      have hb := commutesAt_dualC hw b h.2.2 hM V
      have p1 := FormalRV.QParamSpecPPM.Junk.proj_comm_pad dim w n true V hw h.1
      have p0 := FormalRV.QParamSpecPPM.Junk.proj_comm_pad dim w n false V hw h.1
      show ((BaseUCom.proj n dim true)ᴴ * dualC a M * BaseUCom.proj n dim true +
        (BaseUCom.proj n dim false)ᴴ * dualC b M * BaseUCom.proj n dim false) * pad_u dim w V =
        pad_u dim w V * ((BaseUCom.proj n dim true)ᴴ * dualC a M * BaseUCom.proj n dim true +
        (BaseUCom.proj n dim false)ᴴ * dualC b M * BaseUCom.proj n dim false)
      rw [BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose, Matrix.add_mul, Matrix.mul_add]
      congr 1
      · set P := BaseUCom.proj n dim true
        rw [Matrix.mul_assoc (P * dualC a M) P, p1, ← Matrix.mul_assoc (P * dualC a M),
          Matrix.mul_assoc P (dualC a M), ha, ← Matrix.mul_assoc P (pad_u dim w V), p1]
        simp only [Matrix.mul_assoc]
      · set P := BaseUCom.proj n dim false
        rw [Matrix.mul_assoc (P * dualC b M) P, p0, ← Matrix.mul_assoc (P * dualC b M),
          Matrix.mul_assoc P (dualC b M), hb, ← Matrix.mul_assoc P (pad_u dim w V), p0]
        simp only [Matrix.mul_assoc]

/-- An operator trivial on every wire from `D` on commutes with every gate on those wires. -/
theorem commute_uc_eval_resource {D : Nat} {M : Square dim}
    (hM : ∀ w, D ≤ w → CommutesAt M w) :
    ∀ u : BaseUCom dim, (∀ w, w < D → BaseUCom.is_fresh w u) → M * uc_eval u = uc_eval u * M
  | .seq a b, h => by
      show M * (uc_eval b * uc_eval a) = uc_eval b * uc_eval a * M
      rw [← Matrix.mul_assoc, commute_uc_eval_resource hM b (fun w hw ↦ (h w hw).2),
        Matrix.mul_assoc, commute_uc_eval_resource hM a (fun w hw ↦ (h w hw).1),
        Matrix.mul_assoc]
  | .app1 U n, h => by
      have hn : D ≤ n := by
        by_contra hlt; exact h n (by omega) rfl
      cases U with
      | R θ ϕ lam => exact hM n hn _
  | .app2 U m n, h => by
      have hm : D ≤ m := by by_contra hlt; exact (h m (by omega)).1 rfl
      have hn : D ≤ n := by by_contra hlt; exact (h n (by omega)).2 rfl
      cases U
      show M * pad_ctrl dim m n σx = pad_ctrl dim m n σx * M
      unfold pad_ctrl
      rw [Matrix.mul_add, Matrix.add_mul, hM m hm, ← Matrix.mul_assoc, hM m hm,
        Matrix.mul_assoc, hM n hn, Matrix.mul_assoc]
  | .app3 U _ _ _, _ => by cases U

/-- ★ **A well-formed command on resource wires only is invisible to data observables**: its
dual fixes every operator trivial from `D` on. -/
theorem dualC_resource {D : Nat} :
    ∀ {C : BaseCom dim}, ComOK C → (∀ w, w < D → ComFresh w C) →
      ∀ {M : Square dim}, (∀ w, D ≤ w → CommutesAt M w) → dualC C M = M := by
  intro C h
  induction h with
  | cskip => exact fun _ _ _ ↦ rfl
  | @embedU u hu =>
      intro hf M hM
      show (uc_eval u)ᴴ * M * uc_eval u = M
      rw [Matrix.mul_assoc, commute_uc_eval_resource hM u hf,
        ← Matrix.mul_assoc, uc_eval_unitary_of_wellTyped u hu, Matrix.one_mul]
  | useq _ _ ih₁ ih₂ =>
      intro hf M hM
      show dualC _ (dualC _ M) = M
      rw [ih₂ (fun w hw ↦ (hf w hw).2) hM, ih₁ (fun w hw ↦ (hf w hw).1) hM]
  | @meas n c₁ c₂ hn _ _ ih₁ ih₂ =>
      intro hf M hM
      have hDn : D ≤ n := by by_contra hlt; exact (hf n (by omega)).1 rfl
      show (BaseUCom.proj n dim true)ᴴ * dualC c₁ M * BaseUCom.proj n dim true +
        (BaseUCom.proj n dim false)ᴴ * dualC c₂ M * BaseUCom.proj n dim false = M
      rw [ih₁ (fun w hw ↦ (hf w hw).2.1) hM, ih₂ (fun w hw ↦ (hf w hw).2.2) hM,
        BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
      have c1 : M * BaseUCom.proj n dim true = BaseUCom.proj n dim true * M := hM n hDn _
      have c0 : M * BaseUCom.proj n dim false = BaseUCom.proj n dim false * M := hM n hDn _
      rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj, Matrix.mul_assoc
        (BaseUCom.proj n dim false), c0, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj,
        ← Matrix.add_mul, BaseUCom.proj_true_add_proj_false n dim hn, Matrix.one_mul]

#verify_clean trace_dualC
#verify_clean obs_dualC
#verify_clean commutesAt_dualC
#verify_clean dualC_resource

#verify_clean chan_c_eval
#verify_clean chan_mixOn
#verify_clean chan_conditionalJ

end FormalRV.Descent.Passes
