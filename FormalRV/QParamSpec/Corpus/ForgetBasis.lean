/-
  FormalRV.QParamSpec.Corpus.ForgetBasis —
  ★★★★★★ **THE `| none =>` ARM, MET ON A BASIS STATE.**

  `specTriple`'s general-ket arm is `satisfiesKetStab`, i.e.

      forgetRest dim rs (c_eval C ρin)  =  forgetRest dim rs (⟦ensures⟧ * ⟦ensures⟧ᴴ)

  where `rs = restWires dim (wires the ensures names)`.  Every producer of that arm so far has
  been either `satisfiesKetStab_of_eq` (a FULL density equality, which no measuring block has) or
  `Lookup/ListDriver`'s branch-list driver (a MIXTURE over measurement outcomes).  Neither serves
  the commonest remaining shape: **both sides are basis states, and they differ only on wires the
  `ensures` never names.**

  ★ THE THREE FACTS THAT SHAPE IS MADE OF, and they are stated here once rather than per lane:

    §2 `forgetRest_pure`        — forgetting a basis state gives a BASIS state: the same
                                  assignment with every forgotten wire pushed to `false`.
    §3 `forgetRest_pure_congr`  — hence two assignments that agree OUTSIDE `rs` are
                                  indistinguishable.  This is the arm's whole content for a
                                  block whose `ensures` names a sub-band.
    §4 `c_eval_rz_pure`         — a DIAGONAL gate is invisible to a basis density matrix.
                                  `specTriple` is phase-blind (`spectriple-is-phase-blind`), and
                                  this is the lemma that says so constructively rather than as a
                                  complaint: an `Rz` layer moves no amplitude, so `ρ` is fixed.

  ⚠ §4 IS NOT A CLAIM THAT THE PHASE IS UNVERIFIED-BY-ACCIDENT.  A `(-1)^…` in an `ensures` is
  real content that `specTriple` cannot see; §5's `unit_smul_pure` is the other half of the same
  observation — a unit scalar cancels against its own conjugate in `v * vᴴ`.  A lane that wants
  the phase must state it on the VECTOR, as `Audit/.../VentCorrect.lean` does.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.MeasBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusForget

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusMeasBasis
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-! ## §1 THE ASSIGNMENT A FORGET LEAVES BEHIND -/

/-- push every wire of `rs` to `false`, leave the rest alone. -/
def clearOn (rs : List Nat) (f : BasisFn) : BasisFn := fun w => if w ∈ rs then false else f w

theorem clearOn_nil (f : BasisFn) : clearOn [] f = f := by
  funext w; simp [clearOn]

/-- ⚠ THE ORDER MATTERS AND IT IS THIS ONE.  `forgetRest` resets the HEAD first and recurses on
the tail, so the tail's `clearOn` is applied to the already-updated assignment. -/
theorem clearOn_cons (w : Nat) (t : List Nat) (f : BasisFn) :
    clearOn t (update f w false) = clearOn (w :: t) f := by
  funext u
  by_cases hu : u ∈ t
  · simp [clearOn, hu]
  · by_cases hw : u = w
    · subst hw; simp [clearOn, hu, update]
    · simp [clearOn, hu, hw, update, Ne.symm hw]

theorem clearOn_congr (rs : List Nat) (f g : BasisFn) (h : ∀ w, w ∉ rs → f w = g w) :
    clearOn rs f = clearOn rs g := by
  funext w
  by_cases hw : w ∈ rs
  · simp [clearOn, hw]
  · simp [clearOn, hw, h w hw]

/-! ## §2 ★★★★★★ FORGETTING A BASIS STATE GIVES A BASIS STATE -/

/-- one reset, on a basis state.  `resetAt` is `measure w; on 1 flip w`, so it is an `if` on
`f w` and both branches land on `update f w false`. -/
theorem resetAt_pure (dim w : Nat) (hw : w < dim) (f : BasisFn) :
    c_eval (resetAt dim w) (pureOf dim f) = pureOf dim (update f w false) := by
  show c_eval (Com.meas w (Com.embedU (BaseUCom.X w)) Com.cskip) (pureOf dim f) = _
  rw [c_eval_meas_pure dim w hw _ _ f]
  by_cases hf : f w
  · rw [if_pos hf, c_eval_x_pure dim w hw f, hf]
    rfl
  · rw [if_neg hf]
    have : update f w false = f := by
      funext u
      by_cases hu : u = w
      · subst hu; simp [update, Bool.not_eq_true] at hf ⊢; exact hf
      · simp [update, hu]
    rw [this]
    rfl

/-- ★★★★★★ **THE MARGINAL OF A BASIS STATE IS A BASIS STATE.**  Everything the `| none =>` arm
needs about the LEFT-hand side of a basis row, in one induction. -/
theorem forgetRest_pure (dim : Nat) :
    ∀ (rs : List Nat), (∀ w ∈ rs, w < dim) → ∀ f : BasisFn,
      forgetRest dim rs (pureOf dim f) = pureOf dim (clearOn rs f)
  | [],     _, f => by rw [forgetRest_nil, clearOn_nil]
  | w :: t, h, f => by
      rw [forgetRest_cons, resetAt_pure dim w (h w (by simp)) f,
        forgetRest_pure dim t (fun u hu => h u (by simp [hu])), clearOn_cons]

/-! ## §3 ★★★★★★★ THE ARM, FOR TWO ASSIGNMENTS THAT AGREE ON THE NAMED BAND -/

/-- ★★★★★★★ **TWO BASIS STATES AGREEING OUTSIDE `rs` HAVE THE SAME MARGINAL.**  This is the
whole of `satisfiesKetStab` for a block whose `assumes` and `ensures` are basis writers over
DIFFERENT wire sets — the commonest remaining shape in the paper lanes, and the one no existing
producer covered. -/
theorem forgetRest_pure_congr (dim : Nat) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (f g : BasisFn) (h : ∀ w, w ∉ rs → f w = g w) :
    forgetRest dim rs (pureOf dim f) = forgetRest dim rs (pureOf dim g) := by
  rw [forgetRest_pure dim rs hrs f, forgetRest_pure dim rs hrs g, clearOn_congr rs f g h]

/-! ### §3b `restWires`, AS A MEMBERSHIP -/

theorem mem_restWires (dim : Nat) (ws : List Nat) (w : Nat) (h : w ∈ restWires dim ws) :
    w < dim ∧ w ∉ ws := by
  rw [restWires, List.mem_filter, List.mem_range] at h
  exact ⟨h.1, by simpa using h.2⟩

theorem restWires_lt (dim : Nat) (ws : List Nat) : ∀ w ∈ restWires dim ws, w < dim :=
  fun w hw => (mem_restWires dim ws w hw).1

/-- the contrapositive shape a lane actually cites: OUTSIDE the rest-band and inside `[0,dim)`
means the assertion NAMES the wire. -/
theorem mem_of_not_mem_restWires (dim : Nat) (ws : List Nat) (w : Nat) (hlt : w < dim)
    (h : w ∉ restWires dim ws) : w ∈ ws := by
  by_contra hc
  exact h (by rw [restWires, List.mem_filter, List.mem_range]; exact ⟨hlt, by simpa using hc⟩)

/-! ## §4 ★★★★★ A DIAGONAL GATE IS INVISIBLE TO A BASIS DENSITY MATRIX

`Rz` multiplies `|f⟩` by a phase and moves no amplitude, so `U ρ Uᴴ = ρ` on `ρ = |f⟩⟨f|`.
⚠ This is `specTriple`'s phase-blindness, stated as a usable lemma. -/

theorem exp_unit (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  show Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = 1
  rw [Complex.mul_conj]
  norm_cast
  show Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1
  rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith [h]

/-- ★★★★★ **A UNIT SCALAR CANCELS IN `v * vᴴ`.**  The reason a `(-1)^…` or an `ω(…)` in an
`ensures` is invisible to `specTriple`. -/
theorem unit_smul_pure {dim : Nat} (s : ℂ) (hs : s * star s = 1)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (s • v) * (s • v)ᴴ = v * vᴴ := by
  rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul, hs, one_smul]

/-- ★★★★★★ **AN `Rz` FIXES A BASIS DENSITY MATRIX.** -/
theorem c_eval_rz_pure (dim q : Nat) (hq : q < dim) (θ : ℝ) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.Rz θ q)) (pureOf dim f) = pureOf dim f := by
  show c_eval (Com.embedU (BaseUCom.Rz θ q)) (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [c_eval_embedU_pure, f_to_vec_Rz_uc_eval dim q hq θ f]
  by_cases hf : f q
  · rw [if_pos hf]
    exact unit_smul_pure _ (exp_unit θ) _
  · rw [if_neg hf, one_smul]
    rfl

/-! ## §V ANTI-VACUITY — the lemmas above must still REFUSE a real error -/

section AntiVacuity

/-- CONTROL.  §3 is not "any two assignments": dropping the agreement hypothesis is FALSE.  At
`dim = 1`, `rs = []` (the assertion names wire `0`), the two basis states are orthogonal and their
marginals differ — `forgetRest` with an EMPTY rest-band is the identity. -/
theorem forgetRest_pure_congr_needs_agreement :
    ∃ (dim : Nat) (rs : List Nat) (f g : BasisFn),
      (∀ w ∈ rs, w < dim) ∧
      forgetRest dim rs (pureOf dim f) ≠ forgetRest dim rs (pureOf dim g) := by
  refine ⟨1, [], (fun _ => false), (fun _ => true), by simp, ?_⟩
  rw [forgetRest_nil, forgetRest_nil]
  intro h
  have h00 := congrArg (fun M => M ⟨0, by norm_num⟩ ⟨0, by norm_num⟩) h
  simp only [pureOf, Matrix.mul_apply, Finset.univ_unique, Matrix.conjTranspose_apply,
    Finset.sum_singleton] at h00
  norm_num [f_to_vec, FormalRV.Framework.basis_vector] at h00

/-- CONTROL.  §2 really does CLEAR the band — it is not the identity.  With `rs = [0]` the two
distinct basis states of one wire become the SAME marginal, which is exactly the collapse the
`| none =>` arm is built on. -/
theorem forgetRest_pure_really_clears :
    forgetRest 1 [0] (pureOf 1 (fun w => w == 0))
      = forgetRest 1 [0] (pureOf 1 (fun _ => false)) := by
  refine forgetRest_pure_congr 1 [0] (by simp) _ _ (fun w hw => ?_)
  have : w ≠ 0 := fun h => hw (by simp [h])
  simp [this]

end AntiVacuity

end FormalRV.QParamSpec.CorpusForget
