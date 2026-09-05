/-
  FormalRV.QParamSpec.Basis.ForgetBasis —
  ★★★★★★ **THE `| none =>` ARM, MET ON A BASIS STATE.**

  `specTriple`'s general-ket arm is `satisfiesKetStab`, i.e.

      forgetRest dim rs (c_eval C ρin)  =  forgetRest dim rs (⟦ensures⟧ * ⟦ensures⟧ᴴ)

  where `rs = restWires dim (wires the ensures names)`.  Every producer of that arm so far has
  been either `satisfiesKetStab_of_eq` (a FULL density equality, which no measuring block has) or
  `Lookup/ListDriver`'s branch-list driver (a MIXTURE over measurement outcomes).  Neither serves
  the commonest remaining shape: **both sides are basis states, and they differ only on wires the
  `ensures` never names.**

  ★ THE THREE FACTS THAT SHAPE IS MADE OF (§2–§4), and they are stated here once rather than
  per lane:

    §2 `forgetRest_pure`        — forgetting a basis state gives a BASIS state: the same
                                  assignment with every forgotten wire pushed to `false`.
    §3 `forgetRest_pure_congr`  — hence two assignments that agree OUTSIDE `rs` are
                                  indistinguishable.  This is the arm's whole content for a
                                  block whose `ensures` names a sub-band.
    §4 `c_eval_rz_pure`         — a DIAGONAL gate is invisible to a basis density matrix.
                                  `specTriple` is phase-blind (`spectriple-is-phase-blind`), and
                                  this is the lemma that says so constructively rather than as a
                                  complaint: an `Rz` layer moves no amplitude, so `ρ` is fixed.

  ★★★★★ §3c IS A SECOND RAIL — TRACE PRESERVATION — and it is why this file imports
  `Shor/ProgramAdapters/BaseComCPTP`.  `forgetRest` is not an abstract map: it IS the program
  `resetChain`, so over on-device wires it is `ComOK` and preserves trace (`trace_forgetRest`,
  `trace_forgetRest_restWires`), as does the `.prog` rail's H-band circuit (`comOK_hBandCom`,
  `trace_hBandCom`).  That is what lets a lane refute a ZERO CHANNEL without opening a ket —
  `QParamSpecPPM/WriterArmVacuity` §2c and `Examples/Primer/NparHPPMSpecSat` §5 are the consumers.

  ⚠ §4 IS NOT A CLAIM THAT THE PHASE IS UNVERIFIED-BY-ACCIDENT.  A `(-1)^…` in an `ensures` is
  real content that `specTriple` cannot see; §4's `unit_smul_pure` is the other half of the same
  observation — a unit scalar cancels against its own conjugate in `v * vᴴ`.  A lane that wants
  the phase must state it on the VECTOR, as `Audit/.../VentCorrect.lean` does.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Basis.MeasBasis
import FormalRV.Shor.ProgramAdapters.BaseComCPTP

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisForget

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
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

/-! ### §3c ★★★★★ THE RAIL'S CIRCUITS ARE WELL-FORMED PROGRAMS — SO THEY PRESERVE TRACE

`forgetRest` is not an abstract map: it is `c_eval (resetChain dim rs)`, a PROGRAM.  Over
ON-DEVICE wires that program is well formed (`ComOK`), hence trace-preserving
(`Shor/ProgramAdapters/BaseComCPTP.c_eval_trace_preserving`).  ★ THAT IS WHAT LETS A LANE REFUTE A
ZERO CHANNEL WITHOUT OPENING A KET: a state of trace `1` and the state `0` cannot forget to the
same place, so a row whose `.prog` side is satisfied refutes a `.qppm` side that annihilates
(`QParamSpecPPM/WriterArmVacuity.satisfiesKetStab_zero_false_of_trace_ne_zero`, used at
`Examples/Primer/NparHPPMSpecSat` §5).  The `.prog` rail's own H-band circuit is well formed for
the same reason, so a row that cites `specTriple_of_hband` can read the trace of its output. -/

/-- `resetChain` over ON-DEVICE wires is a well-formed program. -/
theorem comOK_resetChain (dim : Nat) :
    ∀ rs : List Nat, (∀ w ∈ rs, w < dim) → ComOK (resetChain dim rs) := by
  intro rs
  induction rs with
  | nil => intro _; exact ComOK.cskip
  | cons w t ih =>
    intro h
    have hw : w < dim := h w (by simp)
    exact ComOK.useq
      (ComOK.meas hw (ComOK.embedU (UCom.WellTyped.app1 hw)) ComOK.cskip)
      (ih (fun x hx => h x (by simp [hx])))

/-- ★★★★ **FORGETTING ON-DEVICE WIRES PRESERVES TRACE.** -/
theorem trace_forgetRest (dim : Nat) (rs : List Nat) (h : ∀ w ∈ rs, w < dim)
    (ρ : DensityMat dim) : Matrix.trace (forgetRest dim rs ρ) = Matrix.trace ρ :=
  c_eval_trace_preserving (comOK_resetChain dim rs h) ρ

/-- The shape a `satisfiesKetStab` lane actually cites: the rest-set of a ket is on-device by
construction (`restWires_lt`), so no side condition is owed. -/
theorem trace_forgetRest_restWires (dim : Nat) (ws : List Nat) (ρ : DensityMat dim) :
    Matrix.trace (forgetRest dim (restWires dim ws) ρ) = Matrix.trace ρ :=
  trace_forgetRest dim _ (restWires_lt dim ws) ρ

/-- The `.prog` rail's H-band circuit — `n` Hadamards from `base` — is a well-formed program
whenever the band is on device.  (`specTriple_of_hband` is the row that produces it.) -/
theorem comOK_hBandCom (dim base : Nat) :
    ∀ n : Nat, base + n ≤ dim → ComOK (FormalRV.QParam.Ex1.hBandCom dim base n) := by
  intro n
  induction n with
  | zero => intro _; exact ComOK.cskip
  | succ k ih =>
    intro h
    exact ComOK.useq (ih (by omega)) (ComOK.embedU (UCom.WellTyped.app1 (by omega)))

/-- ★★★ **THE H-BAND CIRCUIT PRESERVES TRACE** — so a row that cites `specTriple_of_hband` knows
its output state is not `0`. -/
theorem trace_hBandCom (dim base n : Nat) (h : base + n ≤ dim) (ρ : DensityMat dim) :
    Matrix.trace (c_eval (FormalRV.QParam.Ex1.hBandCom dim base n) ρ) = Matrix.trace ρ :=
  c_eval_trace_preserving (comOK_hBandCom dim base n h) ρ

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

end FormalRV.QParamSpec.BasisForget
