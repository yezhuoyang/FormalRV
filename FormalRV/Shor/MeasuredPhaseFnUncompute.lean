/-
  FormalRV.Shor.MeasuredPhaseFnUncompute — the GENERIC single-wire measurement-uncompute
  channel with an ARBITRARY unitary phase fixup, and its OFF-DIAGONAL density theorem.

  `measPhaseFnUncompute dim U q = H q ; meas q (U ; X q) cskip`
  is the measurement-based uncompute of ANY data-dependent single-bit ancilla `q`
  (e.g. the modular adder's final comparison flag): X-measure the ancilla; on
  outcome 1 apply an arbitrary fixup unitary `U` and reset `q` with `X q`; on
  outcome 0 do nothing.  The ONLY requirement on `U` is a per-basis-state
  DIAGONAL-PHASE hypothesis on the post-projection state:

      `U |update f q 1⟩ = (-1)^{f q} • |update f q 1⟩`

  i.e. `U` acts diagonally on the relevant basis state with exactly the phase the
  measurement left behind.  Given that, the channel is the PERFECT uncompute:

  OFF-DIAGONAL headline (`measPhaseFnUncompute_outer`): the channel maps the
  outer product `|f₁⟩⟨f₂|` to `|update f₁ q 0⟩⟨update f₂ q 0|`, with NO
  cross-branch equality on `f₁ q` vs `f₂ q` — the measured values may differ;
  each branch's phase is cancelled by its own diagonal-phase hypothesis, so BOTH
  measurement outcomes land on the same cleaned state and coherence survives.

  This closes the MEASUREMENT physics of any data-dependent single-wire `mz`
  generically: the residual obligation is exhibiting a concrete diagonal-phase
  unitary — a pure unitary-circuit obligation.  The sanity corollary
  `measPhaseFn_subsumes_AND` instantiates `U := CZ a b` and recovers the plain
  measured-AND uncompute, guarding against a vacuous hypothesis shape.

  Mirrors `FormalRV.Shor.MeasuredANDUncompute` (plain-AND channel),
  `FormalRV.Shor.MeasuredANDNUncompute` (negated-AND channel) and
  `FormalRV.Shor.MeasuredStageCoherence` §10 (off-diagonal assembly).
  No `sorry`, no `native_decide`, no axioms beyond the prelude
  (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredPhaseFnUncompute

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredANDUncompute (sqrt2_half_mul_star f_to_vec_CZ measAND_branch0_basis)
open FormalRV.Shor.MeasuredStageCoherence (conj_outer_product₂ smul_outer_product₂)
open Matrix

noncomputable section

/-! ## The channel

    `H q ; meas q (U ; X q) skip` — X-measure the data-dependent ancilla `q`;
    on outcome 1 apply the arbitrary fixup unitary `U` and reset `q` with `X q`
    (the measured qubit is in `|1⟩`, so `X` releases it as `|0⟩`);
    on outcome 0 do nothing.  EXACTLY `measANDUncompute`'s shape with the
    `CZ a b` fixup generalized to `U`. -/

/-- The generic single-wire measurement-uncompute channel with an arbitrary
    unitary phase fixup `U`, as a `Com` program:
    `H q ; meas q (U ; X q) skip`. -/
def measPhaseFnUncompute (dim : Nat) (U : BaseUCom dim) (q : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q))
    (Com.meas q (Com.useq (Com.embedU U) (Com.embedU (BaseUCom.X q))) Com.cskip)

/-! ## Branch 1 on a single basis state — the new mathematics

    Branch 0 is REUSED from the plain-AND file (`measAND_branch0_basis` is
    generic in `f`: projecting the Hadamard-rotated ancilla onto `|0⟩` already
    yields the cleaned state, independent of any fixup). -/

/-- **Branch 1 (outcome 1, `U ; X q` fixup)**: projecting onto `|1⟩` leaves the
    phase `(-1)^{f q}`; the classically-controlled fixup `U` — assumed
    DIAGONAL-PHASE on the specific post-projection basis state,
    `U |update f q 1⟩ = (-1)^{f q} • |update f q 1⟩` — cancels it, and `X q`
    resets the ancilla: net result the same cleaned state with amplitude
    `√2/2`. -/
theorem measPhaseFn_branch1_basis {dim : Nat} (U : BaseUCom dim) (q : Nat) (hq : q < dim)
    (f : Nat → Bool)
    (hU : uc_eval U * f_to_vec dim (update f q true)
        = (if f q then (-1 : ℂ) else 1) • f_to_vec dim (update f q true)) :
    uc_eval (BaseUCom.X q : BaseUCom dim)
        * (uc_eval U * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim f)))
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f q false) := by
  -- (a) Hadamard + projection onto |1⟩: state ∝ |update f q true⟩ with the
  --     leftover phase `(-1)^{f q}` from the H rotation.
  rw [f_to_vec_H_uc_eval dim q hq f, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      proj_true_on_f_to_vec dim q hq, proj_true_on_f_to_vec dim q hq]
  simp only [update_eq, Bool.false_eq_true, if_true, if_false, smul_zero, zero_add]
  -- (b) the fixup `U`: diagonal phase `(-1)^{f q}` on |update f q true⟩ (hU).
  rw [Matrix.mul_smul, hU]
  -- (c) `X q`: reset the measured ancilla to |0⟩.
  rw [Matrix.mul_smul, Matrix.mul_smul, f_to_vec_X_uc_eval dim q hq (update f q true)]
  simp only [update_idem, update_eq, Bool.not_true]
  -- (d) the two `(-1)^{f q}` phases cancel.
  rw [smul_smul]
  cases h : f q <;> simp

/-! ## Off-diagonal density assembly — mirror of `MeasuredStageCoherence` §10 -/

/-- **Off-diagonal channel plumbing** — if BOTH measurement branches send
    `ψ₁ ↦ (√2/2)ψ₁'` and `ψ₂ ↦ (√2/2)ψ₂'`, then the generic measurement-uncompute
    channel sends the OUTER product `ψ₁ψ₂ᴴ` to `ψ₁'ψ₂'ᴴ` — with NO requirement
    that `ψ₁, ψ₂` share the measured value.  Cross-branch analogue of
    `MeasuredStageCoherence.measANDUncompute_pure_step₂`, with the true branch's
    two conjugation layers being `U ; X q`. -/
theorem measPhaseFnUncompute_pure_step₂ {dim : Nat} (U : BaseUCom dim) (q : Nat)
    (ψ₁ ψ₂ ψ₁' ψ₂' : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h0₁ : proj q dim false * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h1₁ : uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval U * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h0₂ : proj q dim false * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂')
    (h1₂ : uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval U * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂)))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂') :
    c_eval (measPhaseFnUncompute dim U q) (ψ₁ * ψ₂ᴴ) = ψ₁' * ψ₂'ᴴ := by
  simp only [measPhaseFnUncompute, c_eval_useq, c_eval_meas, c_eval_embedU, c_eval_skip]
  rw [conj_outer_product₂ (uc_eval (BaseUCom.H q : BaseUCom dim)) ψ₁ ψ₂,
      conj_outer_product₂ (proj q dim true)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂),
      conj_outer_product₂ (proj q dim false)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂),
      conj_outer_product₂ (uc_eval U)
        (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁))
        (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂)),
      conj_outer_product₂ (uc_eval (BaseUCom.X q : BaseUCom dim))
        (uc_eval U * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)))
        (uc_eval U * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂))),
      h0₁, h0₂, h1₁, h1₂, smul_outer_product₂, sqrt2_half_mul_star, ← add_smul]
  norm_num

/-- **★ THE OFF-DIAGONAL GENERIC MEASURED-PHASE-FIXUP SLICE ★** — the generic
    single-wire measurement-uncompute channel preserves the off-diagonal outer
    product `|f₁⟩⟨f₂|`, mapping it to `|update f₁ q 0⟩⟨update f₂ q 0|`, provided
    EACH branch independently satisfies its diagonal-phase hypothesis
    `U |update f_k q 1⟩ = (-1)^{f_k q} • |update f_k q 1⟩` — with NO cross-branch
    equality on `f₁ q` vs `f₂ q`: the measured wire may hold DIFFERENT values on
    the two branches, yet coherence survives because the classically-controlled
    fixup `U ; X q` makes BOTH measurement outcomes land on the same cleaned
    state.  This closes the MEASUREMENT physics of ANY data-dependent single-wire
    `mz` (e.g. the modular adder's final comparison flag): the residual is
    exhibiting a concrete diagonal-phase unitary — a pure unitary-circuit
    obligation. -/
theorem measPhaseFnUncompute_outer {dim : Nat} (U : BaseUCom dim) (q : Nat) (hq : q < dim)
    (f₁ f₂ : Nat → Bool)
    (hU₁ : uc_eval U * f_to_vec dim (update f₁ q true)
        = (if f₁ q then (-1 : ℂ) else 1) • f_to_vec dim (update f₁ q true))
    (hU₂ : uc_eval U * f_to_vec dim (update f₂ q true)
        = (if f₂ q then (-1 : ℂ) else 1) • f_to_vec dim (update f₂ q true)) :
    c_eval (measPhaseFnUncompute dim U q) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update f₁ q false) * (f_to_vec dim (update f₂ q false))ᴴ :=
  measPhaseFnUncompute_pure_step₂ U q (f_to_vec dim f₁) (f_to_vec dim f₂)
    (f_to_vec dim (update f₁ q false)) (f_to_vec dim (update f₂ q false))
    (measAND_branch0_basis q hq f₁)
    (measPhaseFn_branch1_basis U q hq f₁ hU₁)
    (measAND_branch0_basis q hq f₂)
    (measPhaseFn_branch1_basis U q hq f₂ hU₂)

/-! ## Sanity corollary: the generic channel SUBSUMES the plain measured-AND case

    Instantiating `U := CZ a b` recovers `measANDUncompute_outer`'s statement —
    a guard that the diagonal-phase hypothesis shape is NOT vacuous: the plain
    AND fixup satisfies it via `f_to_vec_CZ` + the AND constraint. -/

/-- The generic channel with fixup `CZ a b` on an AND-computed ancilla `c`
    (`f_k c = f_k a ∧ f_k b` per branch) preserves `|f₁⟩⟨f₂|` and clears `c` —
    the plain measured-AND uncompute is the special case `U := CZ a b`. -/
theorem measPhaseFn_subsumes_AND {dim : Nat} (a b c : Nat) (ha : a < dim) (hb : b < dim)
    (hc : c < dim) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f₁ f₂ : Nat → Bool)
    (hf₁ : f₁ c = (f₁ a && f₁ b)) (hf₂ : f₂ c = (f₂ a && f₂ b)) :
    c_eval (measPhaseFnUncompute dim (BaseUCom.CZ a b) c) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update f₁ c false) * (f_to_vec dim (update f₂ c false))ᴴ := by
  have hU₁ : uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim (update f₁ c true)
      = (if f₁ c then (-1 : ℂ) else 1) • f_to_vec dim (update f₁ c true) := by
    rw [f_to_vec_CZ dim a b ha hb hab (update f₁ c true),
        update_neq f₁ c a true hac, update_neq f₁ c b true hbc, ← hf₁]
  have hU₂ : uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim (update f₂ c true)
      = (if f₂ c then (-1 : ℂ) else 1) • f_to_vec dim (update f₂ c true) := by
    rw [f_to_vec_CZ dim a b ha hb hab (update f₂ c true),
        update_neq f₂ c a true hac, update_neq f₂ c b true hbc, ← hf₂]
  exact measPhaseFnUncompute_outer (BaseUCom.CZ a b) c hc f₁ f₂ hU₁ hU₂

end -- noncomputable section

end FormalRV.Shor.MeasuredPhaseFnUncompute

-- ✅ ★ branch 1 (the new mathematics): the classically-controlled `U ; X q` fixup — with `U` only
--    assumed DIAGONAL-PHASE on the post-projection basis state — cancels the leftover `(-1)^{f q}`
--    phase and resets the ancilla:
#verify_clean FormalRV.Shor.MeasuredPhaseFnUncompute.measPhaseFn_branch1_basis
-- ✅ ★ THE OFF-DIAGONAL GENERIC MEASURED-PHASE-FIXUP SLICE: measPhaseFnUncompute preserves |f₁⟩⟨f₂|
--    even when the measured wire holds DIFFERENT values on the two branches — closes the measurement
--    physics of ANY data-dependent single-wire mz, given a per-branch diagonal-phase fixup unitary:
#verify_clean FormalRV.Shor.MeasuredPhaseFnUncompute.measPhaseFnUncompute_outer
-- ✅ sanity: the generic channel SUBSUMES the plain measured-AND case (U := CZ a b), so the
--    diagonal-phase hypothesis shape is NOT vacuous:
#verify_clean FormalRV.Shor.MeasuredPhaseFnUncompute.measPhaseFn_subsumes_AND
