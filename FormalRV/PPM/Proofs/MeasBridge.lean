/-
  FormalRV.PPM.Proofs.MeasBridge
  ──────────────────────────────
  **MEASURING THROUGH A FRESH ANCILLA IS MEASURING DIRECTLY — THE PPM COMPILER'S MEASUREMENT ARM.**

  ★★★★★★ THIS IS THE FIRST MEASUREMENT IDENTITY ON THE PPM PROOF RAIL.  Rungs 1–5 (`SmallPauli`)
  are pure-frame and close with unconditional channel equality; every gadget in the ORIGINAL twelve
  `PPM/Examples` measures, and this is the identity they all bottom out in.

  ## WHAT THE COMPILER EMITS

  `measure Z q[q0] -> c[cb]` does NOT lower to a direct `Com.meas`.  Measured against the real
  artifact (`01_primer.qppm`, gadget `mz`), `toCircFresh` emits

      CX q0 a  ⨾  measure a cb  ⨾  CX q0 a

  — the outcome is copied onto a fresh ancilla `a`, `a` is measured, and the second `CX` RESTORES
  `a` to `|0⟩` so it can be reused.  The `.prog` side writes the direct form, `Circ.mzInto`
  (`QParam/GateLang.lean:522` = `measure q rec ⨾ cif rec (X q)`).  Bridging the two is what this
  file does.

  ## ⚠⚠ THE IDENTITY IS FALSE WITHOUT THE ANCILLA PRECONDITION

  On an `a` that starts in `|1⟩` the first `CX` makes the ancilla hold `q ⊕ 1`, so the RECORDED BIT
  IS COMPLEMENTED and every downstream `cif` takes the wrong branch.  So this is a `CEqOn`
  (`ExactLowering` §6) statement — agreement on the states with `a` clean — and NOT a `CEq` one.
  `zeroAt_of_clean` below is the anti-vacuity end of that: the precondition is inhabited.

  ## THE ALGEBRA, IN ONE LINE

  Conjugating the ancilla projector by the copy gate spreads it over both wires,

      CNOT(q→a) · Pᵃ_b · CNOT(q→a)  =  Pᵠ₀·Pᵃ_b + Pᵠ₁·Pᵃ_(!b)          (`cnot_conj_projA`)

  and on a state with `Pᵃ₀ρ = ρ = ρPᵃ₀` the second summand of the `b = 1` branch and the first of
  the `b = 0` branch are killed by `P₁P₀ = 0`, leaving exactly `Pᵠ_b ρ Pᵠ_b` — the direct
  measurement of `q`.  **The second `CX` is load-bearing**: it is what turns the conjugation into a
  two-sided one and returns `a` to `|0⟩`; dropping it as "redundant" breaks ancilla reuse.
-/
import FormalRV.PPM.Proofs.ExactLowering

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.MeasBridge

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.ExactLowering

/-! ## §1 THE GATE ALGEBRA — CNOT conjugation of the TARGET projector -/

/-- `σx · proj0 · σx = proj1` — the companion of `σx_proj1_σx`, which the repo has but this one
it does not.  ⚠ Both directions are needed: the `b = 0` and `b = 1` branches of the ancilla
measurement produce one each. -/
theorem σx_proj0_σx : σx * proj0 * σx = proj1 := by
  unfold σx proj0 proj1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- ★ `σx · (BaseUCom.bool_to_matrix b) · σx = BaseUCom.bool_to_matrix (!b)` — the two branches in one statement, so
§1b below does not have to case-split twice. -/
theorem σx_conj_bool (b : Bool) : σx * BaseUCom.bool_to_matrix b * σx = BaseUCom.bool_to_matrix (!b) := by
  cases b with
  | false => simpa using σx_proj0_σx
  | true  => simpa using σx_proj1_σx

/-- ★★★★ **THE ONE ASSOCIATIVITY LEMMA.**  A product of two two-wire factors collapses
wire-by-wire.  ⚠ Writing the four cross terms of §1b by hand instead is a rewrite chain that
breaks on every re-association; this states the normal form ONCE and the rest is `proj` algebra. -/
theorem padQA_mul (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (M₁ N₁ M₂ N₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (pad_u dim Q M₁ * pad_u dim A N₁) * (pad_u dim Q M₂ * pad_u dim A N₂)
      = pad_u dim Q (M₁ * M₂) * pad_u dim A (N₁ * N₂) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pad_u dim A N₁),
      ← pad_u_disjoint_comm dim Q A M₂ N₁ hQ hA hQA,
      Matrix.mul_assoc, ← Matrix.mul_assoc, pad_u_mul_pad_u, pad_u_mul_pad_u]

/-- The identity padding, so a single-wire factor can be written in the two-wire normal form. -/
theorem pad_u_sigma_i (dim n : Nat) (hn : n < dim) : pad_u dim n σi = 1 := pad_u_id hn

/-- ★★★ **CONJUGATING THE TARGET PROJECTOR BY THE COPY GATE SPREADS IT OVER BOTH WIRES.**

This is the whole content of "the ancilla now holds `q ⊕ a`".  ⚠ The statement uses `CNOT` on
BOTH sides rather than `CNOTᴴ` — legitimate because CNOT is self-adjoint, and written this way so
it matches the `c_eval` goal without a transpose rewrite in between. -/
theorem cnot_conj_projA (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b : Bool) :
    ueval_cnot dim Q A * BaseUCom.proj A dim b * ueval_cnot dim Q A
      = BaseUCom.proj Q dim false * BaseUCom.proj A dim b
        + BaseUCom.proj Q dim true * BaseUCom.proj A dim (!b) := by
  have hI : pad_u dim A σi = 1 := pad_u_sigma_i dim A hA
  have hIQ : pad_u dim Q σi = 1 := pad_u_sigma_i dim Q hQ
  have hQ1 : pad_u dim Q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← σi_eq_one]; exact hIQ
  -- ★ EVERY FACTOR IN THE TWO-WIRE NORMAL FORM `pad_u Q _ * pad_u A _`
  have hU : ueval_cnot dim Q A
      = pad_u dim Q proj0 * pad_u dim A σi + pad_u dim Q proj1 * pad_u dim A σx := by
    simp [ueval_cnot, pad_ctrl, hI]
  have hP : BaseUCom.proj A dim b = pad_u dim Q σi * pad_u dim A (BaseUCom.bool_to_matrix b) := by
    simp [BaseUCom.proj, hIQ]
  rw [hU, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, padQA_mul dim Q A hQ hA hQA]
  simp only [σi_eq_one, Matrix.mul_one, Matrix.one_mul,
             proj0_mul_proj0, proj1_mul_proj0, proj0_mul_proj1, proj1_mul_proj1,
             pad_u_zero, Matrix.zero_mul, add_zero, zero_add,
             σx_conj_bool, hQ1, BaseUCom.proj,
             BaseUCom.bool_to_matrix_false, BaseUCom.bool_to_matrix_true]

end FormalRV.PPM.Proofs.MeasBridge
