/-
  FormalRV.Audit.GidneyEkera2021.EHAsymSelectedCosetStatePrep — PAPER-FAITHFUL EH-width specialization of the
  asymmetric two-base selected-coset state lift.  The first exponent register spans `a = ℓ+m` logical qubits
  (`nE1` grouped windows with `ℓ+m ≤ wE·nE1`), the second `b = ℓ` (`nE2`, `ℓ ≤ wE·nE2`), matching GE2021/EH.
  Coefficient support is `e₁ < 2^(ℓ+m)`, `e₂ < 2^ℓ` (padding bits zero); the prepared accumulator coset-encodes
  `ehModexpGroupTarget g y_inv N e₁ e₂`.  EXACT-IDEAL / off-wrap (deviation bound is future work).

  Reuse-only: `twoBaseWindowedExpGateAsym_uc_eval_canonical`, `twoBase_finalY_isCosetRep`.
  No sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpUcEvalAsym
import FormalRV.Arithmetic.Windowed.WindowedExpCosetState
import FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHAsymSelectedCosetStatePrep

open scoped BigOperators
open FormalRV.Framework (Gate uc_eval f_to_vec)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedCoset (IsCosetRep)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)

/-- **★ Deliverable C — the paper-faithful EH-width selected-coset state prep.**  The ACTUAL asymmetric
    selected-coset circuit, on the EH exponent superposition (`e₁ < 2^(ℓ+m)`, `e₂ < 2^ℓ`, accumulator `1`),
    prepares the term-by-term output superposition with accumulator `finalY(e₁,e₂)`. -/
theorem ehAsymSelectedCoset_preparesGroupTargetState
    (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv N ℓ m eBase2 : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2) (hnE12 : nE2 ≤ nE1)
    (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hcover1 : ℓ + m ≤ wE * nE1) (hcover2 : ℓ ≤ wE * nE2)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2)
    (hnowrap1 : ∀ e1, e1 < 2 ^ (ℓ + m) → g ^ e1 * 1 < 2 ^ bits)
    (hnowrap2 : ∀ e1 e2, e1 < 2 ^ (ℓ + m) → e2 < 2 ^ ℓ →
      y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) < 2 ^ bits) :
    uc_eval (Gate.toUCom (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
        (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2))
      * (∑ e1 ∈ Finset.range (2 ^ (ℓ + m)), ∑ e2 ∈ Finset.range (2 ^ ℓ),
          c e1 e2 • f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
            (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 1 e1 e2 eBase2))
      = ∑ e1 ∈ Finset.range (2 ^ (ℓ + m)), ∑ e2 ∈ Finset.range (2 ^ ℓ),
          c e1 e2 • f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
            (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2
              (y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) % 2 ^ bits) e1 e2 eBase2) := by
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro e1 he1
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro e2 he2
  rw [Finset.mem_range] at he1 he2
  rw [Matrix.mul_smul]
  congr 1
  have hb1' : e1 < (2 ^ wE) ^ nE1 := by
    rw [← pow_mul]; exact lt_of_lt_of_le he1 (Nat.pow_le_pow_right (by norm_num) hcover1)
  have hb2' : e2 < (2 ^ wE) ^ nE2 := by
    rw [← pow_mul]; exact lt_of_lt_of_le he2 (Nat.pow_le_pow_right (by norm_num) hcover2)
  exact twoBaseWindowedExpGateAsym_uc_eval_canonical wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
    1 e1 e2 N 1 eBase2 hwE hwM hnE1 hnE2 hnE12 hbits hb1 (Nat.one_lt_two_pow_iff.mpr (by omega))
    hb1' hb2' hg hyi ⟨rfl, Nat.one_lt_two_pow_iff.mpr (by omega)⟩ (hnowrap1 e1 he1)
    (hnowrap2 e1 e2 he1 he2) heB2

/-- **★ Deliverable C (coset↔target) — the prepared accumulator coset-encodes the EH group target.**
    `finalY % N = ehModexpGroupTarget g y_inv N e₁ e₂`.  Width-agnostic (reuses `twoBase_finalY_isCosetRep`). -/
theorem ehAsymSelectedCoset_finalY_isGroupTarget
    (bits N g y_inv e1 e2 : Nat) (hb1 : 1 ≤ bits)
    (hnowrap1 : g ^ e1 * 1 < 2 ^ bits)
    (hnowrap2 : y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) < 2 ^ bits) :
    IsCosetRep bits N (y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) % 2 ^ bits) (g ^ e1 * y_inv ^ e2 * 1)
      ∧ (y_inv ^ e2 * (g ^ e1 * 1 % 2 ^ bits) % 2 ^ bits) % N
          = ehModexpGroupTarget g y_inv N e1 e2 := by
  have hcr := twoBase_finalY_isCosetRep bits N g y_inv 1 e1 e2 1
    ⟨rfl, Nat.one_lt_two_pow_iff.mpr (by omega)⟩ hnowrap1 hnowrap2
  refine ⟨hcr, ?_⟩
  rw [hcr.1]; unfold ehModexpGroupTarget; rw [mul_one]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHAsymSelectedCosetStatePrep.ehAsymSelectedCoset_preparesGroupTargetState
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHAsymSelectedCosetStatePrep.ehAsymSelectedCoset_finalY_isGroupTarget

end FormalRV.Audit.GidneyEkera2021.EHAsymSelectedCosetStatePrep
