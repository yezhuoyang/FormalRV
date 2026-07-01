/-
  FormalRV.Shor.WindowedCircuit — WindowedExpUcEvalAsym: WellTyped + canonical `uc_eval` + superposition +
  coset-accumulator lift for the ASYMMETRIC two-base selected-coset gate (mirrors the symmetric
  WindowedExpWellTyped / WindowedExpUcEval / WindowedExpCosetState, reusing their primitives).

  Reuse-only.  No sorry / new axioms / native_decide.  `uc_eval` basis + finite-superposition level only.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpTwoBaseAsym
import FormalRV.Arithmetic.Windowed.WindowedExpWellTyped
import FormalRV.Arithmetic.Windowed.WindowedExpUcEval
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open scoped BigOperators
open FormalRV.Framework (Gate uc_eval f_to_vec)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCoset (IsCosetRep)

/-- **★ The asymmetric composed gate is well-typed.**  `windowedExpInPlaceQ` (nE1) well-typed at `dim`
    (`expTopIdx₁ ≤ dim`) + the relabel adapter (nE2, at `eBase2`) well-typed. -/
theorem twoBaseWindowedExpGateAsym_wellTyped (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
    eBase2 dim : Nat) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hswap : eBaseDefault wE wM bits numWin + nE2 * wE ≤ eBase2)
    (hdim1 : expTopIdx wE wM bits numWin nE1 ≤ dim) (hdim : eBase2 + nE2 * wE ≤ dim) :
    Gate.WellTyped dim
      (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2) := by
  unfold twoBaseWindowedExpGateAsym
  exact ⟨windowedExpInPlaceQ_cuccaro_wellTyped wE wM bits numWin nE1 g ginv dim hwEM hb1 hbits hdim1,
    windowedExpInPlaceQAt_wellTyped wE wM bits numWin nE2 y_inv y_inv_inv eBase2 dim hwEM hb1 hbits
      hswap hdim⟩

/-- **★ `uc_eval` lift of the asymmetric composed gate** (basis action = classical `applyNat`). -/
theorem twoBaseWindowedExpGateAsym_uc_eval (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
    eBase2 dim : Nat) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hswap : eBaseDefault wE wM bits numWin + nE2 * wE ≤ eBase2)
    (hdim1 : expTopIdx wE wM bits numWin nE1 ≤ dim) (hdim : eBase2 + nE2 * wE ≤ dim) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim
        (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2))
        * f_to_vec dim f
      = f_to_vec dim (Gate.applyNat
          (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2) f) :=
  uc_eval_toUCom_acts_on_basis dim _
    (twoBaseWindowedExpGateAsym_wellTyped wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv eBase2 dim
      hwEM hb1 hbits hswap hdim1 hdim) f

/-- **★★ CANONICAL asymmetric two-base selected-coset `uc_eval` semantic theorem.** -/
theorem twoBaseWindowedExpGateAsym_uc_eval_canonical
    (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv y e1 e2 N x eBase2 : Nat)
    (hwE : 0 < wE) (hwM : 0 < wM) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2) (hnE12 : nE2 ≤ nE1)
    (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hy : y < 2 ^ bits) (he1 : e1 < (2 ^ wE) ^ nE1) (he2 : e2 < (2 ^ wE) ^ nE2)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x)
    (hnowrap1 : g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) :
    uc_eval (Gate.toUCom (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
        (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2))
        * f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
            (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 y e1 e2 eBase2)
      = f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
          (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2
            (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) e1 e2 eBase2) := by
  have hwEM : 0 < wE + wM := by omega
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have heDef : eBaseDefault wE wM bits numWin = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM := by
    unfold eBaseDefault; rw [hspan]
  have heTop1 : expTopIdx wE wM bits numWin nE1 = eBaseDefault wE wM bits numWin + nE1 * wE := by
    unfold expTopIdx; rw [heDef]
  have heTop2 : expTopIdx wE wM bits numWin nE2 = eBaseDefault wE wM bits numWin + nE2 * wE := by
    unfold expTopIdx; rw [heDef]
  have hnEwEle : nE2 * wE ≤ nE1 * wE := Nat.mul_le_mul hnE12 (le_refl wE)
  have hdisj : eBaseDefault wE wM bits numWin + nE2 * wE ≤ eBase2 := by rw [heTop1] at heB2; omega
  -- discharge the canonical-input hypotheses from the `twoBaseExpInputOfAsym` def
  have hbelow : ∀ p, p < expTopIdx wE wM bits numWin nE1 →
      twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 y e1 e2 eBase2 p
        = expMulInputOf cuccaroAdder wE wM bits numWin nE1 y e1 p := by
    intro p hp; unfold twoBaseExpInputOfAsym; rw [if_pos hp]
  have he2h : ∀ i, i < nE2 * wE →
      twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 y e1 e2 eBase2 (eBase2 + i)
        = expMulInputOf cuccaroAdder wE wM bits numWin nE2 y e2
            (eBaseDefault wE wM bits numWin + i) := by
    intro i hi; unfold twoBaseExpInputOfAsym
    rw [if_neg (by rw [heTop1]; omega), if_pos (by omega)]; congr 1; omega
  have hgap : ∀ p, expTopIdx wE wM bits numWin nE1 ≤ p → p < eBase2 →
      twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 y e1 e2 eBase2 p = false := by
    intro p h1 h2; unfold twoBaseExpInputOfAsym; rw [if_neg (by omega), if_neg (by omega)]
  have hpt := (windowedExpInPlaceQ_twoBaseAsym_cuccaro wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
    y e1 e2 N x eBase2 hwE hwM hnE1 hnE2 hnE12 hbits hb1 hy he1 he2 hg hyi hcoset hnowrap1 hnowrap2
    heB2 (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 y e1 e2 eBase2) hbelow he2h hgap).1
  have hlift := twoBaseWindowedExpGateAsym_uc_eval wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
    eBase2 (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2) hwEM hb1 hbits hdisj
    (by rw [heTop1]; unfold twoBaseExpDimAsym; omega) (by unfold twoBaseExpDimAsym; omega)
    (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 y e1 e2 eBase2)
  rw [hlift]
  exact FormalRV.SQIRPort.f_to_vec_congr _ _ _ hpt

/-- **★★ ASYMMETRIC superposition lift over the two exponent registers.** -/
theorem twoBaseWindowedExpGateAsym_on_superposition
    (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv y N x eBase2 : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2) (hnE12 : nE2 ≤ nE1)
    (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits) (hy : y < 2 ^ bits)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2)
    (hnowrap1 : ∀ e1, e1 < (2 ^ wE) ^ nE1 → g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : ∀ e1 e2, e1 < (2 ^ wE) ^ nE1 → e2 < (2 ^ wE) ^ nE2 →
      y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits) :
    uc_eval (Gate.toUCom (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
        (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2))
      * (∑ e1 ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ nE2),
          c e1 e2 • f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
            (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 y e1 e2 eBase2))
      = ∑ e1 ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ nE2),
          c e1 e2 • f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
            (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2
              (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) e1 e2 eBase2) := by
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro e1 he1
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro e2 he2
  rw [Finset.mem_range] at he1 he2
  rw [Matrix.mul_smul]
  congr 1
  exact twoBaseWindowedExpGateAsym_uc_eval_canonical wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
    y e1 e2 N x eBase2 hwE hwM hnE1 hnE2 hnE12 hbits hb1 hy he1 he2 hg hyi hcoset
    (hnowrap1 e1 he1) (hnowrap2 e1 e2 he1 he2) heB2

#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGateAsym_wellTyped
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGateAsym_uc_eval_canonical
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGateAsym_on_superposition

end FormalRV.Shor.WindowedCircuit
