/-
  FormalRV.Shor.WindowedCircuit — WindowedExpUcEval: the CANONICAL `uc_eval` semantic theorem for the two-base
  selected-coset gate, and the START of the linearity/superposition lift.

  Composes the FULL pointwise basis equality (`windowedExpInPlaceQ_twoBase_cuccaro`, WindowedExpTwoBase) with
  the `uc_eval` lift of the ACTUAL composed gate (`twoBaseWindowedExpGate_uc_eval`, WindowedExpWellTyped) via
  `f_to_vec_congr`, giving the canonical statement
    `uc_eval (toUCom dim twoBaseGate) * f_to_vec dim (twoBaseExpInputOf y …) = f_to_vec dim (twoBaseExpInputOf finalY …)`
  about the syntactic `Gate.seq (windowedExpInPlaceQ …) (windowedExpInPlaceQAt …)` — no abstract oracle.

  Reuse-only.  No sorry / new axioms / native_decide.  `uc_eval` basis + finite-superposition level only —
  NOT semi-classical QFT scheduling/recycling, coset/runway deviation-to-probability, or resource weld.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpTwoBase
import FormalRV.Arithmetic.Windowed.WindowedExpWellTyped
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open scoped BigOperators
open FormalRV.Framework (Gate uc_eval f_to_vec)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCoset (IsCosetRep)

/-- The two-base composed gate, as a single syntactic object. -/
noncomputable def twoBaseWindowedExpGate (wE wM bits numWin g ginv y_inv y_inv_inv nE eBase2 : Nat) : Gate :=
  Gate.seq (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv nE)
    (windowedExpInPlaceQAt wE wM bits numWin y_inv y_inv_inv nE eBase2)

/-- **★★ CANONICAL two-base selected-coset `uc_eval` semantic theorem.**  The unitary of the ACTUAL composed
    gate `Gate.seq (windowedExpInPlaceQ … g) (windowedExpInPlaceQAt … y_inv)` maps the canonical clean input
    `twoBaseExpInputOf … y e₁ e₂` to the canonical output `twoBaseExpInputOf … finalY e₁ e₂` (with
    `finalY = (y_inv^e₂ · (g^e₁·y % 2^bits)) % 2^bits`) as full state vectors — combining the FULL pointwise
    basis equality with the `uc_eval` lift.  This is the `uc_eval` semantic weld for a single basis exponent
    pair `(e₁, e₂)`; the linearity lift below sums it over the exponent registers. -/
theorem twoBaseWindowedExpGate_uc_eval_canonical
    (wE wM bits numWin numExpWin g ginv y_inv y_inv_inv y e1 e2 N x eBase2 : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hy : y < 2 ^ bits) (he1 : e1 < (2 ^ wE) ^ numExpWin) (he2 : e2 < (2 ^ wE) ^ numExpWin)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x)
    (hnowrap1 : g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits)
    (heB2 : expTopIdx wE wM bits numWin numExpWin + 1 ≤ eBase2) :
    uc_eval (Gate.toUCom (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
        (twoBaseWindowedExpGate wE wM bits numWin g ginv y_inv y_inv_inv numExpWin eBase2))
        * f_to_vec (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
            (twoBaseExpInputOf wE wM bits numWin numExpWin y e1 e2 eBase2)
      = f_to_vec (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
          (twoBaseExpInputOf wE wM bits numWin numExpWin
            (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) e1 e2 eBase2) := by
  have hwEM : 0 < wE + wM := by omega
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have heTop : expTopIdx wE wM bits numWin numExpWin
      = eBaseDefault wE wM bits numWin + numExpWin * wE := by
    unfold expTopIdx eBaseDefault; omega
  -- discharge the canonical-input hypotheses of the pointwise theorem from the `twoBaseExpInputOf` def
  have hbelow : ∀ p, p < expTopIdx wE wM bits numWin numExpWin + 1 →
      twoBaseExpInputOf wE wM bits numWin numExpWin y e1 e2 eBase2 p
        = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e1 p := by
    intro p hp; unfold twoBaseExpInputOf; rw [if_pos hp]
  have he2h : ∀ i, i < numExpWin * wE →
      twoBaseExpInputOf wE wM bits numWin numExpWin y e1 e2 eBase2 (eBase2 + i)
        = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e2
            (eBaseDefault wE wM bits numWin + i) := by
    intro i hi; unfold twoBaseExpInputOf
    rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  have hgap : ∀ p, expTopIdx wE wM bits numWin numExpWin + 1 ≤ p → p < eBase2 →
      twoBaseExpInputOf wE wM bits numWin numExpWin y e1 e2 eBase2 p = false := by
    intro p h1 h2; unfold twoBaseExpInputOf; rw [if_neg (by omega), if_neg (by omega)]
  have hpt := (windowedExpInPlaceQ_twoBase_cuccaro wE wM bits numWin numExpWin g ginv y_inv y_inv_inv
    y e1 e2 N x eBase2 hwM hbits hb1 hy he1 he2 hg hyi hcoset hnowrap1 hnowrap2 heB2
    (twoBaseExpInputOf wE wM bits numWin numExpWin y e1 e2 eBase2) hbelow he2h hgap).1
  have hlift := twoBaseWindowedExpGate_uc_eval wE wM bits numWin numExpWin g ginv y_inv y_inv_inv eBase2
    (twoBaseExpDim wE wM bits numWin numExpWin eBase2) hwEM hb1 hbits (by omega)
    (by unfold twoBaseExpDim; omega) (twoBaseExpInputOf wE wM bits numWin numExpWin y e1 e2 eBase2)
  unfold twoBaseWindowedExpGate
  rw [hlift]
  exact FormalRV.SQIRPort.f_to_vec_congr _ _ _ hpt

/-- **★★ LINEARITY LIFT — two-base selected-coset `uc_eval` over the exponent registers.**  The unitary of
    the ACTUAL composed gate, applied to a finite superposition
    `∑_{e₁,e₂} c e₁ e₂ • |twoBaseExpInputOf y e₁ e₂⟩` over the two exponent registers (fixed clean coset
    accumulator `y`), produces the term-by-term output superposition
    `∑_{e₁,e₂} c e₁ e₂ • |twoBaseExpInputOf finalY(e₁,e₂) e₁ e₂⟩`, where
    `finalY(e₁,e₂) = (y_inv^e₂ · (g^e₁·y % 2^bits)) % 2^bits`.  Pure `Matrix.mul_sum`/`Matrix.mul_smul`
    linearity over the per-pair canonical basis theorem — following
    `twoRegWindowedModexpLadder_on_fullMulInputState`.  No abstract oracle. -/
theorem twoBaseWindowedExpGate_on_superposition
    (wE wM bits numWin numExpWin g ginv y_inv y_inv_inv y N x eBase2 : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hy : y < 2 ^ bits)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x)
    (heB2 : expTopIdx wE wM bits numWin numExpWin + 1 ≤ eBase2)
    (hnowrap1 : ∀ e1, e1 < (2 ^ wE) ^ numExpWin → g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : ∀ e1 e2, e1 < (2 ^ wE) ^ numExpWin → e2 < (2 ^ wE) ^ numExpWin →
      y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits) :
    uc_eval (Gate.toUCom (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
        (twoBaseWindowedExpGate wE wM bits numWin g ginv y_inv y_inv_inv numExpWin eBase2))
      * (∑ e1 ∈ Finset.range ((2 ^ wE) ^ numExpWin), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e1 e2 • f_to_vec (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
            (twoBaseExpInputOf wE wM bits numWin numExpWin y e1 e2 eBase2))
      = ∑ e1 ∈ Finset.range ((2 ^ wE) ^ numExpWin), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e1 e2 • f_to_vec (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
            (twoBaseExpInputOf wE wM bits numWin numExpWin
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
  exact twoBaseWindowedExpGate_uc_eval_canonical wE wM bits numWin numExpWin g ginv y_inv y_inv_inv
    y e1 e2 N x eBase2 hwM hbits hb1 hy he1 he2 hg hyi hcoset (hnowrap1 e1 he1)
    (hnowrap2 e1 e2 he1 he2) heB2

#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGate_uc_eval_canonical
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGate_on_superposition

end FormalRV.Shor.WindowedCircuit
