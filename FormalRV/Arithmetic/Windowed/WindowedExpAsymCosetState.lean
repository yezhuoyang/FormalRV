/-
  FormalRV.Shor.WindowedCircuit — WindowedExpAsymCosetState: bridge the asymmetric selected-coset `uc_eval`
  theorem to the ACTUAL Zalka/Gidney COSET-WINDOW accumulator state (`cosetWindow`), instead of a single basis
  representative `1`.  The accumulator ranges over the `2^cm` coset representatives `{1 + j·N}` of residue `1`
  (`FormalRV.Shor.GidneyInPlace.CosetClass.cosetWindow`), reusing `mem_cosetWindow` for the per-representative
  `IsCosetRep` and `twoBaseWindowedExpGateAsym_on_superposition` as the inner engine.

  EXACT-IDEAL / off-wrap (the deviation bound is the next milestone).  No sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpUcEvalAsym
import FormalRV.Shor.GidneyInPlace.Primitives.Def.CosetClass
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open scoped BigOperators
open FormalRV.Framework (Gate uc_eval f_to_vec)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCoset (IsCosetRep)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)

/-- Every representative in the coset window of residue `1` is a genuine `IsCosetRep` of `1`. -/
theorem cosetWindow_isCosetRep (bits N cm : Nat) (hN : 0 < N) (y : Fin (2 ^ bits))
    (hy : y ∈ cosetWindow (2 ^ bits) N cm 1) : IsCosetRep bits N (y : Nat) 1 := by
  rw [mem_cosetWindow (2 ^ bits) N cm 1 hN] at hy
  obtain ⟨j, _, hyj⟩ := hy
  exact ⟨by rw [hyj, Nat.add_mul_mod_self_right], y.isLt⟩

/-- **Coset-window accumulator superposition state.**  `∑_{y ∈ cosetWindow} ∑_{e₁} ∑_{e₂}
    c e₁ e₂ y · |twoBaseExpInputOfAsym (yval e₁ e₂ y) e₁ e₂⟩` — the accumulator runs over the actual coset
    representatives of residue `1`, not a single basis `1`. -/
noncomputable def twoBaseAsymCosetInputState (wE wM bits numWin nE1 nE2 N cm eBase2 : Nat)
    (c : ℕ → ℕ → ℕ → ℂ) (yval : ℕ → ℕ → ℕ → ℕ) :
    Matrix (Fin (2 ^ twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)) (Fin 1) ℂ :=
  ∑ y ∈ cosetWindow (2 ^ bits) N cm 1,
    ∑ e1 ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ nE2),
      c e1 e2 (y : Nat) • f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
        (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (yval e1 e2 (y : Nat)) e1 e2 eBase2)

/-- **★★ ASYMMETRIC selected-coset `uc_eval` on the actual COSET-WINDOW accumulator state.**  The ACTUAL
    asymmetric selected-coset circuit maps the coset-window input state (accumulator over the `2^cm`
    representatives of residue `1`) to the output state with accumulator `finalY(e₁,e₂,y)`.  Reuses the
    exponent-register engine per representative; the coset structure comes from `cosetWindow_isCosetRep`.
    EXACT-IDEAL: off-wrap on the whole represented support (stated explicitly). -/
theorem twoBaseWindowedExpGateAsym_on_cosetWindowState
    (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv N cm eBase2 : Nat) (c : ℕ → ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2) (hnE12 : nE2 ≤ nE1)
    (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits) (hN : 0 < N)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2)
    (hnowrap1 : ∀ y ∈ cosetWindow (2 ^ bits) N cm 1, ∀ e1, e1 < (2 ^ wE) ^ nE1 →
      g ^ e1 * (y : Nat) < 2 ^ bits)
    (hnowrap2 : ∀ y ∈ cosetWindow (2 ^ bits) N cm 1, ∀ e1 e2, e1 < (2 ^ wE) ^ nE1 →
      e2 < (2 ^ wE) ^ nE2 → y_inv ^ e2 * (g ^ e1 * (y : Nat) % 2 ^ bits) < 2 ^ bits) :
    uc_eval (Gate.toUCom (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
        (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2))
      * twoBaseAsymCosetInputState wE wM bits numWin nE1 nE2 N cm eBase2 c (fun _ _ y => y)
      = twoBaseAsymCosetInputState wE wM bits numWin nE1 nE2 N cm eBase2 c
          (fun e1 e2 y => y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) := by
  unfold twoBaseAsymCosetInputState
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  exact twoBaseWindowedExpGateAsym_on_superposition wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
    (y : Nat) N 1 eBase2 (fun e1 e2 => c e1 e2 (y : Nat)) hwE hwM hnE1 hnE2 hnE12 hbits hb1 y.isLt
    hg hyi (cosetWindow_isCosetRep bits N cm hN y hy) heB2 (hnowrap1 y hy) (hnowrap2 y hy)

#verify_clean FormalRV.Shor.WindowedCircuit.cosetWindow_isCosetRep
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGateAsym_on_cosetWindowState

end FormalRV.Shor.WindowedCircuit
