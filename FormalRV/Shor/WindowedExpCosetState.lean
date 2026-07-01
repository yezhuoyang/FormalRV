/-
  FormalRV.Shor.WindowedCircuit — WindowedExpCosetState: lift the two-base selected-coset `uc_eval` theorem
  from a FIXED accumulator `y` to a reusable COSET-ACCUMULATOR superposition (sum over `e₁`, `e₂`, and the
  accumulator representatives `y`).

  Inner engine: `twoBaseWindowedExpGate_on_superposition` (the exponent-register linearity lift) — this file
  adds ONLY the accumulator sum by `Matrix.mul_sum` linearity, and carries the coset structure
  (`IsCosetRep bits N y (repTarget y)` in, induced `IsCosetRep bits N finalY (g^e₁·y_inv^e₂·(repTarget y))`).

  HONEST SCOPE: this is the EXACT-IDEAL bridge — it holds only under the explicit off-wrap hypotheses on the
  ENTIRE represented support (`∀ e₁ e₂ y`, `g^e₁·y < 2^bits` and `y_inv^e₂·(g^e₁·y % 2^bits) < 2^bits`).  It is
  NOT the GE2021 coset/runway APPROXIMATE-permutation bound (see the deviation plan in
  `Audit/GidneyEkera2021/EHSelectedCosetStatePrep.lean`).  No sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpUcEval
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open scoped BigOperators
open FormalRV.Framework (Gate uc_eval f_to_vec)
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCoset (IsCosetRep cosetRep_of_modProduct)

/-- **Induced coset representative (standalone arithmetic).**  If `y` coset-represents `x` (mod `N`) then the
    two-base final value `finalY = (y_inv^e₂ · (g^e₁·y % 2^bits)) % 2^bits` coset-represents
    `g^e₁·y_inv^e₂·x`, under the two off-wrap hypotheses.  Extracted from
    `windowedExpInPlaceQ_twoBase_cuccaro`'s coset step — depends on NO circuit state. -/
theorem twoBase_finalY_isCosetRep (bits N g y_inv y e1 e2 x : Nat)
    (hcoset : IsCosetRep bits N y x)
    (hnowrap1 : g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits) :
    IsCosetRep bits N (y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits)
      (g ^ e1 * y_inv ^ e2 * x) := by
  have hV1lt : g ^ e1 * y % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (by positivity)
  have hV1cr : IsCosetRep bits N (g ^ e1 * y % 2 ^ bits) (g ^ e1 * x) := by
    refine ⟨?_, hV1lt⟩
    rw [Nat.mod_eq_of_lt hnowrap1, Nat.mul_mod (g ^ e1) y N, hcoset.1, ← Nat.mul_mod]
  have hfin := cosetRep_of_modProduct bits N (y_inv ^ e2) (g ^ e1 * y % 2 ^ bits) hnowrap2
  refine ⟨?_, hfin.2⟩
  rw [Nat.mod_eq_of_lt hnowrap2, Nat.mul_mod (y_inv ^ e2) (g ^ e1 * y % 2 ^ bits) N, hV1cr.1, ← Nat.mul_mod]
  congr 1; ring

/-- **Coset-accumulator superposition state.**  `∑_{y} ∑_{e₁} ∑_{e₂} c e₁ e₂ y · |twoBaseExpInputOf (yval e₁ e₂ y) e₁ e₂⟩`
    over the accumulator range `[0, 2^bits)` and both exponent registers.  The `yval` slot selects the
    accumulator value per term: the identity `fun _ _ y => y` for the input, the two-base final value for the
    output. -/
noncomputable def twoBaseWindowedExpCosetState (wE wM bits numWin numExpWin eBase2 : Nat)
    (c : ℕ → ℕ → ℕ → ℂ) (yval : ℕ → ℕ → ℕ → ℕ) :
    Matrix (Fin (2 ^ twoBaseExpDim wE wM bits numWin numExpWin eBase2)) (Fin 1) ℂ :=
  ∑ y ∈ Finset.range (2 ^ bits),
    ∑ e1 ∈ Finset.range ((2 ^ wE) ^ numExpWin), ∑ e2 ∈ Finset.range ((2 ^ wE) ^ numExpWin),
      c e1 e2 y • f_to_vec (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
        (twoBaseExpInputOf wE wM bits numWin numExpWin (yval e1 e2 y) e1 e2 eBase2)

/-- **★★ COSET-ACCUMULATOR state lift.**  The unitary of the ACTUAL composed selected-coset gate maps the
    input coset-accumulator superposition (accumulator `y`) to the output superposition with accumulator
    `finalY(e₁,e₂,y) = (y_inv^e₂ · (g^e₁·y % 2^bits)) % 2^bits`.  Reuses the exponent-register engine
    `twoBaseWindowedExpGate_on_superposition` per accumulator value; adds only the accumulator sum by
    `Matrix.mul_sum`.  EXACT-IDEAL: needs off-wrap on the whole represented support. -/
theorem twoBaseWindowedExpGate_on_cosetState
    (wE wM bits numWin numExpWin g ginv y_inv y_inv_inv N eBase2 : Nat)
    (c : ℕ → ℕ → ℕ → ℂ) (repTarget : ℕ → ℕ)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (heB2 : expTopIdx wE wM bits numWin numExpWin + 1 ≤ eBase2)
    (hcoset : ∀ y, y < 2 ^ bits → IsCosetRep bits N y (repTarget y))
    (hnowrap1 : ∀ e1 y, e1 < (2 ^ wE) ^ numExpWin → y < 2 ^ bits → g ^ e1 * y < 2 ^ bits)
    (hnowrap2 : ∀ e1 e2 y, e1 < (2 ^ wE) ^ numExpWin → e2 < (2 ^ wE) ^ numExpWin → y < 2 ^ bits →
      y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) < 2 ^ bits) :
    uc_eval (Gate.toUCom (twoBaseExpDim wE wM bits numWin numExpWin eBase2)
        (twoBaseWindowedExpGate wE wM bits numWin g ginv y_inv y_inv_inv numExpWin eBase2))
      * twoBaseWindowedExpCosetState wE wM bits numWin numExpWin eBase2 c (fun _ _ y => y)
      = twoBaseWindowedExpCosetState wE wM bits numWin numExpWin eBase2 c
          (fun e1 e2 y => y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) := by
  unfold twoBaseWindowedExpCosetState
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mem_range] at hy
  exact twoBaseWindowedExpGate_on_superposition wE wM bits numWin numExpWin g ginv y_inv y_inv_inv
    y N (repTarget y) eBase2 (fun e1 e2 => c e1 e2 y) hwM hbits hb1 hy hg hyi (hcoset y hy) heB2
    (fun e1 he1 => hnowrap1 e1 y he1 hy)
    (fun e1 e2 he1 he2 => hnowrap2 e1 e2 y he1 he2 hy)

#verify_clean FormalRV.Shor.WindowedCircuit.twoBase_finalY_isCosetRep
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseWindowedExpGate_on_cosetState

end FormalRV.Shor.WindowedCircuit
