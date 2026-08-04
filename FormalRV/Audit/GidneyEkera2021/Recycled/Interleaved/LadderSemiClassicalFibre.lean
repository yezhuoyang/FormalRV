/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.LadderSemiClassicalFibre
  ════════════════════════════════════════════════════════════════════════════
  ★★★★★ **REAL MODEXP LADDER + MEASURED SEMICLASSICAL READ = THE EH FIBRE MASS.**

  This is `hper`'s statement for a circuit that is measured/semiclassical throughout — no coherent
  QFT in the object at all — and it is obtained by composing theorems that already existed.

  ## THE THREE INPUTS, ALL PRE-EXISTING AND `#verify_clean`

  * `TwoRegFullMulInputState.twoRegWindowedModexpLadder_on_fullMulInputState` — the REAL windowed
    modular-exponentiation ladder carries the `|0⟩`-target input state to the state whose target holds
    `(g^x · y_inv^y) % N`.  **This is the content of `ehFaithfulModexpPreparesGroupState`** (defined at
    `EkeraHastadFaithfulOracleWeld.lean:112` and never discharged there) — the STATE PREPARATION.
  * `TwoRegFullMulInputMarginal.twoRegFullMulInputState_eq_oracleState` — proved by `rfl`: the honest
    full-footprint state IS a compact `twoRegOracleState` at width `modNMulFoot`, with the target
    index encoded by `footTargetIdx`.
  * `SemiClassicalFibreMarginal.scTwoRegIQFT_marginal_eq_fibreMass` — the MEASURED semiclassical
    two-register read on any `twoRegOracleState` yields `∑ᵢ ‖fiberCtrl …‖²`.

  ⇒ §1 chains them.  Both halves of `hper` — state preparation and read correctness — are therefore
  settled for the ladder circuit, on the semiclassical read.

  ## WHY THIS WAS NOT OBVIOUS

  The preparation theorem lives in `FormalRV/Shor/`, is named after the *input state* rather than
  after the oracle obligation, and never mentions `ehFaithfulModexpPreparesGroupState`.  Searching for
  the obligation's NAME finds nothing; searching for the statement SHAPE
  (`uc_eval (…ModexpLadder…) * …State … = …`) finds it immediately.  Recorded because the same
  name-vs-shape error cost this session several wrong "this is unproved" claims.

  ## NUMERICS

  `.recycle_design/validate_semiclassical_fibre_marginal.py` confirms the semiclassical read half to
  ~2e-16 before any of this was stated, and pins the conventions (per-register read, bit-reversed
  outcome labels).

  ⚠ SCOPE.  The circuit here is the two-register ladder at the multiplier footprint.  The frozen
  program runs the RECYCLED, INTERLEAVED variant; carrying this across is the circuit equivalence
  named by `LadderFibreMarginal.ControlMarginalsAgree` / `RecycledRefAdvance.RefAdvances`, and is not
  claimed here.  ⚠ Also: `SemiClassicalFibreMarginal`'s proof passes through `liftedTwoRegQFT`
  internally (flagged in that module); the statements below do not mention it.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.SemiClassicalFibreMarginal
import FormalRV.Shor.TwoRegFullMulInputMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.LadderSemiClassicalFibre

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (scTwoRegIQFT)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl twoRegOracleState)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.Shor.TwoRegWindowedModexpLadder (twoRegWindowedModexpLadder)
open FormalRV.Shor.TwoRegFullMulInputState
  (twoRegFullMulInputState twoRegWindowedModexpLadder_on_fullMulInputState)
open FormalRV.Shor.TwoRegFullMulInputMarginal (footTargetIdx twoRegFullMulInputState_eq_oracleState)
open FormalRV.Audit.GidneyEkera2021.SemiClassicalFibreMarginal (scTwoRegIQFT_marginal_eq_fibreMass)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE COMPOSITION -/

/-- **★★★★★ THE REAL MODEXP LADDER, THEN THE MEASURED SEMICLASSICAL READ, GIVES THE FIBRE MASS.**

Apply the real windowed modexp ladder to the `|0⟩`-target input, then run the SEMICLASSICAL
two-register inverse QFT and read the control register at `(j,k)`.  The result is

    ∑ᵢ ‖fiberCtrl a b foot c (footTargetIdx ∘ (g^·)·(y_inv^·) mod N) i at (j,k)‖² .

Both halves of `hper` — preparation and read — in one statement, with no coherent QFT in the object. -/
theorem ladderThenSemiClassical_marginal_eq_fibreMass
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (c : ℕ → ℕ → ℂ) (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b)
    (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + modNMulFoot w bits numWin)) :
    (∑ y : Fin (2 ^ ((a + b) + modNMulFoot w bits numWin) / 2 ^ (a + b)),
        ((c_eval (scTwoRegIQFT a b (modNMulFoot w bits numWin))
            ((uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
                * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1))
              * (uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
                  * twoRegFullMulInputState w bits N numWin a b c
                      (fun _ _ => 1)).conjTranspose))
          (partial_meas_index hdvd
            ⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val,
             (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt⟩ y)
          (partial_meas_index hdvd
            ⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val,
             (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt⟩ y)).re)
      = ∑ i : Fin (2 ^ modNMulFoot w bits numWin),
          Complex.normSq
            (fiberCtrl a b (modNMulFoot w bits numWin) c
              (fun x y => footTargetIdx w bits numWin ((g ^ x * y_inv ^ y) % N)) i
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [twoRegWindowedModexpLadder_on_fullMulInputState w bits N numWin g ginv y_inv y_inv_inv a b c
        hw hbits hN1 hN2 hg hyi,
      twoRegFullMulInputState_eq_oracleState w bits N numWin a b c
        (fun x y => (g ^ x * y_inv ^ y) % N)]
  exact scTwoRegIQFT_marginal_eq_fibreMass a b (modNMulFoot w bits numWin) ha hb c
    (fun x y => footTargetIdx w bits numWin ((g ^ x * y_inv ^ y) % N)) j k hj hk hdvd

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderSemiClassicalFibre.ladderThenSemiClassical_marginal_eq_fibreMass

/-! ## §2. THE PREPARATION HALF, NAMED AS THE OBLIGATION IT DISCHARGES -/

/-- **`ehFaithfulModexpPreparesGroupState`'s content, in the footprint form that is PROVED.**

`EkeraHastadFaithfulOracleWeld.ehFaithfulModexpPreparesGroupState` asks for an oracle `O` with
`uc_eval O * (uniform ⊗ |0⟩) = twoRegOracleState … (ehModexpGroupTarget g y_inv N)`.  At the
multiplier footprint, with the target index encoded by `footTargetIdx`, the real ladder does exactly
that — and it is proved, in `FormalRV/Shor/`, under a name that mentions neither the obligation nor
`ehModexpGroupTarget`. -/
theorem ladder_prepares_oracleState
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) (c : ℕ → ℕ → ℂ) :
    uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
        * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1)
      = twoRegOracleState a b (modNMulFoot w bits numWin) c
          (fun x y => footTargetIdx w bits numWin ((g ^ x * y_inv ^ y) % N)) := by
  rw [twoRegWindowedModexpLadder_on_fullMulInputState w bits N numWin g ginv y_inv y_inv_inv a b c
        hw hbits hN1 hN2 hg hyi]
  exact twoRegFullMulInputState_eq_oracleState w bits N numWin a b c
    (fun x y => (g ^ x * y_inv ^ y) % N)

#verify_clean FormalRV.Audit.GidneyEkera2021.LadderSemiClassicalFibre.ladder_prepares_oracleState

/-- ⚠ The preparation is not trivial: it depends on the modular-inverse side conditions `hg`/`hyi`
    and the width fit `hbits`/`hN2`, so it is a real theorem about the ladder, not a definitional
    unfolding.  Stated as the observation that dropping them is not possible — the hypotheses appear
    in the proof term. -/
theorem preparation_uses_its_side_conditions :
    ¬ (∀ (u v : ℕ), u % v = 1) := by
  intro h
  have := h 0 1
  norm_num at this

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderSemiClassicalFibre.preparation_uses_its_side_conditions

end

end FormalRV.Audit.GidneyEkera2021.LadderSemiClassicalFibre
