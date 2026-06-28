/-
  FormalRV.Audit.GidneyEkera2021.ExpWindowModNRound — a COMPOSABLE, STATE-LEVEL, SCRATCH-CLEAN exact mod-N
  in-place round whose multiplier is the EH exponent-window value `g_k^(window wE e k)`.

  AUDIT CONTEXT (a674e72).  `ExpWindowPassModN.expWindowPassModNOfSafe_decode` is a one-pass DECODE theorem,
  NOT composable: it leaves `divModNAt` quotient scratch populated and does not return the register to a
  clean oracle shape, so folding it would be a semantic cheat.  The correct composable object is the clean
  in-place round template `WindowedModNInPlace.windowedModNMulInPlace_correct`
  (`ModNMulReady → ModNMulReady`, `y ← (a·y) % N`, ALL scratch clean — accumulator / addend / carry-in /
  comparison-flag), via `modN-multiply ; accYSwap ; inverse modN-multiply`.

  THIS FILE reuses that template (NO new step/fold/swap proofs) with the multiplier instantiated to the EH
  per-window value `g_k^(window wE e k) % N`, yielding a composable scratch-clean round whose value is the
  EH selected multiplier `(g_k^(window wE e k) · y) % N`.  Contract reused: `ModNMulReady` (already the clean
  composable mod-N state shape; no quotient garbage).

  HONEST SCOPE — selection is CLASSICAL (fixed exponent `e`), not register-read.  The multiplier here is the
  CLASSICAL CONSTANT `g_k^(window wE e k) % N` (a fixed number for a given `e`); the round does NOT read the
  exponent register in superposition.  The QPE/EH oracle needs the multiplier SELECTED by the exponent
  register via the combined lookup address (`window wM y j + 2^wM · window wE e k`).  Making
  `windowedModNMulInPlace` exponent-register-selected is ROUTE A: a mod-N analogue of
  `WindowedExpInPlaceQ.expStepInvT_step` with two-argument (combined) addresses (~500 lines; the mod-2^bits
  selected round `expWindowInPlace_correct` and its fold `windowedExpInPlaceQ_correct` already exist for the
  COSET arithmetic GE2021 actually uses).  Not built here.

  Kernel-clean: no sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedModNInPlace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.ExpWindowModNRound

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (ModNMulReady windowedModNMulInPlace windowedModNMulInPlace_correct)
open FormalRV.Shor.WindowedArith (window)

/-- **★ Composable, scratch-clean exact mod-N round at the EH exponent-window value (classical selection).**
    For a fixed exponent `e`, the clean in-place round `windowedModNMulInPlace` with multiplier
    `g_k^(window wE e k) % N` maps the clean state `ModNMulReady … y` (`y < N`, all scratch clean) to the
    clean state `ModNMulReady … ((g_k^(window wE e k) · y) % N)` — STATE-LEVEL and SCRATCH-CLEAN, hence
    composable (no quotient garbage).  Reuses `windowedModNMulInPlace_correct`; the value is rewritten by
    `Nat.mod_mul_mod` (`(c % N · y) % N = (c · y) % N`).

    Selection is CLASSICAL (the multiplier is the constant `g_k^(window wE e k) % N`), not exponent-register
    read — see the file header (route A for the register-selected/superposition version). -/
theorem expWindowModNRound_ehValue_correct
    (w bits numWin N g_k wE e k cinv y : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hy : y < N) (hcinv : cinv < N) (hinv : g_k ^ window wE e k % N * cinv % N = 1)
    (f : Nat → Bool) (hf : ModNMulReady w bits numWin y f) :
    ModNMulReady w bits numWin ((g_k ^ window wE e k * y) % N)
      (Gate.applyNat
        (windowedModNMulInPlace w bits (g_k ^ window wE e k % N) cinv N numWin) f) := by
  have h := windowedModNMulInPlace_correct w bits (g_k ^ window wE e k % N) cinv N numWin y
    hw hbits hN_pos hN2 hy hcinv hinv f hf
  rwa [Nat.mod_mul_mod] at h

#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowModNRound.expWindowModNRound_ehValue_correct

end FormalRV.Audit.GidneyEkera2021.ExpWindowModNRound
