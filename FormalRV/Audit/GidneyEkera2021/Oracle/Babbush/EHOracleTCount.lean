/-
  FormalRV.Audit.GidneyEkera2021.EHOracleTCount
  ════════════════════════════════════════════════════════════════════════════
  SAME-OBJECT T / Toffoli count on the LITERAL Ekerå–Håstad two-base modexp oracle
  `ehTwoBaseWindowedInPlaceReducedFoldAtMul` — the exact `Gate` the from-|0…0⟩ success
  capstone uses (`EHMulConcreteCapstone.lean:136`).

  Counted with the SHARED API (`Gate.tcount`, `FormalRV.Shor.WindowedCircuit.toffoliCount = tcount/7`) by
  composition of the existing leaf counts (`tcount_lookupAddAtOf`, `tcount_copyWindowAt`, `tcount_accYSwap`,
  `tcount_cuccaro_n_bit_adder_full`) and `tcount_foldl_seq_const` fold induction — no private paper-local
  counter, no `WindowedCostModel.toffoliCount` (the ℚ paper formula), no compiled-evaluator bypass, no
  bare-numeral shortcut.  The count is proven equal to actual gates by `List.range` fold induction.

  The single fresh obstacle (there was no `Gate.tcount` on `expWindowPassOfAtMul`/`expWindowStepOfAtMul` at
  the mul-window instance) is closed bottom-up: step → pass → in-place → fold → two-base.

  HEADLINE `ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount`:
    Gate.tcount (oracle) = (nY+nX) · 2 · mulNumWin bits wMmax · (28·(wEmax+wMmax)·2^(wEmax+wMmax) + 14·bits)
  — `(nY+nX)` exponent windows, each 2 modular-multiply passes (forward + inverse) of `mulNumWin` mul-windows,
  each mul-window a lookup-add = 2 QROM reads (`14·(wEmax+wMmax)·2^(wEmax+wMmax)` T each) + one `14·bits`-T
  Cuccaro add; the address copies and the acc↔y swap are Toffoli-free.

  ⚠️ QUBIT/WIDTH HONESTY: a T/Toffoli count on the ORACLE `Gate` only — makes NO qubit claim.  The surrounding
  circuit runs at the COHERENT two-register-QFT width (`EHMulConcreteCapstone.lean:106-109`); the paper's
  `3n`-qubit figure is CONDITIONAL on the unformalized semi-classical / recycled QFT and is NOT claimed here.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Arithmetic.Windowed.WindowedModNInPlace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHOracleTCount

open FormalRV.Framework FormalRV.Framework.Gate
open FormalRV.BQAlgo (cuccaroAdder cuccaro_n_bit_adder_full tcount_cuccaro_n_bit_adder_full ulookup_address_idx)
open FormalRV.Shor.WindowedCircuit
  (copyWindowAt lookupAddAtOf tcount_lookupAddAtOf tcount_foldl_seq_const toffoliCount tcount_accYSwap)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint (expWindowStepOfAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulPass (expWindowPassOfAtMul ehWindowPassReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (ehWindowInPlaceReducedFoldAtMul ehWindowInPlaceReducedFoldAtMul_succ
   ehTwoBaseWindowedInPlaceReducedFoldAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin mulWidths)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths numWindows widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul)

/-! ### Leaf: the address copy is Toffoli-free (CX cascade). -/

/-- `copyWindowAt` is a CX cascade, so it has zero T-gates (mirror of `tcount_copyWindow`). -/
theorem tcount_copyWindowAt (w srcBase j aOff : Nat) :
    Gate.tcount (copyWindowAt w srcBase j aOff) = 0 := by
  rw [copyWindowAt,
      tcount_foldl_seq_const
        (fun i => Gate.CX (srcBase + j * w + i) (ulookup_address_idx (aOff + i))) 0 (fun _ => rfl)]
  simp [Gate.tcount]

/-! ### The fresh obstacle: the mul-window lookup-add STEP and PASS. -/

/-- **★ Fresh: per mul-window STEP T-count.**  The four `copyWindowAt` (multiplicand/exponent copy+uncopy)
    are Toffoli-free; the cost is exactly the `wEmax+wMmax`-address `lookupAddAtOf` = two
    `14·(wEmax+wMmax)·2^(wEmax+wMmax)`-T QROM reads + one `14·bits`-T Cuccaro add. -/
theorem tcount_expWindowStepOfAtMul (wEmax wMmax wk wMj : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff jOff : Nat) :
    Gate.tcount (expWindowStepOfAtMul cuccaroAdder wEmax wMmax wk wMj T bits q_start yBase eBase eOff jOff)
      = 28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits := by
  rw [expWindowStepOfAtMul]
  simp only [Gate.tcount, tcount_copyWindowAt, Nat.zero_add, Nat.add_zero]
  rw [tcount_lookupAddAtOf,
      show cuccaroAdder.circuit bits q_start = cuccaro_n_bit_adder_full bits q_start from rfl,
      tcount_cuccaro_n_bit_adder_full]
  ring

/-- **★ Fresh: per mul-window PASS T-count.**  `numWin` identical steps (tcount is table/width-independent). -/
theorem tcount_expWindowPassOfAtMul (wEmax wMmax wk bits : Nat) (Tfam : Nat → Nat → Nat)
    (q_start yBase eBase eOff numWin : Nat) :
    Gate.tcount (expWindowPassOfAtMul cuccaroAdder wEmax wMmax wk bits Tfam q_start yBase eBase eOff numWin)
      = numWin * (28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits) := by
  rw [expWindowPassOfAtMul,
      tcount_foldl_seq_const
        (fun j => expWindowStepOfAtMul cuccaroAdder wEmax wMmax wk (mulWidths bits wMmax j) (Tfam j) bits
          q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))
        (28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits)
        (fun j => tcount_expWindowStepOfAtMul wEmax wMmax wk (mulWidths bits wMmax j) (Tfam j) bits
          q_start yBase eBase eOff (prefixW (mulWidths bits wMmax) j))]
  simp [Gate.tcount, List.length_range]

/-- The reduced forward pass has `mulNumWin bits wMmax` mul-windows. -/
theorem tcount_ehWindowPassReducedAtMul (wEmax wMmax wk g_k N bits eOff : Nat) :
    Gate.tcount (ehWindowPassReducedAtMul cuccaroAdder wEmax wMmax wk g_k N bits eOff)
      = mulNumWin bits wMmax * (28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits) := by
  rw [ehWindowPassReducedAtMul, tcount_expWindowPassOfAtMul]

/-! ### In-place multiply = forward pass ; acc↔y swap (free) ; inverse pass. -/

/-- **★ The in-place modular-multiply per exponent window: two passes + the Toffoli-free swap.** -/
theorem tcount_ehWindowInPlaceReducedAtMul (wEmax wMmax bits g_k g_kinv N : Nat)
    (w : Nat → Nat) (k : Nat) :
    Gate.tcount (ehWindowInPlaceReducedAtMul wEmax wMmax bits g_k g_kinv N w k)
      = 2 * mulNumWin bits wMmax * (28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits) := by
  rw [ehWindowInPlaceReducedAtMul]
  simp only [Gate.tcount, tcount_accYSwap, Nat.add_zero]
  rw [tcount_ehWindowPassReducedAtMul, tcount_expWindowPassOfAtMul]
  ring

/-! ### The `(nY+nX)`-window fold (`List.range`/`_succ` induction). -/

/-- **★ The `t`-window in-place fold: `t` identical in-place multiplies** (tcount is schedule/width
    independent — the lookup address is the fixed `wEmax+wMmax` workspace, not `w k`).  Proven by
    `succ`-induction, the fold template of `…_pmDist_le`. -/
theorem tcount_ehWindowInPlaceReducedFoldAtMul (wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) :
    Gate.tcount (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule)
      = t * (2 * mulNumWin bits wMmax * (28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits)) := by
  induction t with
  | zero => simp [ehWindowInPlaceReducedFoldAtMul, Gate.tcount]
  | succ t ih =>
    rw [ehWindowInPlaceReducedFoldAtMul_succ]
    simp only [Gate.tcount]
    rw [ih, tcount_ehWindowInPlaceReducedAtMul]
    ring

/-! ### §HEADLINE — the same-object count on the literal EH oracle. -/

/-- **★★★ THE SAME-OBJECT T-COUNT of the literal EH two-base modexp oracle.**  On the EXACT
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul` term used by
    `EHMulConcreteCapstone.ehMul_from_zero_prepScratch_success_concrete` (`:136`). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    Gate.tcount
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      = (nY + nX) * (2 * mulNumWin bits wMmax
          * (28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits)) := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul, tcount_ehWindowInPlaceReducedFoldAtMul]

/-- **★ Toffoli count** (magic-state requests) = `tcount / 7`, exact since the whole T-count is `7·`. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_toffoliCount
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    toffoliCount
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      = (nY + nX) * (2 * mulNumWin bits wMmax
          * (4 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 2 * bits)) := by
  unfold toffoliCount
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount,
      show (nY + nX) * (2 * mulNumWin bits wMmax
              * (28 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 14 * bits))
          = 7 * ((nY + nX) * (2 * mulNumWin bits wMmax
              * (4 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) + 2 * bits))) from by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)]

/-! ### §SAME-OBJECT WELD — the identical gate is COUNTED and SEMANTICALLY BOUNDED. -/

/-- **★★★ SAME-OBJECT WELD (mirror of the Tier-2 shape, on the EH gate).**  On the IDENTICAL term
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv` — the one
    the from-|0…0⟩ capstone uses — BOTH hold: (1) the exact same-object T-count (unconditional), and (2) the
    already-proven semantic `pmDist` bound to the EH-group-target ideal state (its own preconditions).  A
    `def` (its conclusion embeds the long verbatim `pmDist ≤ …` bound; the type is inferred to avoid
    re-transcription — it is a kernel-checked proof of the conjunction, as `#verify_clean` confirms). -/
def eh_oracle_sameObject_weld
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)) :=
  And.intro
    (ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
    (ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv
      cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle)

/-! ### §CONCRETE — the count at the `N = 143` distinct-prime witness's capstone params.

`wEmax=5, wMmax=1, cm+rest=28, N=143, ℓ=1, m=4` (so `wY = widthsOf 1 5`, `wX = widthsOf 5 5`,
`nX = numWindows 5 5 = 1`, `nY = numWindows 1 5 = 1`, `mulNumWin 28 1 = 28`), matching
`EHMulConcreteCapstone.lean:136` at `EkeraHastadEndToEnd.weldWitnessRSA`.  Count derived from the
INDUCTIVELY-PROVEN formula, then arithmetic-evaluated. -/

/-- Concrete T-count at the witness: `2 · 2 · 28 · (28·6·64 + 14·28) = 1 248 128` T-gates. -/
theorem eh_oracle_tcount_witness :
    Gate.tcount (ehTwoBaseWindowedInPlaceReducedFoldAtMul 5 1 28 143
        (widthsOf 1 5) (widthsOf 5 5) (numWindows 5 5) (numWindows 1 5) 2 72 28 46) = 1248128 := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount]
  unfold mulNumWin numWindows
  norm_num

/-- Concrete Toffoli count at the witness: `1 248 128 / 7 = 178 304` Toffolis (magic-state requests). -/
theorem eh_oracle_toffoliCount_witness :
    toffoliCount (ehTwoBaseWindowedInPlaceReducedFoldAtMul 5 1 28 143
        (widthsOf 1 5) (widthsOf 5 5) (numWindows 5 5) (numWindows 1 5) 2 72 28 46) = 178304 := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_toffoliCount]
  unfold mulNumWin numWindows
  norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.tcount_copyWindowAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.tcount_expWindowStepOfAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.tcount_expWindowPassOfAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.tcount_ehWindowInPlaceReducedFoldAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.ehTwoBaseWindowedInPlaceReducedFoldAtMul_tcount
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.ehTwoBaseWindowedInPlaceReducedFoldAtMul_toffoliCount
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.eh_oracle_sameObject_weld
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.eh_oracle_tcount_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCount.eh_oracle_toffoliCount_witness

end FormalRV.Audit.GidneyEkera2021.EHOracleTCount
