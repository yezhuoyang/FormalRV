/-
  FormalRV.Shor.WindowedCircuit — WindowedExpBounded: the BOUNDEDNESS/LOCALITY foundation for a FRAMED
  correctness theorem of the selected windowed modexp gate (so a second live exponent register outside the
  footprint is preserved).  Boundedness first (weaker than full `Gate.WellTyped`), reusing the existing
  measured-adder `Gate.boundedBy` locality lemmas + the `maxIdx_*` width bounds.

  Reuse:
    • `MeasuredAdder.Gate.boundedBy` / `Gate.applyNat_congr_lt` (locality below `B`).
    • `GidneySubtractFixup.Gate_boundedBy_preserves_ge` (frame: indices `≥ B` preserved).
    • `WindowedWidth.maxIdx_*` (+ `maxIdx_foldl_seq_le`) and `WindowedWidthAudit.maxIdx_accYSwap_cuccaro_le`.

  This file adds the two generic bridges the framed theorem needs:
    • `boundedBy_of_maxIdx_lt` — `maxIdx g < B → Gate.boundedBy B g` (so the existing `maxIdx_*` bounds
      produce `Gate.boundedBy` with no structural re-proof).
    • `maxIdx_copyWindowAt_le` — the tiny `copyWindowAt` width wrapper (the exp-window copy uses an address
      OFFSET `aOff`, unlike `copyWindow`).

  Kernel-clean: no sorry / new axioms / native_decide.  (This is `Gate.applyNat`-level boundedness, not yet a
  `uc_eval`/`WellTyped` superposition lift.)
-/
import FormalRV.Arithmetic.Windowed.WindowedWidth
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.Correctness
import FormalRV.Shor.WindowedWidthAudit
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Arithmetic.MeasuredAdder (Gate.boundedBy Gate.applyNat_congr_lt)
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup (Gate_boundedBy_preserves_ge)
open FormalRV.Shor.WindowedWidth (maxIdx_foldl_seq_le maxIdx_seq maxIdx_lookupAddAt_le)
open FormalRV.Shor.WindowedWidthAudit (maxIdx_accYSwap_cuccaro_le)

/-- **`maxIdx` bounds `Gate.boundedBy`.**  If the largest referenced index is `< B`, the gate only touches
    indices `< B`.  Lets the existing `maxIdx_*` width lemmas yield `Gate.boundedBy` for free. -/
theorem boundedBy_of_maxIdx_lt : ∀ (g : Gate) (B : Nat), maxIdx g < B → Gate.boundedBy B g := by
  intro g
  induction g with
  | I => intro B _; trivial
  | X q => intro B h; exact h
  | CX c t =>
      intro B h
      exact ⟨lt_of_le_of_lt (le_max_left c t) h, lt_of_le_of_lt (le_max_right c t) h⟩
  | CCX a b c =>
      intro B h
      exact ⟨lt_of_le_of_lt (le_max_left a _) h,
        lt_of_le_of_lt (le_trans (le_max_left b c) (le_max_right a _)) h,
        lt_of_le_of_lt (le_trans (le_max_right b c) (le_max_right a _)) h⟩
  | seq g₁ g₂ ih₁ ih₂ =>
      intro B h
      exact ⟨ih₁ B (lt_of_le_of_lt (le_max_left _ _) h), ih₂ B (lt_of_le_of_lt (le_max_right _ _) h)⟩

/-- **`copyWindowAt` width.**  The exp-window copy `copyWindowAt w srcBase j aOff` (CX from source
    `srcBase + j·w + i` to address `1 + 2·(aOff+i)`, `i < w`) touches no index above `B`, given the source
    top `srcBase + j·w + w ≤ B` and the address top `1 + 2·(aOff+w) ≤ B`. -/
theorem maxIdx_copyWindowAt_le (w srcBase j aOff B : Nat)
    (hsrc : srcBase + j * w + w ≤ B) (haddr : 1 + 2 * (aOff + w) ≤ B) :
    maxIdx (copyWindowAt w srcBase j aOff) ≤ B := by
  unfold copyWindowAt
  apply maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx])
  intro i hi
  rw [List.mem_range] at hi
  simp only [maxIdx, ulookup_address_idx]
  omega

/-- `maxIdx g ≤ B → boundedBy (B+1) g` (existing `maxIdx_*` bounds are `≤ topIndex`). -/
theorem boundedBy_of_maxIdx_le_succ (g : Gate) (B : Nat) (h : maxIdx g ≤ B) :
    Gate.boundedBy (B + 1) g :=
  boundedBy_of_maxIdx_lt g (B + 1) (Nat.lt_succ_of_le h)

/-- The selected-modexp footprint top index (Cuccaro layout): `eBase + numExpWin·wE`. -/
def expTopIdx (wE wM bits numWin numExpWin : Nat) : Nat :=
  1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE

/-! ### maxIdx assembly for the actual selected-modexp gate (Cuccaro). -/

/-- `maxIdx` of one exponent-window step (mul-window `j < numWin`, exp-window `k < numExpWin`). -/
theorem maxIdx_expWindowStepOf_cuccaro_le (wE wM bits numWin numExpWin : Nat) (T : Nat → Nat)
    (k j : Nat) (hwEM : 1 ≤ wE + wM) (hk : k < numExpWin) (hj : j < numWin) :
    maxIdx (expWindowStepOf cuccaroAdder wE wM T bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k j)
      ≤ expTopIdx wE wM bits numWin numExpWin := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold expWindowStepOf expTopIdx
  simp only [maxIdx_seq]
  refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
  · -- (A) copyWindowAt wM yBase j 0
    refine maxIdx_copyWindowAt_le wM _ j 0 _ ?_ (by omega)
    have hm : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul (by omega) (le_refl wM)
    have he : j * wM + wM = (j + 1) * wM := by ring
    omega
  · -- (B) copyWindowAt wE eBase k wM
    refine maxIdx_copyWindowAt_le wE _ k wM _ ?_ (by omega)
    have hm : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul (by omega) (le_refl wE)
    have he : k * wE + wE = (k + 1) * wE := by ring
    omega
  · -- (C) lookupAddAtOf cuccaro (= lookupAddAt), ≤ q_start + 2·bits
    exact le_trans (maxIdx_lookupAddAt_le (wE + wM) (1 + 2 * (wE + wM)) bits bits T
      hwEM (by omega) (le_refl bits)) (by omega)
  · -- (D) copyWindowAt wE eBase k wM
    refine maxIdx_copyWindowAt_le wE _ k wM _ ?_ (by omega)
    have hm : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul (by omega) (le_refl wE)
    have he : k * wE + wE = (k + 1) * wE := by ring
    omega
  · -- (E) copyWindowAt wM yBase j 0
    refine maxIdx_copyWindowAt_le wM _ j 0 _ ?_ (by omega)
    have hm : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul (by omega) (le_refl wM)
    have he : j * wM + wM = (j + 1) * wM := by ring
    omega

/-- `maxIdx` of one exponent-window pass (fold over mul-windows). -/
theorem maxIdx_expWindowPassOf_cuccaro_le (wE wM bits numWin numExpWin : Nat) (Tfam : Nat → Nat → Nat)
    (k : Nat) (hwEM : 1 ≤ wE + wM) (hk : k < numExpWin) :
    maxIdx (expWindowPassOf cuccaroAdder wE wM Tfam bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
      ≤ expTopIdx wE wM bits numWin numExpWin := by
  unfold expWindowPassOf
  refine maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx]) (fun j hj => ?_)
  rw [List.mem_range] at hj
  exact maxIdx_expWindowStepOf_cuccaro_le wE wM bits numWin numExpWin (Tfam j) k j hwEM hk hj

/-- `maxIdx` of one in-place round (pass ; accYSwap ; inverse pass). -/
theorem maxIdx_expWindowInPlaceOf_cuccaro_le (wE wM bits numWin numExpWin g_k g_kinv : Nat)
    (k : Nat) (hwEM : 1 ≤ wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hk : k < numExpWin) :
    maxIdx (expWindowInPlaceOf cuccaroAdder wE wM bits numWin g_k g_kinv k)
      ≤ expTopIdx wE wM bits numWin numExpWin := by
  unfold expWindowInPlaceOf expTopIdx
  simp only [maxIdx_seq]
  refine max_le (max_le ?_ ?_) ?_
  · exact maxIdx_expWindowPassOf_cuccaro_le wE wM bits numWin numExpWin _ k hwEM hk
  · exact le_trans (maxIdx_accYSwap_cuccaro_le (wE + wM) bits hb1) (by omega)
  · exact maxIdx_expWindowPassOf_cuccaro_le wE wM bits numWin numExpWin _ k hwEM hk

/-- **★ `maxIdx` of the whole selected windowed modexp gate.** -/
theorem maxIdx_windowedExpInPlaceQ_cuccaro_le (wE wM bits numWin numExpWin g ginv : Nat)
    (hwEM : 1 ≤ wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) :
    maxIdx (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
      ≤ expTopIdx wE wM bits numWin numExpWin := by
  unfold windowedExpInPlaceQ
  refine maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx]) (fun k hk => ?_)
  rw [List.mem_range] at hk
  exact maxIdx_expWindowInPlaceOf_cuccaro_le wE wM bits numWin numExpWin _ _ k hwEM hb1 hbits hk

/-- **★ The selected windowed modexp gate is bounded by `expTopIdx + 1`.** -/
theorem windowedExpInPlaceQ_cuccaro_boundedBy (wE wM bits numWin numExpWin g ginv : Nat)
    (hwEM : 1 ≤ wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) :
    Gate.boundedBy (expTopIdx wE wM bits numWin numExpWin + 1)
      (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) :=
  boundedBy_of_maxIdx_le_succ _ _
    (maxIdx_windowedExpInPlaceQ_cuccaro_le wE wM bits numWin numExpWin g ginv hwEM hb1 hbits)

/-- **★ FRAMED selected windowed modexp (Cuccaro), `Gate.applyNat` level.**  For ANY global state `F` that
    agrees with the canonical input `expMulInputOf … y e` on the footprint `[0, expTopIdx+1)`, applying the
    ACTUAL gate `windowedExpInPlaceQ cuccaroAdder …`:
      • below the footprint, agrees with the canonical output (which `windowedExpInPlaceQ_correct_cuccaro`
        characterises as `ExpReady … (g^e·y % 2^bits) e`);
      • at/above the footprint, PRESERVES every wire — so arbitrary external live registers (incl. a second
        exponent block) survive.
    NOT a `uc_eval`/superposition theorem. -/
theorem windowedExpInPlaceQ_correct_framed_cuccaro
    (wE wM bits numWin numExpWin g ginv y e : Nat)
    (hwEM : 1 ≤ wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) (F : Nat → Bool)
    (hagree : ∀ p, p < expTopIdx wE wM bits numWin numExpWin + 1 →
      F p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p) :
    (∀ p, p < expTopIdx wE wM bits numWin numExpWin + 1 →
        Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F p
          = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
              (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) p)
      ∧ (∀ p, expTopIdx wE wM bits numWin numExpWin + 1 ≤ p →
        Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F p = F p) := by
  have hbd := windowedExpInPlaceQ_cuccaro_boundedBy wE wM bits numWin numExpWin g ginv hwEM hb1 hbits
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · exact Gate.applyNat_congr_lt _ _ hbd F _ hagree p hp
  · exact Gate_boundedBy_preserves_ge _ _ hbd F p hp

/-! ### STRICT boundedness: `maxIdx < expTopIdx` (the true max touched wire is the last exponent wire,
    `expTopIdx - 1`).  This tightens the framed preservation from `≥ expTopIdx + 1` to `≥ expTopIdx`, which
    the ASYMMETRIC two-base composition needs — the shorter second gate's slack index falls INSIDE the longer
    first exponent block, so that block's top wire must be PRESERVED, not merely bounded. -/

/-- **`copyWindowAt` STRICT width** (nonempty window).  The exp-window copy references indices strictly below
    `B` when the block is nonempty (`0 < w`) and the source/address tops are `≤ B` — the max touched index is
    `top - 1 < B`. -/
theorem maxIdx_copyWindowAt_lt (w srcBase j aOff B : Nat) (hw : 0 < w)
    (hsrc : srcBase + j * w + w ≤ B) (haddr : 1 + 2 * (aOff + w) ≤ B) :
    maxIdx (copyWindowAt w srcBase j aOff) < B := by
  have hle : maxIdx (copyWindowAt w srcBase j aOff) ≤ B - 1 := by
    unfold copyWindowAt
    apply maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx])
    intro i hi
    rw [List.mem_range] at hi
    simp only [maxIdx, ulookup_address_idx]
    omega
  omega

/-- **★ STRICT `maxIdx` of one exponent-window step** — `< expTopIdx` (the `copyWindowAt wE` exponent reads
    only reach the last exponent wire `expTopIdx - 1`). -/
theorem maxIdx_expWindowStepOf_cuccaro_lt (wE wM bits numWin numExpWin : Nat) (T : Nat → Nat)
    (k j : Nat) (hwE : 0 < wE) (hnE : 0 < numExpWin) (hwEM : 1 ≤ wE + wM) (hk : k < numExpWin)
    (hj : j < numWin) :
    maxIdx (expWindowStepOf cuccaroAdder wE wM T bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k j)
      < expTopIdx wE wM bits numWin numExpWin := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hnEwE : 1 ≤ numExpWin * wE := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hjm : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul (by omega) (le_refl wM)
  have hje : j * wM + wM = (j + 1) * wM := by ring
  have hkm : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul (by omega) (le_refl wE)
  have hke : k * wE + wE = (k + 1) * wE := by ring
  unfold expWindowStepOf expTopIdx
  simp only [maxIdx_seq]
  refine max_lt (max_lt (max_lt (max_lt ?_ ?_) ?_) ?_) ?_
  · exact Nat.lt_of_le_of_lt (maxIdx_copyWindowAt_le wM _ j 0
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) (by omega) (by omega)) (by omega)
  · exact maxIdx_copyWindowAt_lt wE _ k wM
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) hwE (by omega) (by omega)
  · exact Nat.lt_of_le_of_lt (maxIdx_lookupAddAt_le (wE + wM) (1 + 2 * (wE + wM)) bits bits T
      hwEM (by omega) (le_refl bits)) (by omega)
  · exact maxIdx_copyWindowAt_lt wE _ k wM
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) hwE (by omega) (by omega)
  · exact Nat.lt_of_le_of_lt (maxIdx_copyWindowAt_le wM _ j 0
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) (by omega) (by omega)) (by omega)

/-- **★ STRICT `maxIdx` of the whole selected windowed modexp gate** — `< expTopIdx`. -/
theorem maxIdx_windowedExpInPlaceQ_cuccaro_lt (wE wM bits numWin numExpWin g ginv : Nat)
    (hwE : 0 < wE) (hnE : 0 < numExpWin) (hwEM : 1 ≤ wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    maxIdx (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
      < expTopIdx wE wM bits numWin numExpWin := by
  have hpos : 1 ≤ expTopIdx wE wM bits numWin numExpWin := by unfold expTopIdx; omega
  have hnEwE : 1 ≤ numExpWin * wE := Nat.one_le_iff_ne_zero.mpr (by positivity)
  suffices h : maxIdx (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
      ≤ expTopIdx wE wM bits numWin numExpWin - 1 by omega
  unfold windowedExpInPlaceQ
  refine maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx]) (fun k hk => ?_)
  rw [List.mem_range] at hk
  unfold expWindowInPlaceOf
  simp only [maxIdx_seq]
  refine max_le (max_le ?_ ?_) ?_
  · unfold expWindowPassOf
    refine maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx]) (fun j hj => ?_)
    rw [List.mem_range] at hj
    exact Nat.le_pred_of_lt
      (maxIdx_expWindowStepOf_cuccaro_lt wE wM bits numWin numExpWin _ k j hwE hnE hwEM hk hj)
  · have := maxIdx_accYSwap_cuccaro_le (wE + wM) bits hb1
    unfold expTopIdx; omega
  · unfold expWindowPassOf
    refine maxIdx_foldl_seq_le _ _ _ _ (by simp [maxIdx]) (fun j hj => ?_)
    rw [List.mem_range] at hj
    exact Nat.le_pred_of_lt
      (maxIdx_expWindowStepOf_cuccaro_lt wE wM bits numWin numExpWin _ k j hwE hnE hwEM hk hj)

/-- **★ The selected windowed modexp gate is bounded by `expTopIdx`** (strict). -/
theorem windowedExpInPlaceQ_cuccaro_boundedBy_strict (wE wM bits numWin numExpWin g ginv : Nat)
    (hwE : 0 < wE) (hnE : 0 < numExpWin) (hwEM : 1 ≤ wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    Gate.boundedBy (expTopIdx wE wM bits numWin numExpWin)
      (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) :=
  boundedBy_of_maxIdx_lt _ _
    (maxIdx_windowedExpInPlaceQ_cuccaro_lt wE wM bits numWin numExpWin g ginv hwE hnE hwEM hb1 hbits)

/-- **★ STRICT FRAMED selected windowed modexp (Cuccaro).**  Preservation holds for every wire `≥ expTopIdx`
    (one tighter than the `+1` version), and the canonical agreement is only required on `[0, expTopIdx)`.
    Needs `0 < wE`, `0 < numExpWin` (nonempty exponent register).  This is what the ASYMMETRIC composition
    needs: the shorter gate's slack wire `expTopIdx` (which lands inside the longer exponent block) is
    PRESERVED. -/
theorem windowedExpInPlaceQ_correct_framed_cuccaro_strict
    (wE wM bits numWin numExpWin g ginv y e : Nat)
    (hwE : 0 < wE) (hnE : 0 < numExpWin) (hwEM : 1 ≤ wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (F : Nat → Bool)
    (hagree : ∀ p, p < expTopIdx wE wM bits numWin numExpWin →
      F p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p) :
    (∀ p, p < expTopIdx wE wM bits numWin numExpWin →
        Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F p
          = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
              (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) p)
      ∧ (∀ p, expTopIdx wE wM bits numWin numExpWin ≤ p →
        Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F p = F p) := by
  have hbd := windowedExpInPlaceQ_cuccaro_boundedBy_strict wE wM bits numWin numExpWin g ginv
    hwE hnE hwEM hb1 hbits
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · exact Gate.applyNat_congr_lt _ _ hbd F _ hagree p hp
  · exact Gate_boundedBy_preserves_ge _ _ hbd F p hp

#verify_clean FormalRV.Shor.WindowedCircuit.boundedBy_of_maxIdx_lt
#verify_clean FormalRV.Shor.WindowedCircuit.maxIdx_copyWindowAt_le
#verify_clean FormalRV.Shor.WindowedCircuit.maxIdx_windowedExpInPlaceQ_cuccaro_le
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_cuccaro_boundedBy
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_correct_framed_cuccaro
#verify_clean FormalRV.Shor.WindowedCircuit.maxIdx_copyWindowAt_lt
#verify_clean FormalRV.Shor.WindowedCircuit.maxIdx_windowedExpInPlaceQ_cuccaro_lt
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_cuccaro_boundedBy_strict
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_correct_framed_cuccaro_strict

end FormalRV.Shor.WindowedCircuit
