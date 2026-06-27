/-
  FormalRV.Shor.WindowedModNMulFootprint — the reusable, ARBITRARY-WIDTH residue-multiply leg.

  Generalizes the `w = 1` `E2RunwayGuardedShift.mul_leg` to any window width `w` / window count
  `numWin` (`numWin·w = bits`).  It is the footprint-local + frame statement of the verified in-place
  mod-N multiplier `windowedModNMulGate`: on a basis state agreeing with the canonical encoded input
  `mulInputOf cuccaroAdder w bits numWin z` on the multiply footprint, the gate

    1. leaves the footprint equal to `mulInputOf cuccaroAdder w bits numWin ((c·z) % N)`
       (so the y-register holds `(c·z) % N` and the rest of the footprint is restored / ctrl-set), and
    2. FIXES every wire at or above the footprint.

  PROVED BY REUSE (no new arithmetic): `windowedModNMulGate_correct` (the value + clean-shape),
  `windowedModNMulGate_wellTyped` (footprint = minimal WellTyped dim), `applyNat_congr_lt` (input
  locality below the footprint), `applyNat_frame` (frame at/above the footprint), and the `mulInputOf`
  structure lemmas.  This is the leg that composes under a controlled-multiplier ladder: the output
  footprint shape is exactly the canonical input shape at the new value `(c·z) % N`.

  No EH/Gidney specifics; pure reusable arithmetic.  Kernel-clean: no `sorry`, no `native_decide`.
-/
import FormalRV.Arithmetic.Windowed.WindowedModNInPlace
import FormalRV.Shor.WindowedModNShor
import FormalRV.Arithmetic.GateShift
import FormalRV.Shor.GidneyInPlace.Gate.Def.GatePerm
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedModNMulFootprint

open FormalRV.Framework FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Arithmetic (applyNat_congr_lt)
open FormalRV.Shor.GidneyInPlace.GatePerm (applyNat_frame)
open FormalRV.BQAlgo.WindowedModNShor (windowedModNMulGate_wellTyped)
open FormalRV.Shor.WindowedCircuit (mulInputOf mulInputOf_low mulInputOf_eq_encodeReg
  encodeReg encodeReg_high ModNMulReady windowedModNMulGate windowedModNMulGate_correct
  modNMulReady_mulInputOf)

/-- The footprint (= minimal `WellTyped` dimension) of `windowedModNMulGate w bits N numWin`:
    ctrl (`0`) + Cuccaro block `[1+2w, 1+2w+(2bits+1))` + y-register `[1+2w+(2bits+1), +numWin·w)` +
    flag wire = `1 + 2w + (2bits+1) + numWin·w + 1`. -/
def modNMulFoot (w bits numWin : Nat) : Nat := 1 + 2 * w + (2 * bits + 1) + numWin * w + 1

/-- **The arbitrary-width residue-multiply leg.**  Reusable generalization of `mul_leg` (`w = 1`). -/
theorem windowedModNMul_leg (w bits N numWin c cinv z : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hz : z < N) (hcinv : cinv < N) (hinv : c * cinv % N = 1)
    (s : Nat → Bool)
    (hfoot : ∀ p, p < modNMulFoot w bits numWin →
        s p = mulInputOf cuccaroAdder w bits numWin z p) :
    (∀ p, p < modNMulFoot w bits numWin →
        Gate.applyNat (windowedModNMulGate w bits N numWin c cinv) s p
          = mulInputOf cuccaroAdder w bits numWin ((c * z) % N) p)
    ∧ (∀ p, modNMulFoot w bits numWin ≤ p →
        Gate.applyNat (windowedModNMulGate w bits N numWin c cinv) s p = s p) := by
  have hmwt : Gate.WellTyped (modNMulFoot w bits numWin)
      (windowedModNMulGate w bits N numWin c cinv) :=
    windowedModNMulGate_wellTyped w bits N numWin c cinv (modNMulFoot w bits numWin)
      hw hbits (by unfold modNMulFoot; omega)
  have hready : ModNMulReady w bits numWin z (mulInputOf cuccaroAdder w bits numWin z) :=
    modNMulReady_mulInputOf w bits numWin z
  obtain ⟨hF, hD, hC, hG, hV⟩ := windowedModNMulGate_correct w bits N numWin c cinv z hw hbits
    hN_pos hN2 hz hcinv hinv (mulInputOf cuccaroAdder w bits numWin z) hready
  have hagree : ∀ q, q < modNMulFoot w bits numWin →
      Gate.applyNat (windowedModNMulGate w bits N numWin c cinv) s q
        = Gate.applyNat (windowedModNMulGate w bits N numWin c cinv)
            (mulInputOf cuccaroAdder w bits numWin z) q :=
    fun q hq => applyNat_congr_lt (modNMulFoot w bits numWin) _ hmwt s
      (mulInputOf cuccaroAdder w bits numWin z) hfoot q hq
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [hagree p hp]
    by_cases hpb : inBlock (1 + 2 * w) (2 * bits + 1) p
    · -- Cuccaro block: the output is clean (carry/acc/addend) and `mulInputOf` is `false` there.
      have hpc : p ≠ ulookup_ctrl_idx := by
        unfold inBlock at hpb; unfold ulookup_ctrl_idx; omega
      have hlow : mulInputOf cuccaroAdder w bits numWin ((c * z) % N) p = false := by
        rw [mulInputOf_low cuccaroAdder w bits numWin ((c * z) % N) p hpc
              (by show p < 1 + 2 * w + cuccaroAdder.span bits
                  show p < 1 + 2 * w + (2 * bits + 1); unfold inBlock at hpb; omega)]
      rw [hlow]
      unfold inBlock at hpb
      rcases Nat.lt_or_ge p (1 + 2 * w) with h | h
      · omega
      · by_cases hc3 : p = 1 + 2 * w
        · rw [hc3]; exact hC
        · by_cases hpar : p % 2 = 0
          · -- even ⇒ accumulator `1 + 2w + 2i + 1`.
            have hi' : (p - (2 * w + 2)) / 2 < bits := by omega
            have hpeq : p = 1 + 2 * w + 2 * ((p - (2 * w + 2)) / 2) + 1 := by omega
            rw [hpeq]; exact hV ((p - (2 * w + 2)) / 2) hi'
          · -- odd ⇒ addend `1 + 2w + 2i + 2`.
            have hi' : (p - (2 * w + 3)) / 2 < bits := by omega
            have hpeq : p = 1 + 2 * w + 2 * ((p - (2 * w + 3)) / 2) + 2 := by omega
            rw [hpeq]; exact hD ((p - (2 * w + 3)) / 2) hi'
    · -- Off the Cuccaro block: the flag wire, or a true frame position.
      by_cases hpf : p = 1 + 2 * w + (2 * bits + 1) + numWin * w
      · -- flag wire: clean by `hG`; `mulInputOf` there is `encodeReg` above the y-register = false.
        rw [hpf, hG]
        have hpc : (1 + 2 * w + (2 * bits + 1) + numWin * w : Nat) ≠ ulookup_ctrl_idx := by
          unfold ulookup_ctrl_idx; omega
        rw [mulInputOf_eq_encodeReg cuccaroAdder w bits numWin ((c * z) % N) _ hpc]
        symm
        show encodeReg (1 + 2 * w + cuccaroAdder.span bits) (numWin * w) ((c * z) % N)
            (1 + 2 * w + (2 * bits + 1) + numWin * w) = false
        have hspan : (1 + 2 * w + cuccaroAdder.span bits) = 1 + 2 * w + (2 * bits + 1) := rfl
        rw [hspan]
        exact encodeReg_high _ _ _ _ (by omega)
      · exact hF p hpb hpf
  · intro p hp
    exact applyNat_frame (windowedModNMulGate w bits N numWin c cinv) (modNMulFoot w bits numWin)
      hmwt s p hp

#verify_clean FormalRV.Shor.WindowedModNMulFootprint.windowedModNMul_leg

end FormalRV.Shor.WindowedModNMulFootprint
