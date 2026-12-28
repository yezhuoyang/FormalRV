import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Measure
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTFold
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic

/-!
# The inverse QFT row's output is a band superposition

This module proves `iqftState_bandSup`: the per-word output of `gIdealIQFT` superposes the exponent
band `[expWire, expWire + numMults·wExp)` with coefficients read from that band only. So its row
commutes with forgetting wires off the band (`forget_comm_bandSup`).
-/

set_option autoImplicit false

/-! ## The inverse QFT row's output is a band superposition

`gIdealIQFT`'s per-word output superposes the exponent band `[expWire, expWire + numMults·wExp)`
with coefficients read from that band only, so its row commutes with forgetting wires off the
band (`forget_comm_bandSup`). -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Arithmetic.Corpus FormalRV.QParamSpec.QftInv
open FormalRV.Audit.SharedGadgets.IQFT (iqftState)
open FormalRV.Audit.Shared.WordContract

theorem getRegN_mod_pow (z b n m : Nat) (h : m ≤ n) : getRegN z b n % 2 ^ m = getRegN z b m := by
  unfold getRegN
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem getRegN_div_pow (z b n m : Nat) (h : m ≤ n) :
    getRegN z b n / 2 ^ m = getRegN z (b + m) (n - m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, testBit_getRegN, testBit_getRegN]
  by_cases hi : i < n - m
  · simp [hi, show m + i < n by omega, Nat.add_assoc]
  · simp [hi, show ¬ m + i < n by omega]

/-- `iqftState` is a band superposition over the exponent band -/
theorem iqftState_bandSup (dim E w nA M : Nat) (hle : nA ≤ M * w) :
    iqftState dim E w nA M = BandSup dim E (M * w) (Shared.FullState.iqftK w nA M) := by
  funext z
  unfold iqftState BandSup Shared.FullState.iqftK
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  rw [getRegN_mod_pow z E (M * w) nA hle, getRegN_div_pow z E (M * w) nA hle]

#verify_clean iqftState_bandSup

end FormalRV.Audit.SharedGadgets.FullState
