/-
  FormalRV.Shor.CtrlWindowedModNMulStep — the QPE-NATIVE controlled mod-N multiplier step (Task 3A).

  Unlike the `shiftGate`-based `ctrl_shifted_windowedModNMul_basis_action` (which carries `0 < q` because
  `shiftGate b Gate.I = Gate.I` leaves an `ID 0`), this uses `map_qubits (·+ctrlW)`, which shifts EVERY
  index (incl. the `ID 0 → ID ctrlW`).  Hence it works for the control wire `q = 0` too — exactly what a
  standard `controlled_powers` ladder (whose controls start at qubit `0`) needs, with NO dummy qubit and
  NO change to the semantic target / resource count.

  Reuse only (nothing new arithmetic): `control_shift_on_kron_basis` (the q-can-be-0 kron-control
  bridge), `uc_eval_toUCom_acts_on_basis`, `windowedModNMul_leg`, `f_to_vec_congr`,
  `windowedModNMulGate_wellTyped`, `uc_well_typed_toUCom_of_Gate_WellTyped`.  No `sorry`/axioms/native.
-/
import FormalRV.Shor.WindowedModNMulFootprint
import FormalRV.Shor.GidneyInPlace.QPE.Proof.ControlStageBridge
import FormalRV.Arithmetic.MCPBridge
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.CtrlWindowedModNMulStep

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework.BaseUCom (control)
open FormalRV.SQIRPort (map_qubits f_to_vec_congr controlBit)
open FormalRV.Shor.WindowedCircuit (mulInputOf windowedModNMulGate)
open FormalRV.BQAlgo.WindowedModNShor (windowedModNMulGate_wellTyped)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot windowedModNMul_leg)
open FormalRV.Shor.GidneyInPlace.ControlStageBridge (control_shift_on_kron_basis)

/-- **One-step QPE-native controlled mod-N multiplier (Task 3A) — works for `q = 0`.**  With the control
    register `[0, ctrlW)` tensored on the LEFT and the multiplier `map_qubits (·+ctrlW)`-lifted above it,
    the controlled gate acts on `|x⟩ ⊗ |mulInputOf … z⟩` as:
      • control bit `false` ⇒ identity;
      • control bit `true`  ⇒ y-register `z ↦ (c·z) % N` (footprint restored to `mulInputOf … ((c·z)%N)`).
    The control bit is `controlBit ctrlW q hq x` (MSB-oriented; the bit-order bridge to the exponent is
    Task 3B).  NO `0 < q` hypothesis. -/
theorem controlled_mapShift_windowedModNMul_basis_action
    (w bits N numWin c cinv ctrlW q z : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hz : z < N) (hcinv : cinv < N) (hinv : c * cinv % N = 1)
    (hq : q < ctrlW) (x : Fin (2 ^ ctrlW)) :
    uc_eval (control q
        (map_qubits (fun r => ctrlW + r)
          (Gate.toUCom (modNMulFoot w bits numWin) (windowedModNMulGate w bits N numWin c cinv))))
      * kron_vec (basis_vector (2 ^ ctrlW) x.val)
          (f_to_vec (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin z))
      = kron_vec (basis_vector (2 ^ ctrlW) x.val)
          (if controlBit ctrlW q hq x then
              f_to_vec (modNMulFoot w bits numWin)
                (mulInputOf cuccaroAdder w bits numWin ((c * z) % N))
           else
              f_to_vec (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin z)) := by
  have hgwt : Gate.WellTyped (modNMulFoot w bits numWin)
      (windowedModNMulGate w bits N numWin c cinv) :=
    windowedModNMulGate_wellTyped w bits N numWin c cinv (modNMulFoot w bits numWin) hw hbits
      (by unfold modNMulFoot; omega)
  refine (control_shift_on_kron_basis hq
        (Gate.toUCom (modNMulFoot w bits numWin) (windowedModNMulGate w bits N numWin c cinv))
        (uc_well_typed_toUCom_of_Gate_WellTyped (modNMulFoot w bits numWin)
          (windowedModNMulGate w bits N numWin c cinv) hgwt)
        x (f_to_vec (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin z))).trans ?_
  congr 1
  by_cases h : controlBit ctrlW q hq x
  · rw [if_pos h, if_pos h,
        uc_eval_toUCom_acts_on_basis (modNMulFoot w bits numWin)
          (windowedModNMulGate w bits N numWin c cinv) hgwt
          (mulInputOf cuccaroAdder w bits numWin z)]
    refine f_to_vec_congr _ _ _ (fun p hp => ?_)
    exact (windowedModNMul_leg w bits N numWin c cinv z hw hbits hN_pos hN2 hz hcinv hinv
      (mulInputOf cuccaroAdder w bits numWin z) (fun p _ => rfl)).1 p hp
  · rw [if_neg h, if_neg h]

#verify_clean FormalRV.Shor.CtrlWindowedModNMulStep.controlled_mapShift_windowedModNMul_basis_action

end FormalRV.Shor.CtrlWindowedModNMulStep
