import FormalRV.QPE.PhaseKickback.ShiftedCascade
import FormalRV.QPE.PhaseKickback.PadEquivBridge
import FormalRV.QPE.PhaseKickback.ControlSideLinearity
import FormalRV.QPE.PhaseKickback.UniformSuperpositionEigenstate
import FormalRV.QPE.PhaseKickback.FourierFormQPE
import FormalRV.QPE.PhaseKickback.ControlFactorization

/-!
# Phase kickback for QPE: aggregate module

This module re-exports the six parts of the QPE phase-kickback development, all in namespace
`FormalRV.SQIRPort`: `ShiftedCascade`, `PadEquivBridge`, `ControlSideLinearity`,
`UniformSuperpositionEigenstate`, `FourierFormQPE` and `ControlFactorization`. Together they prove
that circuits lifted to the data register leave the control register fresh and commute with
control-register gates (`is_fresh_map_qubits_shift`, `uc_eval_map_qubits_shift_commutes_pad_u`), the
QPE-shifted controlled-powers cascade (`uc_eval_controlled_powers_shifted_on_common_eigenstate`),
and the pre-QFT QPE eigenstate theorem in Fourier form (`QPE_pre_QFT_on_eigenstate_fourier_form`).
-/
