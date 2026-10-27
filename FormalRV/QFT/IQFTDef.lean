import FormalRV.QFT.IQFTDefinitions

/-!
# The inverse QFT circuit and its ideal matrix

This module defines `IQFT n`, a reducible alias of `real_QFTinv_layer n` (the framework's
`BaseUCom.QFTinv n`): on `n` qubits it runs a bit-reversal SWAP cascade and then, for each target
`t = n-1 … 0`, the controlled phases `controlled_Rz j t (-π/2^(j-t))` from the controls `j > t`
followed by `H t`. Its ideal target is `IQFT_matrix n`, the matrix
`(y,x) ↦ (1/√2ⁿ)·exp(-2πi·x·y/2ⁿ)`. The module holds definitions only; `iqft_correct` in
`IQFTCorrectness` proves that the circuit evaluates to the matrix.

The forward `BaseUCom.QFT` (`QPE/QPE.lean`) is a placeholder; the verified object in this folder is
the inverse QFT, the measurement-basis transform of QPE and Shor. The `dim`-polymorphic circuit
pieces (`BaseUCom.real_QFTinv_layer`, `BaseUCom.QFTinv`) are also in `QPE/QPE.lean`.

Supporting proofs: `IQFTCircuitCorrectness.lean` and `IQFTRecursiveArbitrary.lean`, with the
helper definitions they run on in `IQFTDefinitions.lean`.

References: Nielsen–Chuang §5.1 (QFT); Coppersmith (approximate, banded QFT).
-/

namespace FormalRV.SQIRPort

open FormalRV.Framework

/-! ## THE inverse-QFT circuit and its ideal target.

Both names below are the canonical, already-defined objects (re-surfaced here
so the spine has a single "Definition" entry point); `IQFT n` is a reducible
alias for the circuit the correctness theorem is stated about. -/

/-- **THE n-qubit inverse-QFT circuit** — bit-reversal SWAP cascade then the
phase-ladder countdown, on `n` qubits.  Reducible alias of the canonical
`real_QFTinv_layer n` (= framework `BaseUCom.QFTinv n`).

Correctness: `iqft_correct` (`IQFTCorrectness.lean`), i.e.
`uc_eval (IQFT n) = IQFT_matrix n`.  Compilation of its phase ladder to Clifford+T:
`AQFTCompile.lean`.

(`IQFT_matrix n y x = (1/√2ⁿ)·exp(-2πi·x·y/2ⁿ)`, re-surfaced from
`IQFTDefinitions`, is the matrix-level target `IQFT n` must reproduce.) -/
@[reducible] noncomputable def IQFT (n : Nat) : BaseUCom n := real_QFTinv_layer n

/-- Smoke: the alias is definitionally the canonical circuit, and its ideal
target is `IQFT_matrix`. -/
example (n : Nat) : IQFT n = real_QFTinv_layer n := rfl

end FormalRV.SQIRPort
