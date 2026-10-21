# PSSPC implementation stages

These stages are generated from the complete authored
[Beverland source](../../../Beverland2022.prog), using its GE2021 arithmetic imports.
They are a partial implementation of the transformations in
[Appendix D of 2211.07629v1](https://arxiv.org/html/2211.07629v1#A4).
They retain unresolved Clifford operations as executable operations. They do not
reproduce the paper's complete PSSPC schedule or two-tile data-block packing.

The compiler recognizes the ordinary source compiler's T-injection capsules and
delegates their rotations to generated external-ancilla helpers. Each helper
uses one T state, joint Pauli measurement, synthesis-ancilla Clifford corrections,
and a final data Pauli correction. Existing call scoping allocates the helper's
private ancillas and records. The algorithm wires receive no Clifford correction
from that helper. Arbitrary-angle synthesis and CCZ external synthesis are still
separate obligations.

The shared `Pbc_frame` pass then transports compile-time Clifford frames through
measurements, Pauli corrections, and the known helper calls. It uses the existing
signed Pauli algebra and only proven wire separations, including unconditional
inequalities parsed from the existing source contracts. Unknown aliases, general
calls, and final quantum interfaces materialize the frame. Conditional frames are
not discarded. The transformation introduces no language syntax or machine defaults.

The current source has 28 static T-injection sites. Its transformed bodies retain
90 static data-quarter sites in 13 bodies. These are syntactic sites, not executed
RSA gate counts. The machine-readable inventory is [PSSPC.json](../../Reports/PSSPC.json).
Strict mode refuses to write a stage while this remainder is nonzero. The checked
stages here use the explicit `--materialize-boundaries` mode.
The report also records the expanded source and generated QPPM byte fingerprints;
these identify the artifacts and are not semantic or resource certificates.

| Evidence | Result and boundary |
|---|---|
| [Frame and helper tests](../../Reports/PSSPCTests.log) | 8,604 checks pass: exhaustive signed Pauli conjugation through three qubits against the existing independent stabilizer simulator, external-T branch Kraus amplitudes, loop-shadowing boundaries, and negative mutation/refusal cases |
| [Actual-source generation](../../Reports/PSSPCGeneration.log) | Complete parametric source transformed and parsed; unresolved operations retained |
| [Exact regeneration](../../Reports/PSSPCCheck.log) | Shared stage reader compares the generated QPPM text exactly |
| [QEC generation](../../Reports/PSSPCQec.log) | Existing ordinary surface-code compiler at distance 13; 116 layout obligations remain, seven quantified table preconditions are not expressible in the QEC precondition language, and the existing conditional/AutoCCZ L4/L5 proof boundary remains |
| [System lowering](../../Reports/PSSPCSystemRefusal.log) | Refuses the published machine declaration because `react` is missing; no system listing or VM verdict is produced |

The tests check the implemented transformation; they are not a Lean proof of the
OCaml traversal or a discharge of the QEC obligations. Existing
`FrameConjugation.lean` supplies general matrix identities, with its rotation-sign
convention distinguished from the compiler IR in the implementation and tests.
The generated helper contracts are unspecified until their semantic certificates
are connected. Ordinary distance-13 surface lowering does not realize the paper's
fast-block geometry or establish its qubit/time point.
QEC has no program-level `requires` slot: the source's top-level arithmetic
preconditions, including the canonical inverse and exponent-offset bounds, remain obligations in the
source and QPPM contracts. Carrying individual gadget preconditions does not
establish those program-level assumptions.

[Appendix D, footnote 4](https://arxiv.org/html/2211.07629v1#footnote4) says the
resource estimator chooses measurement outcomes to make dynamic layers explicit.
The selected outcome trace and original Rust/QIR implementation are not provided
by the pinned public sample. The audit preserves symbolic inputs and does not
invent either. Completing the full PSSPC lane requires justified global transport
across the instantiated calls and loops, external synthesis for the remaining
non-Clifford forms, the two-tile packing/surgery realization, and the missing
classical and routing service inputs.

From the repository root, after building the named OCaml executables:

```text
beverland_psspc_cases.exe
prepare_beverland_psspc.exe FormalRV/Audit/Beverland2022/Beverland2022.prog --materialize-boundaries -o FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --report FormalRV/Audit/Beverland2022/Resource/Reports/PSSPC.json
prepare_beverland_psspc.exe FormalRV/Audit/Beverland2022/Beverland2022.prog --materialize-boundaries --check -o FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --report FormalRV/Audit/Beverland2022/Resource/Reports/PSSPC.json
prepare_qec.exe FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --code surface --distance 13 --requires -o FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qec
main.exe lower FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC --machine FormalRV/Audit/Beverland2022/Resource/Inputs/paper_ns_e4.machine --check
```

All program stages use the shared folder reader/writer. The source and canonical
root stages are not edited by this transformation.
