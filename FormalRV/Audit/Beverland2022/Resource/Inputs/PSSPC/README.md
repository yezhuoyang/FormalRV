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
private ancillas and records. The algorithm wires receive no non-Pauli Clifford correction
from that helper.

The actual recycled-register feedback also contains a symbolic-angle rotation.
After frame transport, the compiler moves that request into an external helper:
prepare a synthesis qubit in `|+>`, measure its joint parity with the data Pauli,
apply the requested rotation or its inverse to the synthesis qubit according to
that outcome, then measure it in X and apply the data Pauli correction. The two
branches retain the requested exponent and opposite rotation signs. With
`--scoped-synthesis`, each branch executes the existing certified Clifford/T
word policy in one ordered symbolic position loop. Existing arithmetic
expressions select its constant word data; no new table input or syntax is
introduced. The wrapper owns `anc[0..1]` and `m[0..3]`; primitive temporaries
use `anc[2..4]` and `m[4..9]`. Their actual primitive resources replace the opaque
service estimate. The ordinary resource counter conservatively adds alternative
items and mutually exclusive branches, so this is not the paper's sampled-trace
resource count.

The shared allocator now preserves a literal imported ancilla slot when all
preparations in the loop are provably disjoint. It reuses actual preparation
widths, retains the original allocation depth and treats symbolic addresses,
overlap and port-writing/unknown calls conservatively. Both allocation paths
have positive, negative and lifetime tests. The existing whole-namespace Lean
effect theorem does not certify this finer admission rule or the new selector
traversal; those proof obligations remain open. The ordinary opaque synthesis
path still explicitly refuses a private-ancilla operand.

Depths zero and greater than 32 truncate exactly as in the existing word policy.
The source synthesis/truncation error obligation remains necessary. Physical
services, external CCZ synthesis and fast-block placement remain open.

The shared `Pbc_frame` pass then transports compile-time Clifford frames through
measurements, Pauli corrections, and the known helper calls. It uses the existing
signed Pauli algebra and only proven wire separations, including unconditional
inequalities parsed from the existing source contracts. Unknown aliases, general
calls, and final quantum interfaces materialize the frame. Conditional frames are
not discarded. The transformation introduces no language syntax or machine defaults.

The current source has 28 static T-injection sites and one symbolic feedback
rotation site, all delegated to external helpers. Its transformed bodies retain
90 static data-quarter sites in 13 bodies. These are syntactic sites, not executed
RSA gate counts. The machine-readable inventory is [PSSPC.json](../../Reports/PSSPC.json).
Strict mode refuses to write a stage while this remainder is nonzero. The checked
stages here use the explicit `--materialize-boundaries` mode.
The report also records the expanded source and generated QPPM byte fingerprints;
these identify the artifacts and are not semantic or resource certificates.
The report identifies the bodies responsible for every materialization boundary.
Both remaining call boundaries occur inside the recursive `unaryQROMSegCoh`;
expanding unrelated leaf gadgets does not resolve them.

| Evidence | Result and boundary |
|---|---|
| [Frame and helper tests](../../Reports/PSSPCTests.log) | Signed Pauli conjugation, coherent kickback amplitudes, both rotation signs, exact ordered certified-word selection, private allocation and mutation controls pass; shared source-effect tests additionally exercise literal-slot preservation and conservative refusal boundaries |
| [Actual-source generation](../../Reports/PSSPCGeneration.log) | Complete parametric source transformed and parsed; unresolved operations retained |
| [Exact regeneration](../../Reports/PSSPCCheck.log) | Shared stage reader compares the generated QPPM text exactly |
| [QEC generation](../../Reports/PSSPCQec.log) | Scoped primitive synthesis reaches ordinary distance-13 surface QEC; 124 layout obligations remain, seven rich table predicates are not carried through the current expression projection, and the existing conditional/AutoCCZ L4/L5 proof boundary remains |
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
Bounded quantification is supported by the existing requirement language. The
seven missing table predicates instead involve richer arithmetic and definitions
that the current projection does not transport. Global layout obligations are
copied onto gadgets, but this does not carry arbitrary source assumptions. A
complete audit must retain, separately certify, or explicitly leave open each
such assumption before admission.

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
prepare_beverland_psspc.exe FormalRV/Audit/Beverland2022/Beverland2022.prog --materialize-boundaries --scoped-synthesis -o FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --report FormalRV/Audit/Beverland2022/Resource/Reports/PSSPC.json
prepare_beverland_psspc.exe FormalRV/Audit/Beverland2022/Beverland2022.prog --materialize-boundaries --scoped-synthesis --check -o FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --report FormalRV/Audit/Beverland2022/Resource/Reports/PSSPC.json
prepare_qec.exe FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --code surface --distance 13 --requires -o FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qec
main.exe lower FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC --machine FormalRV/Audit/Beverland2022/Resource/Inputs/paper_ns_e4.machine --check
```

All program stages use the shared folder reader/writer. The source and canonical
root stages are not edited by this transformation.
