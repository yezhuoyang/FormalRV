# Validation status

[Resource audit](../README.md) · [Runtime](../Runtime/README.md) · [Semantic evidence](../../Semantic/README.md)

## Milestones

Four of the eight milestones are complete. The same eight apply to Pinnacle. They measure what is implemented, not proof
coverage or confidence: the first three cover the authored source and its compiled stages, and complete fidelity to
the paper needs milestones 4 and 5 as well. A component result does not close a whole-paper milestone.

| Milestone | Status | Evidence or remaining work |
|---|---|---|
| 1. Current parameterized audit source accepted with imports resolved | Complete | The parameterized source is accepted; its equivalence to the unavailable original Rust/QIR trace is not established. |
| 2. Whole authored source compiled reproducibly to logical QPPM | Complete | `Beverland2022.qppm`: 195,674 bytes, md5 `3f0193cc`. |
| 3. Whole logical stage compiled to matching code-family QEC with parser readback | Complete | `Beverland2022.qec`: distance-13 surface code, single-tile `[[169,1,13]]` blocks, 1,973,180 bytes, md5 `6d6bcdcc`; the compiler reads its own output back before writing the stage. |
| 4. Paper-specific transformations, protocols and architecture implemented | Partial | The 73 loop-parametric Clifford quarter sites in 13 bodies stay as resource-charged capsules, reported as an over-count against the paper's free Cliffords, not eliminated. Open: two-tile packing, the fast-block measurement-ancilla region and extraction schedule, and k=2 preparation/readout preserving the spectator logical. |
| 5. Concrete target-point inputs and source/layout obligations admitted | Open | cm, nA, ehL and ten machine services are chosen by us ([`Inputs/Assumed`](../Inputs/Assumed/README.md)), which is a reported gap, not the paper's values. Some table predicates of the source contract have no `.qec` form, and the layout obligations are carried as `requires` or notes, not discharged. |
| 6. Complete paper System schedule generated and admitted | Open | At the assumed point the System stage writes the whole-program listing (`Beverland2022.sysprog`, md5 89745dfc, on the machine of the seven-audit standard; GE2021's System options without pipeline-loops) in report-only mode, so the compiler's listing checks are not run on it and it is not admitted; the point is ours, not the paper's. The listing is compiled by this stage's compiler before its merge of main (6dbba33b), whose control on the machine before the standard (`assumed_ns_e4.machine`) reproduces the listing of record of that machine (3ad8e8e4) byte for byte; main's staged compiler is not claimed to regenerate it. |
| 7. Independent resource VM validates the full-paper listing | Complete | The whole-program listing at the assumed point on the machine of the seven-audit standard (`Beverland2022.sysprog`, md5 89745dfc; [machine](../Inputs/Standard/README.md); single-tile surface d=13, each lookup table entry one fan-out merge) is RESOURCE_VALIDATED by the VM `0a2ebfcc` in strict `--require-specs` mode: D_sys 34,865,563,735,372,224 ns (403.5 days), peak 3,124,970 qubits of 8,720,000 (`Reports/HierarchicalRuntime/Beverland2022.system.json`). Caveats: the point is ours (milestone 5), the compiler wrote the listing in report-only mode (milestone 6), the Jones Toffoli helpers still execute their Clifford quarter rotations, and the classical-memory figures are hulled upper bounds (the verdict does not depend on them). |
| 8. Published resource point reproduced or discrepancy reconciled from the admitted full program | Open | No admitted full-program result to compare with the published target point. |

## What the result establishes about the languages

| Requirement | Evidence and remaining boundary |
|---|---|
| Parameterized algorithm and surface-code lowering | The complete authored source compiles through the logical, QEC and System stages. It is not the unavailable original Rust/QIR trace. |
| PSSPC transformation | The installed logical stage delegates every Toffoli to a four-T helper and transports Clifford frames; 73 static quarter-rotation sites remain, and two-tile packing is not implemented ([PSSPC](../Inputs/PSSPC/README.md)). |
| Contracts across stages | Readable requirements are carried on an entry gadget; the table predicates that have no `.qec` form are reported and not carried. |
| Whole machine and numerical target | The paper does not publish all algorithm inputs and machine services. Our values let the System stage run at an assumed point, which is not the paper's. |

One syntax addition was needed: the System language's negated guard `when ¬c[..]:`, for the outcome-0 branch of the
PSSPC rotation ([MachineSpectable.md](../../../../../MachineSpectable.md#guards-on-measurement-records)). The staged compiler
lowers it and the resource VM reads it; its Lean semantics is not written.

## Results at the assumed point

- **Runtime of each stage** ([Runtime](../Runtime/README.md)): 11.706 h for the program, 3,173.1 h for the `.qppm`,
  61.118 h for the `.qec` and 403.5 days for the System listing, against the paper's 17.717 h.
- **System listing** (`Beverland2022.sysprog`, md5 89745dfc): `RESOURCE_VALIDATED` by the independent VM in strict
  `--require-specs` mode, 34,865,563,735,372,224 ns and 3,124,970 of 8,720,000 qubits. The recipe, the binaries and
  the caveats are in [the System report](HierarchicalRuntime/Beverland2022.system.json).
- **Requests.** 0 CCZ-type states and 10,921,505,308 T states: four per source Toffoli plus 8,652,324 for the
  readout's rotations.
- **Success** ([`Beverland2022.success`](../Runtime/Beverland2022.success)): the paper's 2/3 is reproduced from its own
  inputs. Our rows take the paper's source success of 1; the proved bound is below.

## Source conditions

The source requires `Ninv < 2^(bits + cm)` and `2^(nA - ehL) <= (N - 1)//2` explicitly. The inverse congruence alone
does not imply the canonical range of the inverse, and the second condition keeps the table decoder's exponent offset
nonnegative. Neither transport nor generation proves that the inputs satisfy these conditions.

## Source success

`bv_source_success_at_assumed` ([Point.lean](../../Semantic/Composition/Point.lean)) is about the parsed program: at
`cm = 44`, `nA = 2048`, `ehL = 1024`, its noiseless channel reads an outcome recoverable by Ekerå's lattice step with
probability at least 0.9958. Its premises are the parsed `requires` and what they do not carry, all of it facts of
the paper's instance:

- `N = p·q` with distinct primes `p`, `q`, and the logarithm `d` with `2(d + 2^1024 + 1) = p + q` and `d < 2^1024`;
- no positive exponent below `2^2048 + d·(2^1024 - 1)` sends `g` to 1 modulo `N`.

Three things stay outside the theorem:

- The integer is the public RSA-2048 challenge modulus and the generator is 7 (Appendix F). `cm`, `nA` and `ehL` are our
  choice, because the paper does not state them.
- Faults. The paper's one-third execution-error budget is separate, and that its fault model describes our compiled run is
  not proved ([RerunOnFailure.lean](../Runtime/RerunOnFailure.lean)).
- The classical search over candidates, the factor test and the retry are not part of the program.
