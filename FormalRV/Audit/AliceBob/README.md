# Alice & Bob (2026): Shor's algorithm compiled on cat qubits

**"22 593 qubits for RSA-2048 in 3.14 days" on superconducting cat qubits.** This audit targets
Pappalardo, Goudarzi, Hertz, Jacinto, Kroell, Schrottenloher, Shanahan, Gouzien, de La Vieuville
and Londe, [Shor's algorithm compiled on cat qubits, arXiv:2610.37839v1](https://arxiv.org/abs/2610.37839)
(IACR ePrint 2026/2665): Gidney 2025's residue arithmetic for RSA-2048 (Ekerå–Håstad with `s = 8`,
22,658 primes of 20 bits, a 33-bit accumulator) compiled to cat qubits, whose bit flips are assumed
absent, so that only phase flips are corrected. Two chips are estimated at a 1 µs error-correction
cycle, a 10 µs reaction time and a phase-flip probability `p_Z = 5·10⁻⁴`: repetition codes of
distance 15 (49,649 qubits, 2.67 days), and one LDPC-cat block `[5045, 1434, 16]` above a layer of
repetition codes of distance 13 (22,593 qubits, 3.14 days). The factories, the lookup and the
LDPC-cat error fit come from the companion paper
[arXiv:2610.37840](https://arxiv.org/abs/2610.37840).

**Audit status, 2026-11-17.** The repetition-cat chip has a program, its three lowered stages and a
VM-validated schedule. The LDPC-cat chip has its block, declared as a code, and a listing: the paper's access
to a heavy logical operator through a covering repetition code is a statement of the encoded stage
([design note](../../../docs/design/COVER_ACCESS_PROPOSAL.md)), and the program with its exponent and its
discrete-logarithm register on the block and its other registers on repetition blocks of distance 13 has a
VM-validated schedule on [a machine of the standard](Resource/Inputs/Standard_ldpc_cat/README.md), **11.57 days
a run on 23,619 qubits** (the paper: 7.84 hours a shot on 22,593, with every register in the block). The
schedule keeps the rule that two covers facing one data qubit are not alive together: the staged check
`cover-overlap` accepts the compile. The program, `AliceBob.prog`, is Gidney 2025's
residue arithmetic as `Gidney2025.prog` writes it, at the paper's parameters and with the paper's
exponent reduction, ending with Gidney 2025's Fourier readout; its listing holds CNOT gates, preparations
and X and Z readouts, and outside a cat qubit's operations only the rotations that prepare the readout's
phase gradient, which the paper does not specify. Its specifications state the semantic row and the
outcome of Gidney 2025's program on this one. In Lean the row holds at the source at the paper's point
under the paper's Assumption 2, the measurement-level stage is the pass chain's compilation of the source,
and at the paper's error rates a run gives the good pair with probability at least 0.1038 on the
repetition-cat chip's listing and at least 0.0227 on the LDPC-cat chip's, at most 9.64 and 44.06 expected
runs ([Semantic](Semantic/README.md)). On the
machine of the seven-audit standard the resource VM validates **23.44 days a run on 50,971 qubits**,
against the paper's 6.92 hours a shot on 49,649: the qubits are within 2.7%, the time is 81 times the
paper's, and the difference in time is our schedule of the lookups and adders, not a finding against
the paper. With more scheduling options and larger service capacities the same stages give 7.99 days.
The paper's own arithmetic is replayed and reproduces, its integer part is proved in Lean, and the
LDPC-cat block `[5045, 1434, 16]` is constructed with the paper's staircases and distance. Each stage of both chips has its runtime as a longest path under the paper's service times, and the expected attempts of every row are computed ([Runtime](Resource/Runtime/README.md)). The stored verdict of the paper point is re-executed by the point tool and reproduced ([receipts](Resource/Reports/Validation.md)). The chips' encoded stages are lowered from a second, cat-form measurement-level stage (`AliceBobCat.qppm`: every Toffoli the paper's cell), proved in Lean to be the pass chain's compilation of the source, to meet the program's row, and to give the same success bounds a run (finding A19).

[Resource findings](Resource/README.md) · [Semantic bindings](Semantic/README.md) · [All paper audits](../README.md)

## What the audit establishes

| Layer | Evidence |
|---|---|
| Paper model | The closed forms of the paper's Appendix C are replayed in OCaml from its stated inputs ([AuthorModel.json](Resource/Reports/AuthorModel.json)): calls times durations for the 24 operation rows, the two chip layouts, the effective volumes, the failure per shot and the criterion that selects the distances. Every published figure of the RSA-2048 estimate reproduces: 1,433 logical qubits, 756,299,054 Toffoli gates and 2,165,507,424 `\|i⟩` states per shot; 49,649 qubits, 24,926,790,112 cycles (6.92 h) and 2.67 days on the repetition-cat chip; 22,593 qubits, 28,227,082,456 cycles (7.84 h), a failure of 4.16% per shot, 9.60 shots and 3.14 days on the LDPC-cat chip; the scans over distances at both noise levels; the space-efficient variant (21,188 qubits, 8.08 days); the bit-flip times of 101 and 196 years. |
| Lean | The integer part of the replay as theorems on the forms written over `ℕ` ([Resource/Logical/PaperModel.lean](Resource/Logical/PaperModel.lean)): the counts, the physical qubits of both chips and the cycles of a shot, and in rational arithmetic the 7.84 hours, the 3.14 days and the LDPC layer's expected `9.8·10⁻³` logical errors per shot. |
| Codes | The LDPC-cat blocks are the cellular-automaton codes of Ruiz et al. ([arXiv:2401.09541](https://arxiv.org/abs/2401.09541), Table II), one weight-4 check shape per row. With the shapes read from that paper's figures, the codes of height 6, 7 and 8 have two logical qubits per column, and the least weight of a codeword of finite support on a strip of any width is 12, 16 and 22, the distances the paper uses (`alicebob_code_cases`). The block with open lateral boundary is built from the same shapes: the cells a logical operator reaches outside the strip are its staircases, and their widths and number are those of the paper's Table `tab:adder_ldpc_codes` at all three heights (4 and 5 columns, 26 qubits at height 7). [Resource/Inputs/LdpcCat.codes](Resource/Inputs/README.md) holds the headline's block `[[5045, 1434, 16]]`: 3,611 checks of weight at most 4, and per logical qubit a logical operator of weight one and one of weight 16 or 17. |
| Algorithm | [`AliceBob.prog/`](AliceBob.prog): the approximate modular exponentiation of the paper's Algorithm `alg:approx-modexp` at its parameters (22,658 primes of 20 bits, `n_e = 1280`, `w1 = 6`, `w3 = 3`, `w4 = 5`, `κ = 33`). ComputeExponent, ComputeResidue, AccumulateResidue and their inverses are the gadgets of [`Gidney2025.prog`](../Gidney2025/README.md), named by `use`; ReduceExponent is the paper's, on a window of `ℓ + 1` qubits (39 Toffoli gates a step). The oracle takes 824,182,422 Toffoli gates a run, the paper's rows with every correction applied (820,036,008) and 183 a prime for registers one qubit wider ([findings](Resource/README.md)). The program ends with the semiclassical Fourier readout of `Gidney2025.prog` on a phase gradient of 25 qubits, which the paper implements "as in" Gidney 2025 and leaves out of a shot: 30,672 more Toffoli gates and 29.8 s (findings A16, A17). Its specifications state the semantic rows of Gidney2025's program on this one, with the outcome of the readout; the `.qppm` prints the success and shots lines. In Lean, at the source: every row from the reduction loops to the top holds for the lowered program, and at the paper's point the outcome of the readout has probability at least 1/8 under the paper's Assumption 2 alone (`point_top_semantic_e2e`); the fault budget of a run is evaluated (`Λ ≤ 0.1851` over the standard listing's time, at least 0.1038 a run). The `requires` and the margin hold at that point (a kernel-checked witness of the 22,658 primes) and the lowered program is trace preserving (admission of the source). At the `.qppm`: the root stage is the Lean pass chain's compilation, it meets its printed specification, and a run gives the good pair with probability at least 0.1038 for a fault budget of at most 0.1851 (`success_at_point`), at most 9.64 runs. The chips run the cat-form stage `AliceBobCat.qppm`, which is the chain's compilation of the source and meets the same row (`cat_artifact_meets_spec_e2e`, every Toffoli's target proved clean), with the same bounds a run (`cat_success_at_point`, `ldpc_cat_success_at_point`; [Semantic](Semantic/README.md)). |
| Code catalog | [Resource/Inputs/RepetitionCat.codes](Resource/Inputs/README.md): the repetition blocks of distance 13, 15 and 17 in the frame conjugate to the paper's (X and Z renamed on every cat qubit), so that the paper's X-basis circuits are the Z-basis circuits FormalRV lowers. The blocks pass the code well-formedness gate and the certificate of a transversal CX between two blocks, and a joint Z-parity measurement of two blocks lowers to one merge of `d` rounds and, with the staged compiler's `cat-gates`, to a listing of CNOT gates and X and Z readouts (`alicebob_code_cases`). |
| Lowering | [`AliceBob.qppm/`](AliceBob.qppm), generated by `prepare_mapped_qppm AliceBob.prog --accx-open`: every Toffoli through one `\|AutoCCZ⟩` state, the form of the other audits' stages, which the Lean pass chain compiles and proves (joined md5 `4819be2f`). [`AliceBobCat.qppm/`](AliceBobCat.qppm), generated by `prepare_mapped_qppm AliceBobCat.prog --and-open` ([`AliceBobCat.prog/`](AliceBobCat.prog) is the header and `use AliceBob.prog`; joined md5 `91b71000`): the same program with every Toffoli the paper's cell, an AND into a clean qubit through one `\|CCZ⟩` and three `\|Y+⟩` states (the Toffoli form `TofAndOpen`, [design note](../../../docs/design/CCZ_SELECTION_PASS.md), section 8.17), and the form's Clifford rules. [`AliceBob.qec/`](AliceBob.qec), generated by `prepare_qec` from the cat-form stage: every merge is a product of one letter type on distance-15 repetition blocks, and every CNOT is transversal; `prepare_qec AliceBob.qppm --opt cat-cells` writes the same file. The LDPC-cat chip has the twins `AliceBobLdpcCat.prog`, `AliceBobLdpcCat.qppm`. The cell is correct only on a target in `\|0⟩`, which Lean proves for every Toffoli of the program (`source_ccx_clean`); what of the cat form is proved is in finding A19. |
| Listing and VM | [`AliceBob.sysprog/`](AliceBob.sysprog) on [the machine of the standard](Resource/Inputs/Standard/README.md): `RESOURCE_VALIDATED`, 2,025,009,740,062,490 ns (23.44 days a run), peak 50,971 qubits, 824,213,094 `\|CCZ⟩`, 5,576,140,721 `\|Y+⟩` and at most 9,175 `\|T⟩` states, with every guard taken. The listing's gates are CNOT and Hadamards that prepare `\|+⟩` on ancilla qubits, and in the rotations of the phase gradient `CZ` and `CY` (825,750 and 137,625 executions), which a cat qubit does not have (finding A17); the VM counts no S. A second point, [more scheduling options on larger service capacities](Resource/Inputs/Counterfactual_services/README.md): 7.99 days a run, peak 50,940 qubits. |
| Layer runtimes | [Resource/Runtime](Resource/Runtime/README.md): each stage's runtime as the longest path of its dependency graph under the paper's service times (a 1 µs cycle, a 10 µs reaction time, a surgery of 15 cycles, a `\|CxCxX⟩` state every 21 cycles), with no limit on factories or decoders, on a certificate the OCaml checker checks: 5.209 h for the program (×0.75 the paper's shot of 6.924 h), 27.478 h for `AliceBob.qppm` and 13.949 h for `AliceBob.qec` (×2.01 the paper's shot), against the listing's 23.44 days (×40.3 the encoded stage; [attribution](Resource/Reports/RUNTIME_ATTRIBUTION.md)). The services, bounds and gaps are Lean terms ([HierarchicalRuntime.lean](Resource/Runtime/HierarchicalRuntime.lean)). The paper point is [Resource/Reports/PaperPoint](Resource/Reports/PaperPoint/) ([receipts](Resource/Reports/Validation.md)). The LDPC-cat chip's stages have their rows too: 5.209 h, 28.744 h and 31.498 h for `AliceBobLdpc.qec`, four times the paper's shot of 7.841 h before any machine is fixed, since every access to the block holds the whole block for 16 rounds; the listing's 11.57 days are ×8.82 that row. Each row is an upper bound of its stage's longest path; two cuts of one stage into units differ by at most 0.34%. The expected-attempts table is computed for both chips with the proved success of one good pair, 1/8 a run, and the paper's error rates: at most 9.57 expected attempts and 224 days for a pair on the repetition-cat chip's listing, 43.77 and 506 days on the LDPC-cat chip's (the paper: nine samples in 9.24 and 9.60 shots, 2.67 and 3.14 days; [Runtime](Resource/Runtime/README.md#success-probability-row-by-row)). |
| LDPC-cat chip | **A listing on the block and repetition blocks of distance 13.** The paper's access to a heavy logical operator, a repetition code laid over the operator's support and one layer of CNOT gates, is the statement `transversal CX COVER X[rows]` of the encoded stage, with a certificate the staged compiler decides and fresh blocks of a declared code ([design note](../../../docs/design/COVER_ACCESS_PROPOSAL.md); option `cover-gates`). One measurement of a weight-17 operator through it validates at 62.7 µs; before the statement it was a canonical merge, one check qubit coupled to all 17 qubits a round, 104 µs, no claimed distance (finding A14). [`AliceBobLdpc.prog/`](AliceBobLdpc.prog) is the program under the header of this chip's repetition code (`code RepCat13 d=13`, `use AliceBob.prog`); [`AliceBobLdpc.qppm/`](AliceBobLdpc.qppm) and [`AliceBobLdpc.qec/`](AliceBobLdpc.qec) are generated from it, the exponent and the discrete-logarithm register (1,379 wires) on the block `[[5045, 1434, 16]]` and the other 307 wires on blocks of `RepCat13`: 52 covering statements, among them the word of ComputeExponent's lookup through one chain of 246 qubits and the cells of the register's adder through chains of 17. On [the machine of the standard for this chip](Resource/Inputs/Standard_ldpc_cat/README.md) the VM validates 999,704,798,731,295 ns, 11.57 days a run, on a peak of 23,619 qubits: 35 times the paper's shot of 7.84 hours, on 1,026 qubits more than its 22,593 (finding A15). An addition on the register in the block takes 60.7 ms where the paper has 1.30 ms; the block's round is 3.3 µs where the paper has 1. With the exponent alone on the block the same recipe gives [7.81 days on 22,571 qubits](Resource/Inputs/Counterfactual_exponent_block/README.md). The overlap rule of the access is the staged check `cover-overlap`, among the listing's options: it accepts the compile, 52 covers in 36 units, no two that may face one qubit alive at once. In Lean the chip's source and measurement-level stage hold the gadgets, the program, the printed row and the noise specification of the repetition-cat chip's (`LdpcStage`), so the semantic statements hold of them; at the paper's rates for this chip the locations of a run of the listing, a cycle of every block in each microsecond, give a fault budget of at most 1.7049 and the good pair with probability at least 0.0227 a run, at most 44.06 expected runs where the paper has 9.60 shots (`ldpc_budget`, `ldpc_success_at_point`; by the rounds the listing runs, at most 23.59; finding A20). No Lean module reads the encoded stage or the listing. |

## What the paper's figures rest on

These are the paper's own premises, as it states them; none is checked here. Sections and tables
are cited by their labels in the arXiv source.

| Premise | Where the paper states it |
|---|---|
| No bit flip during a shot: a bit-flip time of at least 101 years per qubit (196 on the repetition-cat chip) for a 10% budget per shot, more than eight orders of magnitude above the 15 s to 22 s measured under quantum control. An outer Elevator code relaxes this to about one hour at about 45,000 qubits; that figure scales the repetition-cat overhead, uses fits outside their simulated range, and no logical gate set exists for the code. | Secs. `sssec:bitflip_assumptions`, `ssec:elevator_code` |
| Logical error fits used far below the simulated rates: the repetition fit comes from simulations above `10⁻⁸` and is used at `5.7·10⁻¹⁴`; the LDPC-cat fit is anchored on 2 failures in 360,000 shots at `p = 0.45%` with its exponent fixed, decoded by integer programming. | Sec. `sec:C7-budget`; arXiv:2610.37840, Sec. `sec:ldpc_circuit_noise` |
| Several X-parity measurements in one lattice-surgery step ("simultaneous lattice surgery"), used by every adder step and by the fastest factory layout, cited as in preparation. | Secs. `sssec:adder_routing`, `ssec:factories` |
| Factory output errors `2.02·10⁻¹³` and `9.43·10⁻¹³` from logical-level density-matrix simulations of the companion paper. | Table `tab:adder_reference_factories` |
| A 10 µs reaction time, including for the 5,045-qubit LDPC-cat block. | Sec. `sssec:layout_connectivity` |
| Left out of a shot: register moves between subroutines (0.21%), the final inverse Fourier transform, timelike failures of the surgeries (about `10⁻⁴` per shot), and the measurement-based uncomputation inside phaseups. The routing of one long-range adder output is "not demonstrated"; its worst case adds 35 qubits. | Secs. `sec:ldpc-cat-a`, `sec:ldpc-cat-b`, `ssec:lookup_and_phaseup` |
| The chip as chiplets joined by inter-chip links, whose cost is out of scope. | Sec. `sssec:layout_connectivity` |
| 9.2 expected shots at `s = 8`, taken from Gidney 2025 (its Assumption 2). | Sec. `sec:full-modern` |

## Where the program is not the paper's circuit

| Difference | Effect |
|---|---|
| The add-back of each modular addition and each comparison are one qubit wider than the paper's rows (the cells of `Gidney2025.prog`). | 183 Toffoli gates a prime, 0.51% of the count |
| The lookup computes all `2^w` power products of its address on `2^w` wires, as `Gidney2025.prog` does; the paper's skew tree keeps `w − 1`. | 1,686 logical wires where the paper counts 1,433 logical qubits |
| A Hadamard is teleported through three `\|Y+⟩` states; the paper uses two `\|i⟩` states and a catalyst kept for the whole operation. The correction of an uncomputed AND takes three more when its record asks for it, and so does each CZ of a phaseup; the paper prepares a delayed-CZ or a `\|CZ⟩` state from two `\|i⟩` for each. | 5,575,938,264 `\|Y+⟩` states with every guard taken (six a Toffoli gate, three for each of the 210,279,936 CZ gates of the phaseups, 3,924 for preparations), against 2,165,507,424 `\|i⟩` |
| The two CNOT corrections of an AND run under their records; the paper chooses them after the fact through Bell pairs. | part of the 546 µs of an adder cell |
| A parity is one merge of `d` rounds through one ancilla qubit, with no routing code and no claimed fault distance; the paper measures several X-parities in one lattice-surgery step through routing repetition codes. | the schedule; no logical error rate is claimed here |
| The exponent and the mask are prepared by a Hadamard on `\|0⟩` (three `\|Y+⟩` each); a cat qubit prepares `\|+⟩` directly. | 3,924 `\|Y+⟩` states a run |
| The first quotient qubit of ReduceExponent is set aside by three CNOTs before ComputeResidue and brought back after its inverse, so that the seventh three-bit window of the 20-bit exponent reads a `\|0⟩`. | six CNOTs a prime |
| The machine's three factories are a pool; the paper has one `\|CxCxX⟩` and two `\|i⟩` factories. | the supply of states |

## Reproduce

From `compiler/`, with the compiler built ([compiler guide](../../../compiler/README.md)):

```text
dune exec analysis/system_sensitivity/alicebob_cases.exe
dune exec analysis/system_sensitivity/alicebob_code_cases.exe
dune exec analysis/system_sensitivity/export_alicebob.exe -- ../FormalRV/Audit/AliceBob/Resource/Reports/AuthorModel.json
dune test test
```

and, from the repository root, `lake build FormalRV.Targets.AliceBob`. The first test pins the
replay against the published figures and the program's Toffoli count, the second checks the codes,
and the exporter regenerates [AuthorModel.json](Resource/Reports/AuthorModel.json)
(`git diff --exit-code` on it is the comparison). The stages, the listing and the verdict:
[Resource/Inputs/Standard](Resource/Inputs/Standard/README.md); those of the LDPC-cat chip:
[Resource/Inputs/Standard_ldpc_cat](Resource/Inputs/Standard_ldpc_cat/README.md); the instance:
[Resource/Inputs/Instance](Resource/Inputs/Instance/README.md). The paper's source is read from
`Library/2610.37839` (arXiv e-print, not tracked).

Program stages here are folders; read their joined text through `scripts/program_sources.py`.
