# Paper audits

**Can the paper's algorithm, optimizations and machine assumptions be made into one checkable program?** Each audit follows the same route:

```mermaid
flowchart LR
  A[Paper + source program] --> B[Logical measurements]
  B --> C[Concrete error-correcting codes]
  C --> D[Timed system calls]
  D --> E[Independent resource VM]
  A --> F[Hoare proofs of specifications]
  B --> F
```

| Audit | Main idea being tested | Start here |
|---|---|---|
| Gidney–Ekerå 2021 | Windowed arithmetic, carry runways and reaction-limited execution | [Paper guide](GidneyEkera2021/README.md) |
| Gidney 2025 | Cheaper arithmetic with hot/cold storage | [Paper guide](Gidney2025/README.md) |
| Cain–Xu 2026 | High-rate codes and parallel carry-lookahead arithmetic | [Paper guide](CainXu2026/README.md) |
| Pinnacle 2026 (in progress) | GB-code architecture and residue accumulation; checked sparse code/gadget components, full pipeline open | [Implementation and remaining obligations](Pinnacle/README.md) |
| Beverland et al. 2022 (in progress) | Recycled-window arithmetic without carry runways; PSSPC and complete machine mapping open | [Paper guide](Beverland2022/README.md) |

One more study uses the same route in the other direction: [Textbook Shor on the Gidney–Ekerå machine](Textbook/README.md) keeps the architecture and replaces the algorithm by the textbook one, to show what the optimizations buy.

Construction studies close a gap instead of exposing one. [GidneyEkera2021Fixed](GidneyEkera2021Fixed/README.md) keeps Gidney–Ekerå's program (a `use` of `GE2021.prog`, no copy) and changes what its design leaves free: distance 31, windows 3/3, eight carry runways, and a 31.5 M-qubit machine by GE2021's own per-tile rule, whose decode (10 µs scaled by the cube of the distance) and factory cycle grow with the distance. The VM validates 4.876 days per run, and Lean proves a success of at least 0.9423 per run: at most 5.17 days expected, where GE2021's verified figure is 6,984 years. [Gidney2025Fixed](Gidney2025Fixed/README.md) keeps Gidney 2025's program the same way and changes the Ekerå–Håstad tradeoff to `s = 1` (one run recovers the logarithm), the distances to 27 hot and 13 inner yoked, and the machine to the paper's per-tile rule on a 3.6 M-qubit board, with the decode and the CCZ factory scaled with the distance: the VM validates 32.71 days per run and Lean proves a success of at least 0.7796 per run, at most 41.96 days expected, where Gidney2025's verified figure is 4.1 years. [IonQFixed](IonQFixed/README.md) keeps the IonQ audit's program (the same files) at a parameter point where its binary GCD is exact on every input: whole-register comparisons, registers as wide as the record's worst case, 513 steps. Lean proves that no input's record fails, so the failure rate of the windows is at most `1.08·10⁻⁴` with nothing assumed of the GCD (at the paper's point it rests on the paper's Monte Carlo estimate). It costs 2,084,340 Toffolis a point addition (+73 %) and 1,822 logical qubits (+21 %); there is no listing at either point.

Two further studies construct the parallel surgery that the Cain–Xu audit could not test, from the canonical lifted-product codes of Zheng, Zheng, Jiang and Xu ([arXiv:2607.28605](https://arxiv.org/abs/2607.28605); [the construction](../../docs/design/CANONICAL_LP_SURGERY.md)), and ask whether it is correct and passes through the chain (fault tolerance is not their question). [CainXuFixedSmallerCode](CainXuFixedSmallerCode/README.md) runs the unchanged Cain–Xu program on that paper's `[[468, 36, 20]]` code: a layer of twelve Toffolis in certified surgery windows is validated by the VM at 1.01 s on 162,276 qubits against 7.56 s serially, an 8-bit carry-lookahead adder at 12.9 s against 36.6 s. The whole program with windows (22,881 of them) is lowered, admitted by the surgery certificate, compared with its serial stage and compiled to a listing; the VM validates seven of its eight statements and, of the exponentiation, the unit it repeats; its walk of the whole exponentiation gave no verdict on the listing of 13 November (stopped at 16 GB of memory after 56.9 cpu-hours) and is not run on the one of 14 November, and an exponentiation of four multiplications with the same loops is validated. In that listing an addition of 2,086 bits takes 23.4 s against 7,690 s serially, one lookup with its addition and unlookup 66 s against 12,762 s, and the program 1.60 years against 205.4, on 9.3 million qubits against 1.47 million (the paper: 97 days on about 102,000 atoms). A fix-up of a Toffoli is the paper's since 14 November, one ancilla measured with the data when the outcome that selects it is 1, in a window whose products are each under a measured bit, which neither paper constructs; with the two-ancilla form before it the program took 1.76 years on 23.0 million qubits. The table's fan-outs are measured through the code's canonical extractor, the paper's gadget for a product of high weight, built without its thickening; until 11 November they were measured a bit at a time and the program took 218.9 years, until 12 November the table's addresses were written in one loop without windows (5.33 years), until 13 November the Toffoli layers of an addition followed one another (3.42 years), and with the fan-outs through a cat state it took 2.15 years. [CainXuFixedFixCode](CainXuFixedFixCode/README.md) keeps LP24 and gives it its canonical logical basis: the serial program falls from 2,541 to 1,014 years; with windows on the 1,456 canonical labels of a block, a layout the compiler checks, the same layer is validated by the VM at 1.31 s on 1,213,180 qubits against 14.2 s serially and the adder at 18.5 s against 69.9 s; the whole program is lowered, does its serial stage's operations, and stops at the memory of the certificate. A comparison of each windowed stage with its serial stage, added on 2026-11-10, found the first windowed adders to be wrong programs that the certificate, the compiler and the VM had passed; the pass is fixed and the receipts regenerated. Neither is a paper-level result: a window's measurement is certified on the ideal circuit.

Further audits started on 2026-10-17, chosen from the [literature survey](../../docs/reference/SHOR_AUDIT_LITERATURE_2026-10-17.md) for what the three above do not cover:

| Audit | Main idea being tested | Start here |
|---|---|---|
| Zhou et al. 2025 | Transversal gates on reconfigurable atoms, GE2021 arithmetic at new windows; logical layer, paper model, an encoded stage with transversal logical gates, a VM verdict at Table II's point (3,770 d against 5.6 d, attributed) and a success probability of at least 0.0304 per run | [Paper guide](Zhou2025/README.md) |
| Jacinto, Gouzien and Sangouard 2026 | Shor on networked surface-code processors with Gouzien–Sangouard arithmetic; logical program, monolithic lowering with a VM verdict at the monolithic column (37.2 d against 20 d 9 h, attributed), a success probability of at least 0.4966 per run, paper model; network layer not representable | [Paper guide](Jacinto2026/README.md) |
| Alice & Bob 2026 | Gidney 2025's residue arithmetic on cat qubits with phase-flip codes (repetition and LDPC-cat); paper model replayed (every published RSA-2048 figure reproduces) and the LDPC-cat codes' distances checked; the repetition-cat program compiled to a listing in a cat qubit's operations, VM-validated at 23.44 days a run on 50,971 qubits (the paper: 6.92 hours a shot on 49,649); the source program's top row proved in Lean at the paper's point under the paper's Assumption 2 (a good pair with probability at least 1/8); the `.qppm` pinned as the Lean pass chain's compilation, and a run of the listing at the paper's rates gives the good pair with probability at least 0.1038 (at most 9.64 runs); the same program on the LDPC-cat block `[[5045, 1434, 16]]` and repetition blocks of distance 13 (the exponent and the discrete-logarithm register on the block, the paper's access through covering chains), VM-validated at 11.57 days a run on 23,619 qubits (the paper: 7.84 hours a shot on 22,593), its schedule accepted by the overlap check of the access, at least 0.0227 a run at the paper's rates for that chip (at most 44.06 runs; the paper: 9.60 shots); the chips run a cat-form measurement-level stage (every Toffoli the paper's AND cell), proved to be the chain's compilation of the source, to meet the program's row with every Toffoli's target clean, and to give the same success bounds a run | [Paper guide](AliceBob/README.md) |
| IonQ 2026 (in progress) | Shor for a 256-bit elliptic-curve discrete logarithm on trapped ions with generalized-bicycle blocks measured through cat states; logical program authored, checked against the curve's group law on samples and compiled to logical measurements (40.49 M Toffolis against the paper's 40.42 M), paper model in Lean; cat-state measurement on one block or two in `.qec` with single measurements on the memory code validated by the VM; the program is not lowered onto the device | [Paper guide](IonQ/README.md) |

A gap can belong to the paper, our implementation, or an unresolved interface between them. **A slower compiled schedule is not a lower bound on the paper's best possible schedule.** Each guide distinguishes those cases and links conclusions to evidence.

## Evidence and verification

| Evidence | What it establishes |
|---|---|
| Semantic proof | The parsed program satisfies its stated contract, under its hypotheses. |
| Compiler check | The emitted artifact passes the particular compiler checks reported. |
| Resource VM acceptance | A second implementation checks the listing against the supplied machine and budgets, within its documented scope. |
| Analytical model | A calculation or hypothetical improvement; it is not an executed or admitted listing. |

The three established reconstruction folders have authored source, generated stage folders, a README and two branches: **Semantic** for meaning and **Resource** for cost. The two additions follow the same organization and have the same proof layers: a VM verdict at the paper point, the `.prog` → `.qppm` step proved with its spec transport and gadget rows, a success probability at the paper point, a Lean Toffoli count of the parsed source and a runtime attribution; the paper's network layer (Jacinto) and atom movement (Zhou) are not modelled. Pinnacle has a serial source family, generated logical stage and checked sparse QEC components, with full physical integration open; Beverland has an authored parametric source and logical/ordinary-surface artifacts, with PSSPC and machine inputs open. A program stage is a folder with a `sources` build list; use the [shared stage reader](../../scripts/program_sources.py), not a recursive suffix search. The [compiler](../../compiler/README.md) and [VM](../../ftq_vm/README.md) guides explain the checking boundaries.

## Reproduce a check

Run from the repository root after the [build prerequisites](../../README.md):

```powershell
python3 scripts/build/build_hoare.py --list
python3 scripts/regenerate_paper_listings.py --help
python3 scripts/check_audit_layout.py
```

These list source-binding modules selected for refresh, describe fresh candidate generation, and check repository layout. They do not establish a new resource result. Fresh compilation uses today's compiler and inputs; paper guides identify the saved inputs and logs for dated results.

[Shared machine inputs](Resource/PaperInputs/README.md), [shared semantic rules](Semantic/README.md), [the shared gadget library](SharedGadgets/README.md) (Gidney–Ekerå 2021's gadgets, which five audits `use`) and the [Textbook Shor proofs](Textbook/Semantic/README.md) support the audits. Older reviews remain provenance, not current completion certificates.
