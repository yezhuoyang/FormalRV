# Paper audits

[FormalRV](../../README.md) · [Shared semantics](Semantic/README.md) · [Shared machine inputs](Resource/README.md) · [Shared gadgets](SharedGadgets/README.md) · [Compiler](../../compiler/README.md) · [VM](../../ftq_vm/README.md)

**Can a paper's algorithm, optimizations and machine assumptions be made into one checkable program?** Each
audit writes the paper's program in `.prog` with its specification, proves it in Lean, compiles it through
`.qppm` and `.qec` to a timed `.sysprog` listing on a machine built from the paper's own numbers, and has the
independent VM validate that listing. The expected-time bound combines the VM's runtime of one run with the
expected number of runs that Lean's success bound gives.

## Results of record

System-level results only: a layer that has no validated System schedule leaves the bound blank. Values are
those of the FormalRV paper (Tables I and II); each guide links its evidence.

| Audit | Main idea tested | Claimed | One run (VM) | Runs (Lean) | Expected-time bound |
|---|---|---|---|---|---|
| [Gidney–Ekerå 2021](GidneyEkera2021/README.md) | Windowed arithmetic, carry runways, reaction-limited execution | 20 M qubits, 8 h | 14.17 d on 17.7 M qubits | 1.7·10⁵ | **6,591 yr** |
| [Gidney 2025](Gidney2025/README.md) | Approximate residue arithmetic, yoked cold storage, cultivation | 897,864 qubits, 4.96 d | 6.75 d on 1.05 M qubits | 3.06 per useful sample | **185.7 d** (nine samples) |
| [Jacinto et al. 2026](Jacinto2026/README.md) | Networked surface-code processors, Gouzien–Sangouard arithmetic | 32.0 M qubits, 20 d 9 h | 45.09 d on 22.8 M qubits | 2.28 | **102.8 d** (single-machine reference) |
| [Alice & Bob 2026](AliceBob/README.md), LDPC-cat chip | Gidney 2025's arithmetic on cat qubits with phase-flip codes | 22,593 qubits, 3.14 d | 11.57 d on 23,619 qubits | 44.06 per sample | **12.6 yr** (nine samples) |
| Alice & Bob 2026, repetition chip | The same program on repetition-cat blocks | 49,649 qubits, 2.67 d | 23.44 d on 50,971 qubits | 9.64 per sample | **5.6 yr** (nine samples) |
| [Pinnacle 2026](Pinnacle/README.md) | Generalized-bicycle blocks, residue accumulation, concurrent state supply | 86,031 qubits, 54.08 h per run | 1,347 d on 83,596 qubits | 1.17 | **4.3 yr** (per frequency sample) |
| [Zhou et al. 2025](Zhou2025/README.md) | Transversal gates on reconfigurable atoms | 19.0 M qubits, 5.6 d per run | 9,019 d on 19.0 M qubits | 3,866 | **95,457 yr** |
| [Beverland et al. 2022](Beverland2022/README.md) | Measurement compilation and resource estimation | 8.72 M qubits, 17 h 43 min per run | 403.5 d on 3.12 M qubits | 2.5·10⁷ | **2.8·10⁷ yr** |
| [Cain–Xu 2026](CainXu2026/README.md) (Oratomic) | High-rate codes, parallel carry-lookahead arithmetic | ≈102,000 qubits, 97 d | 4,474 yr on 400,371 qubits (serial) | 3.4·10²⁵¹⁵⁶ | **1.5·10²⁵¹⁶⁰ yr** |
| [IonQ 2026](IonQ/README.md) | 256-bit elliptic-curve logarithm on trapped ions, cat-state measurements | 19,397 qubits, 25.7 d per run | no System schedule | ≤ 2.46 (logical program) | — |

A gap can belong to the paper, to our implementation, or to an interface between them that neither
specifies; each guide says which, and lists the premises a result rests on. **A slower compiled schedule
is not a lower bound on the paper's best possible schedule.**

## Why the gaps are large

Three mechanisms recur across the audits:

- **Work the estimate does not price.** One arithmetic step expands into measurements, corrections, state
  preparation, cleanup and protection while waiting; the compiled programs keep all of it.
- **Parallelism needs capacity.** Logically independent operations share code blocks, decoders, factories and
  bandwidth; a schedule must supply them together or wait. Gidney–Ekerå's schedule peaks at 12,077 concurrent
  decoder jobs and 2.23 TB/s of classical data.
- **Longer runs fail more often, exponentially.** Added operations and waiting add fault locations; the proved
  success bound falls as $`e^{-\Lambda}`$ with the fault exposure $`\Lambda`$, so the expected run count grows
  as $`e^{\Lambda}`$.

| Audit | One run, and what makes it longer |
|---|---|
| [Gidney–Ekerå 2021](GidneyEkera2021/README.md) | A run takes 14.2 d against the paper model's 5.05 h; the [gap table](GidneyEkera2021/Resource/README.md) names the causes (lookup hallways, layout moves, unlookup, reaction time). At distance 27 a run that long has a proved success bound of only 1 in 1.7·10⁵. |
| [Gidney 2025](Gidney2025/README.md) | 6.75 d per run against 12.07 h: arithmetic shares the machine with the maintenance of yoked cold storage. At most 3.06 runs per useful sample; nine samples. |
| [Jacinto et al. 2026](Jacinto2026/README.md) | 45.1 d per run on the single-machine reference, at most 2.28 runs. The network layer is not representable yet. |
| [Alice & Bob 2026](AliceBob/README.md) (LDPC-cat chip) | 11.57 d per run against 7.84 h: each access to a heavy logical operator of the `[[5045,1434,16]]` block passes through a covering chain and 16 rounds of the whole block. At most 44.06 runs per sample, nine samples. The repetition-code chip: 5.6 yr against 2.67 d. |
| [Pinnacle 2026](Pinnacle/README.md) | 1,347 d per run, 1.17 runs, per frequency sample. The compiled program keeps the Clifford work the estimator absorbs, and a compiled check round takes 5.0 µs against the 1 µs cycle. |
| [Zhou et al. 2025](Zhou2025/README.md) | 9,019 d per run: table fan-outs and AutoCCZ couplings are lattice surgery where the paper proposes GHZ-state protocols. At most 3,866 runs. The paper's stated additions alone need more CCZ states than it states for the whole program. |
| [Beverland et al. 2022](Beverland2022/README.md) | 404 d per run with the Clifford operations the estimator removes kept; at most 2.5·10⁷ runs. |
| [Cain–Xu 2026](CainXu2026/README.md) (Oratomic) | 4,474 yr per run: logical qubits inside a shared high-rate block are addressed one at a time (our serial reconstruction), and a run that long has a success bound of 1 in 3.4·10²⁵¹⁵⁶. |
| [IonQ 2026](IonQ/README.md) (256-bit ECDLP) | No System schedule yet, so no bound. The logical program has 40.49 M Toffolis (paper: 40.42 M) and, under named premises, succeeds with probability at least 0.4066 (paper: 40.7 %). The paper's factory cycle is 17.0 operation cycles where its transport rule gives at least 19.1; above 18.42 its supply criterion needs five CCZ factories, not four. |

## Studies that close a gap

These keep a paper's program (a `use` of its source, no copy) and change what the paper leaves free.

| Study | Change | Result |
|---|---|---|
| [GidneyEkera2021Fixed](GidneyEkera2021Fixed/README.md) | Distance 31, windows 3/3, eight runways, 31.5 M qubits by GE2021's per-tile rule, decode and factory scaled with the distance | 4.876 d per run (VM), success ≥ 0.9423 (Lean): ≤ 5.17 d |
| [Gidney2025Fixed](Gidney2025Fixed/README.md) | `s = 1` (one run recovers the logarithm), distances 27 and 13, 3.6 M qubits | 32.71 d per run, success ≥ 0.7796: ≤ 41.96 d |
| [IonQFixed](IonQFixed/README.md) | A point where the binary GCD is exact on every input | Window failure ≤ 1.08·10⁻⁴ with nothing assumed of the GCD; +73 % Toffolis, no listing |
| [CainXuFixedSmallerCode](CainXuFixedSmallerCode/README.md) | Cain–Xu's program on the canonical `[[468,36,20]]` lifted-product code, with certified parallel surgery windows | Windows certified and lowered; no VM verdict on the whole exponentiation |
| [CainXuFixedFixCode](CainXuFixedFixCode/README.md) | The paper's LP24 code with its canonical logical basis | Serial program 2,541 → 1,014 yr; windowed program lowered, no System result |
| [Textbook](Textbook/README.md) | Textbook Shor on the Gidney–Ekerå machine | Prices what the paper's arithmetic optimizations buy |

The construction of parallel surgery on canonical lifted-product codes is in
[CANONICAL_LP_SURGERY](../../docs/design/CANONICAL_LP_SURGERY.md); the audits were chosen with the
[literature survey](../../docs/reference/SHOR_RESOURCE_ESTIMATES.md).

## Evidence and what it establishes

| Evidence | What it establishes |
|---|---|
| Semantic proof (Lean) | The parsed program satisfies its stated contract, under its hypotheses |
| Compiler check | The emitted artifact passes the certificates the compiler reports |
| Resource VM acceptance | A second implementation checks the listing against the supplied machine and budgets, within its documented scope |
| Analytical model | A calculation or a hypothetical improvement, not an executed or admitted listing |

## Layout of an audit

Every audit folder has the same shape: the authored `.prog` and the generated stage folders (`.qppm`, `.qec`,
`.sysprog`) at its root, `Semantic/` for meaning, `Resource/` for cost, and a guide `README.md`. A program
stage is a folder with a `sources` build list; read it with the shared readers
([PROGRAM_STAGE_FOLDERS](../../docs/design/PROGRAM_STAGE_FOLDERS.md)), not with a suffix search. Shared
material: [semantic rules](Semantic/README.md), [machine inputs](Resource/README.md) and
[Gidney–Ekerå 2021's gadgets](SharedGadgets/README.md), which five audits `use`.

## Check

From the repository root:

```sh
lake build FormalRV.Targets.GidneyEkera2021   # one paper's proofs (one target per audit in FormalRV/Targets)
python3 scripts/check_audit_layout.py          # the layout rules above
```

Each guide gives the inputs and commands of its dated results; a fresh compilation uses today's compiler and
can differ from a stored run.
