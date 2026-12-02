# AliceBob: Shor's algorithm compiled on cat qubits, two chips through every layer

[FormalRV](../../../README.md) · [Paper audits](../README.md) · [Resource](Resource/README.md) · [Semantic](Semantic/README.md)

**Paper.** Pappalardo, Goudarzi, Hertz, Jacinto, Kroell, Schrottenloher, Shanahan, Gouzien, de La Vieuville and
Londe, [Shor's algorithm compiled on cat qubits, arXiv:2610.37839v1](https://arxiv.org/abs/2610.37839) (IACR
ePrint 2026/2665); the factories, the lookup and the LDPC-cat error fit come from the companion paper
[arXiv:2610.37840](https://arxiv.org/abs/2610.37840). Gidney 2025's residue arithmetic for RSA-2048
(Ekerå–Håstad with `s = 8`, 22,658 primes of 20 bits, a 33-bit accumulator) on cat qubits, whose bit flips are
assumed absent so that only phase flips are corrected, at a 1 µs cycle, a 10 µs reaction time and
`p_Z = 5·10⁻⁴`. The paper claims **22,593 qubits and 3.14 days** on an LDPC-cat chip (one block
`[5045, 1434, 16]` above repetition codes of distance 13) and 49,649 qubits and 2.67 days on a repetition-cat
chip (distance 15). Its days are nine useful samples: 9.60 shots of 7.84 hours and 9.24 shots of 6.92 hours.

**Result.** Both chips have a listing that the resource VM validates (`RESOURCE_VALIDATED`) on the machine of the
seven-audit standard, and a success bound per run proved in Lean at the paper's error rates:

| Chip | Paper | System (VM) | Success of a run (Lean) |
|---|---|---|---|
| LDPC-cat | 22,593 qubits, 7.84 h a shot, 3.14 days | **11.57 days a run on 23,619 qubits** ([verdict](Resource/Inputs/Standard_ldpc_cat/README.md)) | at least 0.0227, at most 44.06 expected runs (`ldpc_success_at_point`) |
| Repetition-cat | 49,649 qubits, 6.92 h a shot, 2.67 days | **23.44 days a run on 50,971 qubits** ([verdict](Resource/Inputs/Standard/README.md)) | at least 0.1038, at most 9.64 expected runs (`success_at_point`) |

A run's event is one Ekerå–Håstad good pair, proved at probability at least 1/8 at the source; the paper's
event is a useful sample, of which it needs nine, so the two are not the same count. The times are upper bounds
of our compiled schedule, not lower bounds on the paper's best schedule: with 18 more scheduling options and
larger service capacities the repetition-cat stages give
[7.99 days a run](Resource/Inputs/Counterfactual_services/README.md).

**State.** In Lean: the program's row holds at the source at the paper's point under the paper's Assumption 2
alone (`point_top_semantic_e2e`); the measurement-level stage, in the standard form and in the cat form the
chips are lowered from, is the pass chain's compilation of the source and meets that row
(`cat_artifact_meets_spec_e2e`, every Toffoli's target proved clean by `source_ccx_clean`); the fault budget and
success bound of a run are proved for both listings, with the listings' location counts as stated inputs
([Semantic](Semantic/README.md)). The paper's closed forms are
replayed in OCaml and reproduce every published figure; their integer part is proved in Lean. Validated: both
listings by the VM, and the paper point re-executed by the point tool ([receipts](Resource/Reports/Validation.md)).
Not checked: no Lean module reads the encoded stage or the listing; the paper's error fits, factories and absence
of bit flips are inputs.

## Gaps found

| Gap | Size | Cause | Evidence |
|---|---|---|---|
| LDPC-cat listing against the paper's shot | ×35.4 the time (11.57 days against 7.84 h), 1,026 more qubits | Each CNOT onto the block is a covering chain and 16 rounds of the whole block at 3.3 µs, one after another: an addition on the register in the block takes 60.7 ms where the paper has 1.30 ms. With the exponent alone on the block: [7.81 days on 22,571 qubits](Resource/Inputs/Counterfactual_exponent_block/README.md) | [A15](Resource/README.md#findings) |
| Repetition-cat listing against the paper's shot | ×81.2 the time (23.44 days against 6.92 h), qubits within 2.7% | Our schedule of the lookups and adders: a six-bit lookup takes 168 ms and an adder cell 546 µs, where the paper prepares a cell's states ahead and measures several parities in one surgery step | [A11](Resource/README.md#findings), [attribution](Resource/Reports/RUNTIME_ATTRIBUTION.md) |
| Fault budget over the listing's time | `Λ ≤ 1.7049` (LDPC-cat) and `≤ 0.1851` (repetition-cat), against 0.0648 and 0.0081 over the paper's shot | Idle blocks over the listing's length; on the LDPC-cat chip four fifths are the 307 wires kept on distance-13 blocks for the whole run | [A18, A20](Resource/README.md#findings) |
| Encoded stage before any machine | 31.50 h (LDPC-cat), four times the paper's shot of 7.84 h | Every access to the block holds the whole block for 16 rounds | [Runtime](Resource/Runtime/README.md#the-ldpc-cat-chip) |
| One access to a heavy logical operator | 62.7 µs where the paper counts 26 | The block's 16 rounds at 3.3 µs in our schedule of its weight-4 checks | [A14](Resource/README.md#findings) |
| Toffoli count | 756,299,054 printed, 820,036,008 with every correction applied | The paper counts each phase correction at one half, the probability that it is asked for | [A2](Resource/README.md#findings) |
| Fourier readout | 30,672 Toffoli gates and 29.8 s left out of a shot | The paper implements it "as in" Gidney 2025 and excludes it from `T_shot` | [A16](Resource/README.md#findings) |
| Phase-gradient preparation | 22 rotations finer than T, at most 9,175 `\|T⟩` states, `CZ` and `CY` gates a cat qubit does not have | The paper neglects it and gives no circuit | [A17](Resource/README.md#findings) |
| Cat qubit's Toffoli | The standard `.qppm` Toffoli is not a cat qubit's operation | A second, cat-form stage with the paper's cell, proved against the same row | [A19](Resource/README.md#findings) |
| Printed tables | Staircases of 11 and 15 qubits, not 13 each (22,589 qubits by the formula); a loose bound on Z-basis measurements (3.02 days by the paper's own formulas); one register counted two ways; rounded terms | Inconsistencies of the text | [A3–A5, A8, A9, A12, A13](Resource/README.md#findings) |

The paper's figures also rest on premises it states and nobody checks here: no bit flip during a shot (a
bit-flip time of at least 101 years, 196 on the repetition-cat chip, against 15 s to 22 s measured); error fits
used far below their simulated rates (the repetition fit from rates above `10⁻⁸` used at `5.7·10⁻¹⁴`, the
LDPC-cat fit anchored on 2 failures in 360,000 shots); several X-parity measurements in one lattice-surgery step,
cited as in preparation; factory output errors from logical-level simulations; a 10 µs reaction time for the
5,045-qubit block; register moves, timelike surgery failures and the inter-chip links left out of a shot; and
9.2 expected shots at `s = 8` taken from Gidney 2025. The program differs from the paper's circuit where the
paper gives no circuit or a different one: add-backs one qubit wider (183 Toffoli gates a prime), a lookup over
all `2^w` power products (1,686 logical wires against 1,433 logical qubits), a Hadamard teleported through three
`|Y+⟩` states where the paper uses two `|i⟩` states and a catalyst, corrections run under their records, and a
parity as one merge of `d` rounds with no routing code and no claimed fault distance.

## Layout

| Path | What it is |
|---|---|
| [`AliceBob.prog/`](AliceBob.prog) | The authored program under the repetition-cat header: Gidney 2025's gadgets (by `use`), the paper's exponent reduction and Gidney 2025's Fourier readout |
| [`AliceBob.qppm/`](AliceBob.qppm) | `prepare_mapped_qppm AliceBob.prog --accx-open`: every Toffoli through one `\|AutoCCZ⟩` state, the stage the Lean pass chain proves |
| [`AliceBobCat.prog/`](AliceBobCat.prog), [`AliceBobCat.qppm/`](AliceBobCat.qppm) | The cat form, `--and-open`: every Toffoli the paper's cell, an AND into a clean qubit through one `\|CCZ⟩` and three `\|Y+⟩` states |
| [`AliceBob.qec/`](AliceBob.qec) | `prepare_qec` of the cat form on distance-15 repetition blocks: merges of one letter type, transversal CNOTs |
| [`AliceBob.sysprog/`](AliceBob.sysprog) | The repetition-cat listing on the standard machine |
| [`AliceBobLdpc.prog/`](AliceBobLdpc.prog), [`.qppm/`](AliceBobLdpc.qppm), [`.qec/`](AliceBobLdpc.qec), [`AliceBobLdpcCat.prog/`](AliceBobLdpcCat.prog), [`AliceBobLdpcCat.qppm/`](AliceBobLdpcCat.qppm) | The same program under the LDPC-cat chip's header (`RepCat13`); its encoded stage places 1,379 wires on the block, with 52 covering statements. Its listing is in [`Resource/Inputs/Standard_ldpc_cat/`](Resource/Inputs/Standard_ldpc_cat/README.md) |
| [`Resource/`](Resource/README.md) | Findings A1–A20, the paper model ([AuthorModel.json](Resource/Reports/AuthorModel.json), [PaperModel.lean](Resource/Logical/PaperModel.lean)), the codes, the machines and verdicts, the layer runtimes |
| [`Semantic/`](Semantic/README.md) | The Lean proofs: the top statement, the pass chain's compilation, the clean Toffoli targets, the success bounds |

## Reproduce

From `compiler/`, with the compiler built ([compiler guide](../../../compiler/README.md)):

```
dune exec analysis/system_sensitivity/alicebob_cases.exe
dune exec analysis/system_sensitivity/alicebob_code_cases.exe
dune exec analysis/system_sensitivity/export_alicebob.exe -- ../FormalRV/Audit/AliceBob/Resource/Reports/AuthorModel.json
dune test test
```

The first pins the replay against the published figures and the program's Toffoli count, the second checks the
codes, and the exporter regenerates [AuthorModel.json](Resource/Reports/AuthorModel.json) (`git diff --exit-code`
on it is the comparison). From the repository root, `lake build FormalRV.Targets.AliceBob` builds the proofs. The
recipes of the stages, listings and verdicts are in [Inputs/Standard](Resource/Inputs/Standard/README.md) and
[Inputs/Standard_ldpc_cat](Resource/Inputs/Standard_ldpc_cat/README.md), the instance in
[Inputs/Instance](Resource/Inputs/Instance/README.md). The paper's source is read from `Library/2610.37839` (the
arXiv e-print, not tracked). Read the stage folders through `scripts/program_sources.py`.
