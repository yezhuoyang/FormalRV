# `.qppm` → `.qec`: the pass chain

[Documentation guide](../README.md) · [Compiler](../../compiler/README.md) ·
[Lean proofs](../../FormalRV/Compile/Passes/README.md) · [`.prog` → `.qppm`](PROG_TO_QPPM_PASSES.md) ·
[`.qec` → `.sysprog`](QEC_TO_SYS_PASSES.md) · [`.qec` grammar](../../FormalRV/QParamQEC/README.md)

The second compiler stage turns a program of Pauli-product measurements (`.qppm`) into a program over
encoded blocks (`.qec`): each logical measurement becomes a merge, extraction rounds, decodes and a split.
The executable is `prepare_qec`. The stage is a chain of small passes, so that each pass has one job, one
OCaml file and one Lean theorem, and so that an optimization is a separate pass with its own name.
This document is the reference of that chain and of its optional passes. The folders and the main theorems
are indexed in the [Lean README](../../FormalRV/Compile/Passes/README.md), which this text does not repeat.

## 1. The command

```
prepare_qec input.qppm --code NAME --distance D [--layout FILE] [--wires-per-block N]
            [--codes-from FILE.qec|FILE.codes] [--specialize NAME=NAT] [--point FILE]
            [--opt NAME]... [--requires] [--entry-contract] [--closed-program] [--r1] -o out.qec
```

| Argument | Meaning |
|---|---|
| `--code`, `--distance` | The code of the data blocks. The declared distance must equal the requested one. |
| `--codes-from` | A catalog of declared codes. A declaration that conflicts with another is refused. |
| `--layout` | Places ranges of logical wires on several code families (§8.1). |
| `--wires-per-block N` | Uses only logical qubits `0 … N-1` of each data block; `N` is at most the code's `k`. |
| `--specialize NAME=NAT` | Fixes a program parameter; the output covers that value only. |
| `--point FILE` | Parameter values that some optional passes read. The output still carries the parameters. |
| `--requires` | Carries the readable `requires` clauses of the specification to the lowered gadgets. |
| `--entry-contract` | Wraps the program body in an entry gadget that carries the program's clauses; implies `--requires`. |
| `--closed-program` | Keeps only the gadgets that the program reaches. |
| `--opt NAME` | Selects one optional pass (§8.5). Without arguments, `prepare_qec` prints the list. |
| `--r1` | Forces the older rule table R1 (§8.7). |

The command prints which lowering ran, and a status line for each part of it that has no Lean proof. It
compiles; it certifies neither meaning nor resources.

`prepare_qec` refuses the whole program, and writes no file, when

- admission fails: a duplicate name, a name with the reserved prefix `rv_`, or a gadget that reads a scalar
  that its caller would capture;
- a statement has no rule: a unitary gate, a rotation without a resource assignment, a coherent frame;
- a read cannot be resolved: a port with no reaching preparation, a port that may alias another one;
- a recursion is outside the contract: at most two self calls, each at rank `r - 1`, in loops of constant count;
- `reset-read` is selected and the condition on its records is not proved at some place;
- the code is not well formed, or an input file changes while the command runs;
- an option is unknown. `--select-record-writers` and `--zero-on-skip` are refused by name (§8.8).

The printed output is parsed again before the command succeeds.

## 2. The chain

```
.qppm ─S0 parse─ S1 admit ─ S2 hygiene ─ S3 desugar ─ S4 select ─ (VQEC passes) ─ S5 order
      ─ S6 resolve ─ S7 allocate ─ S8 assemble → .qec
```

| Pass | Job | OCaml (`compiler/lib/qppm_to_qec/` unless a path is given) | Lean (`FormalRV/Compile/Passes/` unless a path is given) |
|---|---|---|---|
| S0 parse | Text to syntax tree | `lib/syntax/qppm_parse.ml` | `Compile/Artifact/ArtifactRead`: `source`, `target` |
| S1 admit | Names, scopes, the selected code | `qppm_admission.ml` | Recomputed by `validateProgram` |
| S2 hygiene (L2) | Renames binders that a caller could capture | `qppm_hygiene.ml` | `Hygiene`: `hygieneOK`, `eval_hygiene` |
| S3 desugar (L3) | Three abbreviations to the core language | `lower_desugar.ml` | `Desugar`: `desugars_iff`, `eval_sound` |
| S4 select (L4) | Core language to VQEC: one protocol request per leaf | `lower_select.ml` | `Select/`: `select_iff`, `soundL` |
| VQEC passes | Optional fusions, then port readouts | `lower_fuse.ml`, `lower_readout.ml` | `Fuse/FusePassSoundL`: `fusePass_sound`; `Readout/ReadoutPassL`: `vevalL_readoutPass` |
| S5 order | Callees before callers; the recursion contract | `lower_passes.ml` (`order`), `recursive_contract.ml` | `Validate/Validate`: `recOK_sound`, `checkGadgets_sound` |
| S6 resolve | VQEC to VQECᴿ: each read names its definition | `lower_resolve.ml` | `Layout/LayoutSplitM`: `resolve_sound` |
| S7 allocate | VQECᴿ to `.qec`: storage in four namespaces | `lower_alloc.ml` | `Layout/LayoutSplitM`: `alloc_sound`; `Layout/LayoutMainM`: `lays_simK` |
| S8 assemble | Declarations, headers, capacity checks | `lower_passes.ml` (`assemble`) | `Validate/Validate`: `ledger_sound_program` |

S5 runs after S4 because a call in the dead arm of an `if` with a constant condition is never lowered, and
VQEC marks those arms. S6 and S7 together are the layout pass L5 of the Lean rules.

The composition is `compile_sound` (`EndToEnd/EndToEnd`) for one data family and `compile_sound_frontPasses`
(`EndToEnd/EndToEndPassesM`) for a family table with the optional VQEC passes: the emitted program, run
statement by statement on an encoded state, simulates the source program on the source's view of that state.

### 2.1 VQEC

VQEC (`lower_ir.ml`; Lean `VProg`, `VLeaf`) keeps loops, branches, guards and calls. Its leaves are requests:
measure, prepare, rotate, frame, conditional frame. Two things have already been decided in it:

- a data operand is `family[block][logical]`, and a source ancilla is a port with its source name;
- an `embed` is gone: its offset is folded into the data base, which a call passes as `rv_database`.

VQEC names no helper qubit, no syndrome bit and no classical band. An optional fusion is therefore a rewrite
of leaves that cannot disturb storage.

## 3. The rules

Each pass is given twice in Lean: as an inductive judgement, over which the proofs go, and as a function, which
runs. A theorem proves that the two agree. A construct outside a pass has no rule, and the OCaml refuses it.

### 3.1 L3: desugaring

```
measure Z q[a] -> c[b]            ⟶  the Pauli-product measurement of Z q[a]       D-Meas
for x in [a,b) headfirst: s       ⟶  for x in [a,b): s                             D-ForH
g(e…) @ shift(o)                  ⟶  embed o (g(e…) @ id)                          D-Place
```

Every other constructor has a congruence rule, except a negated guard, which is kept whole. `D-Place` requires
that `o` does not mention the binder of the placement map. `Desugar.eval_sound` proves that the source meaning
is unchanged, for every gadget library and every call budget.

### 3.2 L4: instruction selection

A data wire at base `δ` and offset `e` becomes block `(δ+e) / k`, logical qubit `(δ+e) mod k` of its family.
Structure is kept by congruence. The rules with content are these.

| Rule | Condition |
|---|---|
| `forRange`, `forRangeDown` | The loop binder does not occur in the data base `δ`. |
| `embed` | The offset is added to `δ`; no statement is printed. |
| `call` | The placement is the identity; `δ` becomes the callee's `rv_database`. |
| `condFrame` | A guard around one frame is one conditional frame. |
| `measP`, `frameP`, `prepMagic`, `ppmRot` | One request each, operands mapped. |

`soundL` (`Select/SelectLayout`) proves that the meaning of the selected program equals the source meaning. Its
hypotheses are that no source name is reserved and that every wire lies in a family of the layout.

**The template theorem.** A measurement request is realized by the eight-statement block `alloc`,
`prepare |+>`, `alloc`, `merge`, `extract`, `decode`, `decode`, `split`. `surgeryBlock_measures`
(`SurgeryTemplate`) proves, from the meaning of the single statements, that in branch `b` the block leaves
`M_b ρ M_b` with `M_b = (I + (-1)^b P)/2`, writes `b` in every connection bit and releases the helper qubit.
`surgeryBlock_measures_code` (`CodeModel`) is the instance for a declared stabilizer code.

### 3.3 L5: layout

The judgement `Lays` (`Layout/LayoutRules`; over a family table `Layout/LayoutRulesM`) maps a state to a state.
The state holds the cursors of the four namespaces, the list of record and port bindings, newest first, and the
counter of merged blocks. Three rules of thumb describe it.

- **Fresh storage.** A request takes its bands at the cursors and advances them. A loop body is laid out once,
  at `cursor + trip × W`, where the pitch `W` bounds one trip. A call reserves the callee's summary.
- **Last writer.** A read scans the bindings from the newest. A provably different slot is skipped, the same
  slot answers, and anything else refuses. After a guard, a branch or a loop, a slot that the body may write
  is a barrier.
- **Names.** Emitted binders are reserved names, so no source expression can capture them.

`lays_simK` proves that every derivation simulates its source, and `run_sound` (`Layout/LayoutCallM`) extends
this through calls and recursion.

## 4. The meaning of a `.qec` program

`QecSemantics` gives every `.qec` statement its own meaning. The surgery block is not a primitive: that it
measures a logical product is the theorem of §3.2. A run state holds the density matrix of all blocks with one
helper qubit, the classical and syndrome registers, the status of the open seam, and the source record register.

- The code enters only through a `Model`: the matrices of the logical products and the stabilizers of a block.
- Measurements are projective, and `decode` applies no correction. Noise, decoder accuracy and the fidelity of
  magic states are outside this semantics.
- Each preparation of a port defines a new logical-ancilla block that is never defined again. The source state
  is a view of the encoded state (`WireView`): retired blocks are traced out, live blocks are read at their
  source ports.

## 5. What is proved, and what is checked

A theorem about the rules says nothing about one printed file. A claim about a file rests on three things.

| Claim | How it is established |
|---|---|
| The rules are sound | Lean theorems, once for all programs (§2). |
| The printed file is the output of the rules | `validateProgram`, a decidable check of the source and printed pair; `compile_sound_program` turns `true` into the theorem. `validateHygienic` does the same against the renamed source. |
| The hypotheses hold at a parameter point | `operandsB` (the operands fit the register) and `qokB` (the declared code represents the printed targets) are computations. The theorems are `compile_sound_certified` and `compile_sound_certified_hygienic`, and `compile_sound_certifiedM` over a family table. |
| The code is a code | A `CertifiedCodeBlock.Certificate`, checked in Lean. |

The printed resource bounds have their own certificate: `ledger_sound_program` proves that the allocations of a
validated program stay inside its declared registers.

Small programs carry these certificates in the kernel: the modules `Passes*` of
[`Examples/CompilerExport`](../../FormalRV/Examples/CompilerExport/README.md) cover measurements, loops,
calls, ports, recursion, rotations and the source record register, and
[`Examples/DJ/CompiledMeansSource.lean`](../../FormalRV/Examples/DJ/CompiledMeansSource.lean) composes this
stage with the `.prog` → `.qppm` stage. The `.qec` stages of the paper audits have no kernel certificate of
this form.

**What Lean covers.** The default chain, several code families, and the options `fuse-cx`, `fuse-cz`,
`fuse-cx-pair`, `fuse-hcxh`, `fuse-h`, `fuse-ccz`, `fuse-toffoli` and `dead-port-read`. Outside the rules are a
record parity (`parity m[d] <- …`), a negated guard (`when !m[…]`), the state `|AutoCCZ>`, and every other
option of §8.5 unless its row says otherwise. The compiler lowers the first three by default, and the validator
refuses a program that contains them.

## 6. An example

The primer's gadget [`kickbackCX`](../../FormalRV/Examples/Primer/primer.qppm/kickbackCX.qppm) is one
`CX(ctl, tgt)`: three quarter rotations, each through one `|Y+>` port. The first is

```
  prepare |Y+> -> anc[0]
  measure Z q[ctl] X q[tgt] Z anc[0] -> m[0]
  measure X anc[0] -> m[1]
  when m[0]:
    frame Z q[ctl] X q[tgt]
  when m[1]:
    frame Z q[ctl] X q[tgt]
```

Its `.qec` text ([`kickbackCX.qec`](../../FormalRV/Examples/Primer/primer.qec/kickbackCX.qec)) starts with the
delivery of the port and the surgery block of the three-body product:

```
  alloc LogicalAncilla[0,1)
  prepare |Y+> -> LogicalAncilla[0,1)
  alloc ancilla[0,1)
  prepare |+> -> ancilla[0,1)
  alloc ancilla[1,7)
  merged3 LogicDataMerged0 = merge Z[LogicData[ctl + rv_database][0]] X[LogicData[rv_database + tgt][0]] Z[LogicalAncilla[0][0]] with …
```

The whole gadget has six merges. With `--opt fuse-cx` a `CX` has two merges and no `|Y+>`: a helper block in
`|+>` is measured with `Z` of the control, then with `X` of the target, and is read out.

## 7. Checks

```sh
cd compiler && dune test                                   # all tests, the pass tests of §8.5 included
compiler/_build/default/tools/r1_corpus_oracle.exe DIR --chain [--opt NAME]...   # chain and R1, byte for byte
lake build FormalRV.Compile.Passes.EndToEnd.EndToEnd FormalRV.Compile.Passes.Certify.Certify
```

The surgery circuits are also executed on small codes and compared with the ideal instrument
(`compiler/test/qppm_to_qec/fused_cx.ml`, `compiler/test/qppm_to_qec/surgery_semantics.ml`).

## 8. Details of layout, and the optional passes

### 8.1 Several code families

A layout file places ranges of logical wires on code families. An operand then resolves through the layout to
one family, block and logical qubit. A gadget whose footprint lies in one family is placed there
(`data_footprint.ml`), and a gadget that two families need is copied once per family (`clone_by_family.ml`; Lean
`ClonePass.eval_rename`).

In Lean, the rules over a family table are the general ones, and one family is the one-row table
(`SingleFamily/`). `compile_soundM_multi` gives the theorem for one certified code per family, and
`validateProgram` of `Validate/ValidateM` with `compile_sound_certifiedM` gives the check of a printed program.
`prepare_qec` prints "not verified end to end" for a layout, because it does not run that validator.
See [MULTICODE_LAYOUT.md](MULTICODE_LAYOUT.md).

### 8.3 VQECᴿ

VQECᴿ (`lower_ssa.ml`; Lean `Allocation/Resolved`) is VQEC in which every read names its definition. The first
column is what a read can name; a definition is the outcome of a labeled leaf, moved by the operations through
which it leaves its scope.

| Definition | Meaning |
|---|---|
| leaf label | The outcome of one measurement or readout |
| `Lift` | The outcome after its loop: the last trip, or the trip an index names |
| `At` | The outcome at a given trip |
| `Rename` | The binder of an exported loop renamed at a call |
| `Via` | The outcome exported by a call |
| source cell | The slot of the source record register (§8.8) |
| `Need`, refusal | Reads that S7 raises when its walk reaches them |

It still names no band and no block, so resolution can be proved without arithmetic on storage.

### 8.4 Resolution and allocation

S6 decides which definition each read names. S7 gives each definition storage and prints the read. The only
state of S6 is the list of bindings; the only state of S7 is the four cursors: syndrome bits, physical
ancillas, logical-ancilla blocks and records.

| Fact | Lean |
|---|---|
| S6 as a function meets its rules | `resolve_sound` (`Layout/LayoutSplitM`) |
| S7 as a function meets its rules | `alloc_sound` (`Layout/LayoutSplitM`) |
| Route A: a resolution followed by an allocation is a derivation of `Lays` | `lays_of_resolves` (`Layout/LayoutBridgeM`) |
| A loop pitch bounds every trip | `extremes_sound` (`Layout/LayoutPitch`) |
| The recorded allocations stay in the declared registers | `ledger_sound` (`Allocation/AllocationSoundM`) |

Route A reuses the soundness of `Lays`, so S6 and S7 need no simulation proof of their own. Validation through
the two functions is `validateProgramSplit` with `compile_sound_program_split`
(`Layout/LayoutSplitValidateM`).

A self-recursive gadget is allocated twice: once against a stub of itself with no storage, which measures one
level, and once against the solved recurrence. Where the per-trip width has no exact bound, S7 uses a
conservative pitch and `prepare_qec` reports it.

### 8.5 Optional passes

Every pass below is off unless `--opt NAME` selects it. The registry is
[`optional_passes.ml`](../../compiler/lib/qppm_to_qec/optional_passes.ml). The order in which the passes run is
fixed by `prepare_qec`, not by the command line. A pass meets a program part that it does not cover in one of
two ways: it *refuses* (the command fails) or it *leaves* the part as it was and prints why.

The older environment variables `FORMALRV_<NAME>` still select passes and are reported as deprecated.
Three facts hold for all tables:

- A pass changes cost and keeps the program's channel. The approximate ones are `synth-rotations`,
  `gradient-readout`, `case-rotations` and `ancilla-rotations`; the bound is in their rows.
- "Test" names the file in `compiler/test/`. A dash means that no test selects the pass by itself.
- Rows without a Lean entry have no Lean theorem.

#### Source rewrites (`.qppm` → `.qppm`, `compiler/lib/qppm_passes/`)

These run before selection. The module has the name of the option unless the row says otherwise.

| Option | What it does | Needs, refuses or leaves | Test |
|---|---|---|---|
| `cat-cells` | Reads back the standard Toffoli form and selects it again in the cat form ([CCZ_SELECTION_PASS.md](CCZ_SELECTION_PASS.md)) | Refuses a body that is not the allocator's standard form, by name and line, also a body already in the cat form. Does not check that the target of each Toffoli is `\|0>`. | `cat_cells` |
| `root-inline` | Replaces the calls of the program body by their bodies, `FORMALRV_ROOT_INLINE_DEPTH` levels (default 1) | Leaves a call without a definition, a self call, a call that would capture a binder, and one whose body names `anc` or `m` directly | `root_inline` |
| `semiclassical-readout` | Reads a coherent inverse Fourier transform bit by bit, each controlled phase guarded by earlier outcomes | Fires on the recognized shape only | `semiclassical_readout` |
| `recycle-exponent` | Prepares, uses and reads each exponent window on the same wires | With `semiclassical-readout`; the readout must have its own `X` frame | `semiclassical_readout` |
| `drop-read-copies` | Drops the coherent copy of an outcome | With `semiclassical-readout`; only onto wires that nothing else names | `semiclassical_readout` |
| `gradient-readout` | Turns the guarded rotations of a readout into one addition onto a phase gradient | Needs the program's gadget `relocAdder`, else leaves the file. Drops rotations deeper than the gradient. | `record_fanout` |
| `case-rotations` | One rotation per bit, chosen by a case over the last eight outcomes | Approximate: drops the deeper rotations | `case_rotations` |
| `ancilla-rotations` | Runs a synthesized Z rotation on a fresh ancilla and teleports it onto its wire | Approximate where the words are; adds two wires per level and two more (66 for 32 levels) | `ancilla_rotations` |
| `synth-rotations` | Adds one gadget per depth that holds a certified Clifford+T word (`Rotation_synthesis`) | Exact up to depth 3, words for depths 4 to 32, the empty word beyond; refuses a rotation outside this table. Lean `ctPolicy` certifies the words. | `rotation_synthesis` |
| `zone-to-use` | Gives an address zone that all windows share the size of one window | Needs `--point`, else refuses | `zone_to_use` |
| `compact-layout` | Gives registers only the wires they touch and reuses wires after a reset | Needs `--point`, else refuses. Leaves the program if a wire does not move with its register. | `compact_layout` |
| `rank-copies` | Turns a recursion of known rank into one gadget per level | Needs `--point`; refuses a self call that does not lower the rank | `rank_copies` |
| `shape-copies` | Copies a gadget per value of a formal that a loop bound reads | Needs `--point`; refuses more than 256 copies; leaves a call whose value is not a number | `compose_interactions`, `rank_copies` |
| `window-copies` | Copies a gadget for the values that its calls pass, where the surgery windows need them | Needs `--point` and a code from `--codes-from` with a `symmetry`, else refuses | `split_residues` |
| `clone-by-value` | Copies a gadget per closed address expression, unrolls literal loops of at most 16 trips (`split_residues.ml`) | — | `split_residues` |
| `clone-fan-widths` | Copies a gadget per literal fan-out width (`split_residues.ml`) | — | `seam_rounds` |
| `split-residues` | Turns a choice by `e mod k` into copies and unrolled loops | Refuses above the limits `FORMALRV_SPLIT_MAX_COPIES` and `FORMALRV_SPLIT_MAX_UNROLLED` | `split_residues` |
| `literal-choices` | Takes the arm of a choice whose condition is a number (`split_residues.ml`) | With a pass that copies gadgets | `split_residues` |
| `split-conditions` | Splits a loop at the threshold of a conditional index | Leaves other conditions | `split_conditions` |
| `loops-from-zero` | A loop that starts at another index, as `for i <= j < n`, or that counts down, counts up from zero | — | `qec/loops_and_wires` |
| `wires-in-range` | Writes a wire that leaves the register only on trips that do not run, as in `for i < 4: if i < 3: q[i+1]`, modulo its greatest value plus one, and a difference such as `q[i-1-j]` without a part below zero; drops a loop or an arm that never runs | Needs numbers for the width and the loops, else leaves the file; leaves an index that needs more than 200,000 trips | `qec/loops_and_wires` |
| `written-out` | Writes every trip of a loop, the arm of an `if` that is taken, and a copy of a gadget for each list of arguments. The Python package compiles a program so when a later stage refuses it with its loops. | Needs numbers for the loops and arguments, else leaves the file, as it does above 4,000 statements | `qec/loops_and_wires` |
| `stream-z` | Runs work that reads a cold logical qubit only in Z on a hot scratch copy | Needs a layout with a `stream-to` line; leaves a run that touches the scratch range. Lean `stream_sound` (`StreamZ/OnePair`). | `stream_z` |
| `toggle-fold` | Turns a CNOT right before an X readout of its target into a Z frame on its control | Leaves other CNOTs | `toggle_fold` |
| `grid-layers` | Runs a diagonal grid of trips as layers of independent trips | Leaves a nest that does not match | `grid_layers` |
| `merge-grids` | Joins two phase grids on the same wires; its guards are the XOR of both tables | Leaves other pairs | `phase_tables` |
| `pending-release` | Keeps the phase corrections of a release for the next phase table on the same address | Leaves an index that is not proved equal | `phase_tables` |
| `defer-fixups` | Moves a CZ fix-up into a later phase grid | Leaves it if an operation in between has an X factor on its wires | `phase_tables` |
| `parallel-copies` | Lets the CNOT trips of a nest that touch different wires start together | A scheduling hint, checked on sample values; the resource VM judges the schedule | `phase_tables` |
| `half-lookup` | Runs a table lookup over two half products with one more AND per entry that needs both | Refuses an unexpected template | `phase_tables` |
| `interleave-carry` | Runs the four sweeps of Draper's carry tree as two interleaved ones, which halves the layers | Leaves other trees | `interleave_carry` |
| `pair-levels` | Makes the two levels of an interleaved trip one gadget (`interleave_carry.ml`) | With `interleave-carry`; leaves a level that is not one loop of measurements, preparations and frames | `interleave_carry` |
| `carry-ahead` | Runs the last CNOTs of a ripple trip after the next trip's body | Refused together with `pipeline-carry`; leaves other shapes | `carry_ahead` |
| `carry-fold` | Folds the carry CNOT of a measured Gidney adder into the next cell | Leaves other adders | `carry_fold` |
| `read-frames` | Gives an X readout without a correction the frame pair that `reset-read` recognizes | — | `carry_fold` |
| `pauli-autoccz` | Replaces seven π/8 rotations on products of three commuting axes by one `\|AutoCCZ>` | Leaves other groups | `pauli_autoccz` |
| `clifford-frames` | Keeps unconditional quarter rotations as a compile-time Clifford frame ([CLIFFORD_FRAME_PBC.md](CLIFFORD_FRAME_PBC.md)) | Leaves a body in which two wires cannot be told apart. Lean proves the matrix identities only (`Descent/Passes/FrameConjugation`). | `clifford_frames` |
| `frame-families` | Carries frames across loops and joins (`clifford_frames.ml`) | — | `frame_families` |
| `frame-contracts` | A gadget exports the frame that it leaves (`clifford_frames.ml`) | With `clifford-frames` or `frame-families` | `frame_families` |
| `frame-entries` | A gadget gets a copy conjugated by the incoming frame, at most four (`clifford_frames.ml`) | With `frame-contracts` | `frame_families` |
| `record-frames` | A record-guarded quarter rotation joins a run-time frame inside its body | At most four guarded elements per operation, else the rotation is executed | `record_frames` |

#### Rewrites during selection and allocation (VQEC, `lower_fuse.ml`, `lower_readout.ml`)

The chain applies the fusions in this order: `fuse-toffoli`, `reset-read`, `block-frames`, `fuse-ccz`,
`fuse-hcxh`, `fuse-cx-pair`, `fuse-cx` and `fuse-cz`, `fuse-h`, `record-fanout`, `fuse-fanout`, `cover-fanout`,
and then `dead-port-read`. A pattern that does not match is left.

| Option | What it does | Condition | Lean or test |
|---|---|---|---|
| `fuse-cx`, `fuse-cz`, `fuse-cx-pair`, `fuse-hcxh`, `fuse-h` | Clifford patterns through one helper block (§8.11) | Record slots pairwise distinct | Lean `fusePass_sound`; tests `fuse_cx_order`, `fused_cx` |
| `fuse-ccz`, `fuse-toffoli` | One `\|CCZ>` for seven `\|T>` injections (§8.12) | Records pairwise separated | Lean `simK_ccz`, `simK_toffoli` |
| `fuse-fanout` | A loop of guarded CNOTs with one control is one fan-out CNOT (§8.11) | Control free of the binder; a bit-test guard | Rules and simulation in Lean, no validator; test `fuse_fanout_chain` |
| `dead-port-read` | Reads a port block out transversally (§8.10) | One port factor, prepared in the same trip | Lean `vevalL_readoutPass`, `simK_readout` |
| `port-read-any-k` | Allows that readout for `k > 1`, where a port uses logical qubit 0 of its own block | With `dead-port-read` or a fusion | — |
| `gadget-read` | Reads the helper block of a fusion transversally under a layout too | With a layout | `fuse_fanout_chain` |
| `reset-read` | H, a Z readout and the conditional flip become a transversal X readout and a reset | `k = 1` and a uniform positive logical X. The records of other loop trips must be distinct: `Reset_read_check` proves it from the `requires`, else the output is refused. | `reset_read_check` |
| `reset-read-linear` | Accepts records that differ by a nonzero constant | With `reset-read` | `reset_read_linear` |
| `reset-read-transported` | Accepts the order X readout, guarded Z flip, H | With `reset-read` | `reset_read_check` |
| `record-fanout` | A row of CZs or CNOTs from one control, each under its own parity, is the parities and one product with selected factors | Rows of that shape only | `record_fanout` |
| `block-frames` | Composes a quarter rotation on one block into the block's run-time Clifford frame | With a layout and `cat-measure` | `cat_measure_pass` |
| `transversal-cx` | A fused CX between two data blocks is `transversal CX` and extraction rounds | A certified gate and `k = 1` | `transversal_cx_chain` |
| `cover-gates`, `cover-fanout` | Reaches a logical X row through a block laid over its support ([COVER_ACCESS_PROPOSAL.md](COVER_ACCESS_PROPOSAL.md)) | A logical row that is a product of X alone; `cover-fanout` needs `cover-gates` | `cover_gates`, `cover_lowering` |
| `ccz-twist` | Absorbs the CZ fix-ups of a fused CCZ into readouts whose basis a record selects | R1 only; with `fuse-ccz` or `fuse-toffoli` | — |
| `autoccz` | The fused CCZ consumes `\|AutoCCZ>` | R1 only; `k = 1` and uniform positive logicals, else the plain `\|CCZ>` is kept | `optional_passes` |
| `transversal-gates`, `transversal-s`, `transversal-autoccz`, `transversal-ghz` | Certified transversal gates in place of merges ([TRANSVERSAL_GATES.md](TRANSVERSAL_GATES.md)) | R1 only | `transversal_gates`, `transversal_s` |

#### Rewrites of the encoded program (`.qec` → `.qec`)

| Option | What it does | Needs, refuses or leaves | Test |
|---|---|---|---|
| `merge-batches` | Joins adjacent surgeries on commuting products that share a block into one `mergebatch` | Leaves other neighbors | `merge_batches` |
| `boundary-contacts` | Also joins products that touch a shared block with different Paulis | With `merge-batches`; the products must commute | `boundary_contacts` |
| `defer-frames` | Moves the frame updates of a loop to a loop after it | Leaves them if a later operation does not commute or a later trip writes their records | `defer_frames` |
| `factory-ancillas` | Takes the `\|+>` ancilla of a fix-up from the consumed `\|CCZ>` blocks | Leaves other ancillas | `factory_ancillas` |
| `prefetch-magic` | Moves a gadget's first magic request to its callers (`magic_in`) | Leaves a gadget whose callers cannot all provide it (`Qec_magic_in.validate`) | `prefetch_magic` |
| `prefetch-requests` | Also when statements come before the request | With `prefetch-magic` | `prefetch_ahead` |
| `cat-measure` | Measures each logical product with a cat state (`cat_measure_pass.ml`; [CAT_STATE_BLOCKS_PROPOSAL.md](CAT_STATE_BLOCKS_PROPOSAL.md)) | Chain only. Refuses a code without a `cat` declaration, a product on more than three blocks, a record-selected product | `cat_measure_pass` |
| `batch` | Runs the three twisted readouts of a CCZ as one `mergebatch` | R1 only; with `ccz-twist` | — |
| `parallel-toffoli` | Marks independent fused Toffolis as parallel | R1 only | `optional_passes` |
| `uniform-fixups` | Runs the data measurements of a CZ fix-up whether or not it is needed | R1 only; with `fuse-ccz` or `fuse-toffoli` | `surgery_windows` |
| `pipeline-carry` | Turns a loop that carries one block into teleported trips (`lib/qppm_to_qec/spacelike_pass.ml`) | R1 only | `spacelike_trips` |
| `site-bounds` | Proves more facts about the wires at a call site (`site_facts.ml`) | With a layout | `multicode_layout` |
| `family-extents` | Prints the upper end of a placed gadget's footprint as a `requires` clause | With a layout | `family_extents` |
| `merge-phase` | A merge extracts only the check phase of period one of a block that declares phases | With a layout | `merge_phase` |
| `placed-requires` | Carries a specification's placement variable as `rv_database` | With `--requires` | `placed_requires` |
| `specialize-requires` | Reads a specialized parameter as its value in a carried clause | With `--requires` and `--specialize` | `specialize_requires` |

#### Surgery windows (`surgery_windows_pass.ml`)

These options measure several products of a loop in one merged code. The construction and its certificates are
in [CANONICAL_LP_SURGERY.md](CANONICAL_LP_SURGERY.md). Every window is checked by `Qec_surgery_certificate`,
and `compiler/bin/window_trace.ml` compares a windowed program with its serial form. A group of products that
does not qualify stays serial. All of them except `merge-windows`, `literal-families` and `literal-base` need
`surgery-windows`. The tests are `surgery_windows`, `lp_windows` and `cat_labels`.

| Option | What it does | Condition |
|---|---|---|
| `surgery-windows` | One window per block for a loop whose labels fill whole orbits of the code's symmetry | Literal loop, independent trips |
| `window-completion` | Completes a touched orbit with dummy ports | Two-body products |
| `lp-windows` | A window for any set of labels, by a thickened surgery gadget (`FORMALRV_LP_LAYERS`, `FORMALRV_LP_COPIES`) | A code with a canonical logical basis; leaves a product with a Y factor or a label in two factors |
| `window-runs` | Prints the windows of repeating blocks as one loop | With `lp-windows` |
| `unroll-levels` | Writes a short loop out trip by trip when a level index is in an exponent or an inner bound | At most `FORMALRV_UNROLL_LEVELS_MAX` trips (default 64) |
| `commuting-groups` | Cuts a loop into the loops of its groups where all statements across the cut commute | No common operand, or the same Pauli letter on it |
| `source-stores` | Also cuts a loop that stores into a source register | With `commuting-groups`; every trip uses its own cell |
| `data-first` | Orders the groups: preparations, groups on data wires, groups on fresh blocks, frames | Moves a group only past groups that it commutes with |
| `port-lanes` | Lays out the fresh blocks of all trips lane by lane | Blocks allocated together and named one at a time |
| `trip-bodies` | Keeps consecutive groups without data wires in one loop body | Independent trips |
| `magic-chunks` | Cuts a loop into loops of at most `FORMALRV_MAGIC_CHUNK_SIZE` magic requests | Refuses when the size is not set |
| `joint-windows` | One window for two consecutive loops on one data block | With `lp-windows`; the loops share no wire, fresh block or band |
| `masked-fixups` | Writes a fix-up's products under its outcome as a selector | With `lp-windows`, without `uniform-fixups` |
| `shared-ports` | Trips whose products are on the same data blocks share one fresh block | With `lp-windows` |
| `trip-outcomes` | Puts the outcome bits of one product group in one band, in trip order | With `lp-windows` |
| `merge-windows` | One window for a product group outside a loop | Literal factors, a code without a symmetry |
| `literal-families`, `literal-base` | Write data blocks without `rv_database` in family merges, or everywhere | Every call passes the base through from 0 |

### 8.7 The production lowering: the chain or R1

`Qec_lowering` chooses the lowering. The chain compiles every program unless an option that only R1 implements
is selected (`r1_only`: `ccz-twist`, `autoccz`, `batch`, `parallel-toffoli`, `uniform-fixups`,
`pipeline-carry`, `transversal-gates`, `transversal-s`, `transversal-autoccz`, `transversal-ghz`). R1
(`rules1.ml`) is one recursive walk that does all jobs at once. It has file-by-file validators in Lean
([PASS_ARCHITECTURE.md](../../FormalRV/Compile/PASS_ARCHITECTURE.md)), but no soundness theorem for all
inputs.

On inputs that both accept, the two lowerings print the same bytes, by default and for each chain option;
`compiler/tools/r1_corpus_oracle.exe DIR --chain` checks a folder. There are two deliberate differences:

- with `fuse-h`, the chain writes each parity correction as two frames; one frame with two selectors, which R1
  writes, fires only when both are one;
- with `fuse-cx`, `fuse-cx-pair` and `fuse-toffoli` together, R1 also fuses a CX with the negative quarter that
  a fused Toffoli leaves.

A quarter-rotation triple fuses to a CX in the order `Z_c X_t`, `Z_c`, `X_t`. With `fuse-cx-pair` the order
`Z_c`, `Z_c X_t`, `X_t` fuses as well, to the same output (`compiler/test/qppm_to_qec/fuse_cx_order.ml`).

### 8.8 Reads whose last writer is not known

A guard or a branch can leave open which statement wrote a record last. The lowering does not choose. If the
program reads such a slot, the whole source register is kept: every write stores its outcome,
`source c[i] <- c[lo,hi)`, and the read names the cell. This is sound for every run, because the cell holds the
last value written. `keptRegs` in `Validate/Validate` computes the set of kept registers for the Lean check.

The options `--select-record-writers` and `--zero-on-skip`, which answered such a read under an assumption, are
refused.

### 8.10 `dead-port-read`

A port is measured last in X or in Z and never used again. The default lowering merges its block with a helper
qubit; the option reads the block out transversally instead. Each physical qubit of the logical representative
is measured, and the outcome is the parity of the band.

The option fires when

- the measurement has one factor, on a port, in X or in Z;
- the logical representative of that kind is positive and has one Pauli letter on its support;
- the code has `k = 1`, or `port-read-any-k` is selected;
- the port was prepared in the same loop trip. A port prepared before a loop is measured again by the next trip.

A later use of the port is refused: the layout rule puts a barrier on it. In Lean the rewrite changes no meaning
(`vevalL_readoutPass`), and the readout template is sound: `readout_observes` (`Readout/ReadoutTemplate`) and
`simK_readout` (`Layout/LayoutSoundM`), with `simK_readoutStore` when the source register is kept.

### 8.11 Fusions of Clifford gates

The first compiler writes a Clifford gate as quarter rotations through `|Y+>` ports. A fusion recognizes the
whole group of leaves and replaces it by a surgery gadget through one helper block in `|+>`.

| Option | Pattern | Leaves | Lean simulation (`Layout/`) |
|---|---|---|---|
| `fuse-cx`, `fuse-cz` | Three quarters of a CX or a CZ | 17 | `simK_fused` |
| `fuse-hcxh` | H on the target, CX, H on the target | 47 | `simK_fusedH` |
| `fuse-h` | Three quarters Z, X, Z or X, Z, X on one wire | 15 | `simK_had` |
| `fuse-cx-pair` | Two CNOTs from one control whose Z quarters have merged into a frame | 23 | `simK_fusedPair` |

A fused leaf means its original leaves, so the pass is exact by definition (`fusePass_sound`); what has to be
proved is the new layout, which is the simulation theorem of the row. The helper block needs `|+>`, which `.qec`
prints as `prepare |+> -> LogicalAncilla[…]`.

A fusion fires when the leaves of the pattern are adjacent and its record slots are provably distinct. `fuse-cz`
also requires two different data factors. The fused gadget does not write the records and the ports of the
pattern. In Lean they become barriers, and the registers of the records must not be kept (§8.8), so a later read
of such a record has no derivation. The OCaml binds nothing and does not test for a later read: it relies on the
first compiler, which reads a record only inside the group that writes it.

**`fuse-fanout`.** The pattern is a loop

```
for v in [lo, hi):  if guard(v):  CX(c, t(v))
```

in which the control `c` does not depend on `v`. The gadget prepares one helper block, measures `Z` of the
control with it, measures it with the product of all selected targets in one merge over the family, and reads it
out. Every trip's corrections come from the same three outcomes.

- The guard must be a test of one bit of a mask, `mask / 2^v % 2`, or the same with the bits reversed. The
  product statement prints it as `if mask=…[…]`. A loop with another guard is not fused.
- Under a layout, the family of the targets must have the code of the helper blocks.
- The statement `extract` covers every block of the family range, selected or not. The simulation therefore
  needs the obligation `FanOK` (`Fuse/FanObligation`): these blocks lie on wires of the layout and obey one
  locality law of the code. A program without a fan-out satisfies it (`fanOK_of_noFan`).

In Lean, the reader accepts the printed form, the layout rules are `Lays.fanArm` and `Lays.fan`, and
`simulates_fanArm` and `simulates_fan` (`Layout/PrintedFanBlock`) prove them. The functions `derive`, `resolve`
and `alloc` and the Lean `fusePass` have no fan-out case. `validateProgram` therefore does not accept a program
compiled with `fuse-fanout`, and such a program is covered by the rule and by tests, not by a certificate.

### 8.12 `fuse-ccz` and `fuse-toffoli`

A Toffoli of the `.prog` source becomes seven `|T>` injections, on `Z_a`, `Z_b`, `Z_c`, the three pairs and the
triple. `fuse-ccz` replaces them by the teleportation of one `|CCZ>`: three products `Z_a Z`, `Z_b Z`, `Z_c Z`
with the three ports, three X readouts of the ports, and corrections by the outcomes: a CZ where one product
outcome is 1, a Z where two are 1.

`fuse-toffoli` recognizes the Toffoli around it, `[Q(Z_t)] Q(X_t) Z_t CCZ(a,b,t) Q(X_t) [Q(Z_t)]` with `Q` a
quarter rotation, and couples the target port in X in place of the four quarters. A bracketed quarter is absent
when a neighboring gate absorbed it; the pass then adds a negative quarter `Q(Z_t)⁻¹`.

Both need the record slots of the pattern pairwise separated. A group that fails this is left as seven
injections. The algebra is in `Ccz/CczAlgebra` and `Toffoli/ToffoliAlgebra`,
and the simulations are `simK_ccz` (`Ccz/CczSoundM`) and `simK_toffoli` (`Toffoli/ToffoliSoundM`).

The first compiler can also select the `|CCZ>` or `|AutoCCZ>` form itself
([CCZ_SELECTION_PASS.md](CCZ_SELECTION_PASS.md)). A `.qppm` program compiled that way has no such pattern.

## 9. Limits

- All theorems are about ideal operations. They give no logical error rate and no fault-tolerant distance.
- An optional pass outside the list in §5 is checked by tests only.
- The byte comparison with R1 is a test over a corpus, not a proof.
- `Lays` and the Lean validator refuse what they have no rule for; they never accept with a warning.
