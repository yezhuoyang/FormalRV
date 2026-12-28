# Cold storage: codes with check phases, their maintenance, and streamed reads

[Documentation guide](../README.md) · [Layouts of several codes](MULTICODE_LAYOUT.md) ·
[Gidney 2025 audit](../../FormalRV/Audit/Gidney2025/README.md) ·
[Machine reference](../../MachineSpectable.md)

Gidney 2025 (arXiv:2505.15917) keeps the exponent register of a factoring program in cold storage. Small
surface-code patches hold it, and an outer parity-check code over the patches protects it; such storage is
called yoked. The checks of the patches are measured in every round and the outer checks once in thousands of
rounds, so the storage is dense only if the two sets of checks have different periods. A computation reads a
stored qubit through a copy in a hot patch. This document describes the four general features that such a
memory needs. None of them is specific to one paper.

## 3. The four parts

| Part | What it adds | Where |
|---|---|---|
| P1 | named check phases on a code, each with a period | `.qec` |
| P2 | layouts with symbolic wire ranges, and `.sysprog` stages with several codes | `prepare_qec --layout`, `qec_sys_staged` |
| P3 | one maintenance contract for each phase | `.sysprog`, resource VM |
| P4 | reads of a cold qubit through a hot copy | `prepare_qec --opt stream-z` |

### P1. Check phases on a code declaration

A code in the `codes:` section can divide its checks into phases. From
`compiler/test/fixtures/yoked/YokedSurface2D_d3_w4.qec`, a code of 16 patches of distance 3:

```text
    phase inner every 1 checks [0,128)
    phase outer every 312 checks [128,142)
```

The period counts rounds and can be an expression over the program's parameters. The phases must tile the
declared checks in order (`Code.check_wf`). An extraction selects one phase:

```text
  extract LogicData[0][0] phase=outer rounds=rounds using ancilla[128*rounds,142*rounds)
    -> syndrome[128*rounds,142*rounds)
```

Without `phase=` an extraction measures every declared check. A code without phases means the same as before.
A phase that the code does not declare is an error, and the message names the declared ones.

A phase says which checks are measured and how often. It adds no claim about the distance of the code at that
period.

### P2. Layouts with symbolic ranges

The registers of a paper program have symbolic widths, so a layout takes expressions over the program's
parameters. This is a layout of the Gidney 2025 audit
(`FormalRV/Audit/Gidney2025/Resource/Inputs/PaperMachine_q1M/gidney2025.layout`):

```text
Hot1 surface d=25 wires=[0, expBase)
Cold YokedSurface2D_d11_w16 d=44 wires=[expBase, expBase + m) stream-to=Hot2[accBase - 6, accBase)
Hot2 surface d=25 wires=[expBase + m, top)
```

The syntax and the refusals are in [MULTICODE_LAYOUT.md](MULTICODE_LAYOUT.md). A gadget must lie in one family
for every call. `Data_footprint` computes the wires that each gadget can touch and gives it a family.

In the staged compiler to `.sysprog`, each family has its own region of physical qubits, and each code has its
own round helpers and maintenance contracts (`compiler/lib/qec_to_sys/sysc_admit.ml`).

### P3. Maintenance per phase

Idle blocks are kept alive by a maintenance service that the resource VM charges. A `.sysprog` file states its
price in contracts:

| Contract | Charged |
|---|---|
| `spec maintenance` | in every round, one round of the first phase of period 1, or of all checks if the code has no phases |
| `spec maintenance.PHASE` | one round of the phase, of length `round`, in every `period` |
| `spec maintenance@CODE`, `spec maintenance@CODE.PHASE` | the same for one code of a file with several; `blocks` is the number of its blocks, and `logical_ancilla: 1` marks the code of the encoded ancillas |

Phases can fall into the same round. The capacity checks therefore take, for each block, the sum of the
measure qubits and service loads of the base contract and of every phase. This is an upper bound. The VM
charges every contract with such a name or refuses the file; none is ignored. The refusal codes are
`MAINTENANCE`, `SPEC_FIELD` and `MISSING_SPEC`.

The staged compiler derives each contract from the compiled round of that phase. It refuses background
maintenance of a phased code that has no phase of period 1, and it refuses the machine field `idle_period`
together with phases or with several codes.

### P4. Streaming

A table lookup uses its address qubits only as controls in the Z basis. Such a read does not need the stored
qubit itself. The option `--opt stream-z` (`compiler/lib/qppm_passes/stream_z.ml`) rewrites it into

```text
split_z c -> h ;  the read with Z_c replaced by Z_h ;  erase_z_branch c <- h
```

where `c` is the cold wire and `h` a wire of a scratch range. `split_z` makes a Z-correlated copy and
`erase_z_branch` removes it; see [Correlated logical
streaming](MULTICODE_LAYOUT.md#correlated-logical-streaming). The cold block then takes part in two joint
measurements and in none of the operations of the read.

The attribute `stream-to=T` of a layout line marks a family as cold and names the scratch range: a family, or
a range of wires of one family. It can be repeated for several hot families. The pass handles two kinds of
read:

- **a run of statements** in one sequence that uses one cold wire, only as Z, and at least one hot wire;
- **a gadget call** whose cold wires follow one pattern and are read only as Z. The call is relocated so that
  all its wires lie in the hot family.

Each cold wire takes three fresh records. The pass keeps the original read, and reports the reason, when the
cold wire is written or read in another basis, when the pattern is not a single one, and when the read is in a
loop whose binder ends in `__par`, because its parallel trips would share the scratch wire. The program must
not touch the scratch range anywhere else. A bound that the pass cannot prove becomes a `requires` condition
of the program or gadget.

`stream_sound` (`FormalRV/Compile/Passes/StreamZ/OnePair.lean`) proves the first kind: with the three fresh
records traced out, the rewritten window equals the original window followed by a reset of `h` to `|+>`, for
every state. The reason is that every statement of the window commutes with the product of `Z_c` and `Z_h`,
which `split_z` fixes to +1. `stream_sound_call` proves the second kind from a contract of the callee, and
`stream_sound_loop` and `stream_sound_call_loop` (`WindowsAndLoops.lean`) lift both through loops.

## 5. The yoked code of Gidney 2025, moves, and what Lean covers

**The code.** `scripts/generators/make_yoked_code.py D_IN W OUT.qec` writes the declaration, with its checks,
logical operators and phases, for an odd inner distance and a width divisible by 4.

| Item | Value | Source |
|---|---|---|
| Inner code | rotated surface code, d = 11 | Gidney 2025, figure of the yoked storage costs |
| Patches in a block | 256, a 16 × 16 array | the same |
| Outer code | two-dimensional parity-check code `[[w², w² − 4w + 2, 4]]`, here `[[256, 194, 4]]` | arXiv:2312.04522 |
| Outer checks | X on each column and row, Z on pairs of columns and rows with permuted supports, 4w − 2 independent | the same |
| Outer period | 25·d·w + 4d = 4444 rounds | the same |
| Distance | 11 · 4 = 44, the product of the two | concatenation of CSS codes |

With `--workspace` the block also holds the extra row and column of patches through which the outer checks are
measured; the name of the code then ends in `_ws`. The audit uses this form. The paper gives 430 physical
qubits for each stored logical qubit and a logical error rate of 1e-15 per round. Both are fitted figures of
the paper. The audit computes its own footprint from the declared block and uses the error rate only as a
stated hypothesis.

**Moves.** A cold qubit that a span of statements uses in several bases cannot be read through a copy. For it
`stream-z` moves the qubit to the scratch wire, runs the span there and moves it back, with three records for
each move. If the span ends by measuring the qubit in the Z basis and nothing later touches it, there is no
move back. The compiler does not see the callers of a gadget, so it reports the condition that no caller reads
the qubit again. `FormalRV/Compile/Passes/MoveSound.lean` proves `move_out_sound`, `move_back_sound`, and for
a whole span `move_span_consumed` and `move_span_back`.

**Copies per family.** A gadget that is called on registers of two families gets one copy for each
(`clone_by_family.ml`), since a placed gadget names one family.

**Blocks that are not full.** The 1280 exponent qubits do not fill the last block.
`FormalRV/Compile/Passes/PadK.lean` treats the unused logical qubits as `|0>`: the padding is an isometry
(`PK_isometry`) that commutes with every Pauli operator on a used wire (`PK_axis`).

**The compilation theorem.** `LayoutM.compile_sound_frontPasses` covers the lowering from `.qppm` to `.qec` over a table
of families; see [Why the compiled program is right](MULTICODE_LAYOUT.md#why-the-compiled-program-is-right).

**What Lean does not cover:**

- `stream_sound_call` assumes that the callee reads the cold wire only as Z (`hspec`). The two theorems about
  spans assume that the relocated span is the original one with the wire renamed (`hspan`). The OCaml pass
  establishes both facts by its own analysis, and no certificate carries them to Lean.
- Lean reads and prints the phases of a code (`CodePhase` in `FormalRV/QParamQEC/Syntax.lean`), but its syntax
  has no `phase=` on an extraction. The reader rejects such a file, and the exporter refuses to write one.
- That the outer code protects the patches between two outer rounds is a hypothesis taken from the paper.

## 6. A merge that extracts one phase

A copy between a cold block and a hot patch is a merge of the two, and the merge measures the checks of both
blocks for many rounds. Without a selector it would measure the outer checks of the cold block in each of
these rounds, although the code schedules them once in 4444. A merge can therefore select a phase:

```text
extract LogicDataMerged1[0][0] phase=inner rounds=44 using ...
```

A parent whose code declares phases is extracted in the named phase, and a parent whose code declares none in
full (`Code.parent_phase`). It is an error if a phased parent does not declare the name, or if no parent has
phases.

The option `--opt merge-phase` makes the compiler write this form under a layout, when the phased parents of a
merge agree on their phase of period 1. The maintenance service runs the other phases at their periods, as for
an idle block; a merge does not suspend them. Measuring the inner checks in each round and the outer checks at
their period is what the code declares for a block that is not in a merge. That the merged code keeps its
distance under this schedule is not proved.

## How it is checked

| Test in `compiler/test` | What it checks |
|---|---|
| `code_phases.ml` | phases on a declaration, `phase=` on an extraction, and the refusals |
| `phased_maintenance.ml` | the contract of each phase against its compiled round |
| `merge_phase.ml` | merges that extract one phase, and the refusals |
| `multicode_layout.ml`, `multicode_sys.ml` | symbolic layouts, and files with several codes down to `.sysprog` |
| `stream_z.ml` | windows, calls and moves that are rewritten, and reads that are kept with their reason |

`FormalRV/Examples/CodePhases/ReaderPrinter.lean` checks the Lean reader and printer on codes with and without
phases.

## Limits

- The outer checks are extracted with one ancilla each. The surgery through the row and column of workspace
  patches is not compiled; its patches are counted and maintained.
- The compiler places a streamed copy where the program reads it. It does not choose a time relative to the
  outer phase.
- The scratch range is chosen by the author of the layout.
