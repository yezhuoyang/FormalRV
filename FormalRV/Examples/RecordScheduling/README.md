# Scheduling with retained records and conditional feedback

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Disjoint qubits alone do not justify reordering: a frame may read an outcome produced earlier. [Channels](Channels.lean) and [Feedback](Feedback.lean) preserve quantum branch states and record dependencies. [Resources](Resources.lean) separately checks the machine schedules.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `MachineTransport.lean`. Those claims do not provide a current certificate.

Current local source: [Channels.lean](Channels.lean), [Controls.lean](Controls.lean), [Feedback.lean](Feedback.lean), [Resources.lean](Resources.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.RecordScheduling.Resources
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

This example closes a limitation of the earlier fixed-Kraus scheduling rule: an instruction's
quantum action may depend on records produced earlier. Preserving disjoint quantum operands
alone is insufficient. Reordering must also preserve the records that select later actions.

`RecordChannelSchedule` reuses the existing `Instrument.State`, `krausApply`, actual SysOp
record footprints, named-order admission, and instruction-ID permutation theorem. A local
contract states where its quantum action depends on records, which records its update can
change, and how that update depends on the incoming record values. For inverted instructions,
the actual named-order check derives record separation. The shared theorem then proves guard
stability and record-update commutation, and combines these with local quantum commutation.
Its conclusion is equality of the entire selected branch state, including all records.

`RecordChannelPrimitives` constructs local contracts for constant channels, explicit retained
record writes, and atomic conditional effects. A recorded key must occur in the instruction's
actual `writes`; a guard selector must occur in its actual `reads`. It uses the existing
instrument record update rather than introducing another store semantics. The two system
namespaces are represented by the instrument's two distinct register tags.

`RecordChannelComposition` exports a composite record/quantum contract using only child
contracts. Quantum operators compose through the existing Kraus composition theorem; record
updates compose in execution order, and the exported footprint contains both child footprints.
This contract can accompany a gadget's resource/ownership contract. It does not replace or
discharge machine admission, borrowed-qubit separation, bandwidth, or duration obligations.

## Complete small fixtures

These are hand-authored physical SysProg fixtures, not claimed QEC compiler outputs or
fault-tolerant algorithms. Both files have explicit unit-bearing machine and program specs.

| Machine input | fast.sysprog | slow.sysprog |
| --- | ---: | ---: |
| Qubits | 2 total | 2 total |
| Parallel gates | 2 total | 2 total |
| Decoders | 1 total | 1 total |
| Decoder latency | 200 ns | 700 ns |
| Classical bandwidth | 10 bits/us | 10 bits/us |
| Measurement duration | 100 ns | 100 ns |
| Frame update duration | 100 ns | 100 ns |
| Verified completion | 800 ns | 1800 ns |
| Verified peak physical qubits | 2 | 2 |

The program applies parallel H gates, measures two data qubits into `c[0]` and `syndrome[0]`,
decodes both records, and applies an X frame controlled by `c[0]`. The actual scheduled order
is `[0,1,2,4,5,3,6]`; only the independent second measurement crosses the first decoder/frame.
The classical rate and decoder constraints are checked by the normal resource certificates.
The fixtures use no factory, ancilla preparation, or routing work; zero demand on those axes
does not demonstrate their nonzero behavior. Existing SystemAudit and SplitBinding cases cover it.

- `Resources.lean` runs the canonical resource producer on both actual files.
- `Channels.lean` checks actual opcodes, operand lists and the frame's signed Pauli word, then
  proves complete scheduled branch-state equality for the seven-operation fast fixture.
- `Feedback.lean` composes the actual producer/decoder/frame region and proves that the frame
  reads the newly measured outcome, independently of the caller's old record value.
- `MachineTransport.lean` checks equality of both artifacts after removing only timestamps,
  along with exact record footprints and schedule positions. The slow artifact reuses the
  same quantum/record proof; its machine admission is independently checked.
- `Controls.lean` proves that the producer shares the frame's record, changes its guard,
  and cannot use the disjoint-record rule. `c[0]` and `syndrome[0]` remain distinct.

The interpretation uses the repository's H, Z-projection, X and Kraus semantics, with an
explicit conversion from physical little-endian wire indices to framework pad indices.
Decoder services preserve already observed values in this ideal noiseless example; no noisy
decoding algorithm or error-correction guarantee is established. The frame is interpreted as
its conditional Pauli action on the represented quantum state, not a separately verified
physical implementation of frame storage.

## Independent audit and reproduction

`VM_AUDIT.json` records the actual file hashes, full resource admission, and branch comparisons
on both machines. The floating-point oracle uses two data qubits entangled with a spectator.
It compares all four outcome assignments under all four initial record assignments, checking
both final records and unnormalized quantum branches. The branch weights sum to one.

A negative test uses commuting operators on different quantum wires with a shared control
record. Swapping them changes the quantum branch even though the final recorded bits agree.
Other tests reject insufficient classical bandwidth, decoder count, gate count, premature
feedback, and a selector bound to the wrong register. The text VM now rejects legacy `adaptive`
flags, matching the current Lean/compiler grammar; record-dependent frame updates use
`c[0] -> pauli_frame_update X data[0]`.

```text
  FormalRV.Examples.RecordScheduling.Controls
python scripts/vm_audits/audit_record_schedule.py FormalRV/Examples/RecordScheduling/VM_AUDIT.json
python -m unittest discover -s ftq_vm -p 'test_*.py'
```

Validation on 2026-09-10: 43 new `#verify_clean` gates, separate generated resource gates for
both files, a successful integration build including retirement regressions (4,232 jobs),
and 286 passing VM tests. Numerical output is never a premise of a Lean theorem.

## Still required for the universal compiler endpoint

The local-contract algebra compares supplied selected effects. It does not automatically
construct an exhaustive outcome enumeration for arbitrary guarded measuring gadgets: a skipped
guard must occur once, not once per unused hypothetical measurement result. The current text VM
still refuses retained block guards. These fixtures exercise an atomic record-dependent frame,
not general block-guard execution or branch joins.

Universal QEC-to-SysProg correctness still requires source-linked primitive interpretation for
every lowering branch, correct guard entry snapshots, whole-control-flow outcome enumeration,
and compiler context/SSA preservation. The record composition and scheduling rules here provide
shared local obligations for that endpoint, without claiming it is complete.

</details>
