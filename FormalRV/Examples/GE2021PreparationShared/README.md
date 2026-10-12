# Reusing a distance-27 preparation

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

This component prepares an encoded $`Y_+`$ state with repeated extraction. It is a **GE2021 preparation control**,
not the full `cPrepMasked` gadget or RSA-2048 Shor workload.

## A small calculation at the real code size

One extraction borrows 729 code qubits. Although it uses 728 distinct private
ancilla identities, at most 629 are simultaneously live:

```math
Q_{\max}=729+629=1358.
```

It releases its private qubits and returns 728 pending syndrome records for the
caller to decode. A batch of three rounds produces 2184 bits; decoding them in
12,000 ns requires $`\lceil1000\cdot2184/12000\rceil=182`$ bits/us. Virtual address
counts, concurrent physical storage, and classical bandwidth are different costs.

## Recheck the evidence

From the repository root:

```powershell
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/relocated.sysprog --json --validate-resources
```

The resource VM validates the full two-call control `relocated.sysprog` at
1,358 qubits and 22,792,727 ns. The verdicts of the resource VM that this README
states for `input.sysprog`, `retained.sysprog` and `relocated.sysprog` are the cases of
`ftq_vm/ocaml/test/cases/ge2021_preparation_shared_controls.cases`. Integration with paper-scale arithmetic, factories,
and the complete workload remains in the [GE2021 audit](../../Audit/GidneyEkera2021/README.md).

<details>
<summary>Earlier component derivations and checkpoint history</summary>

The following notes preserve hand calculations.
Their dated test counts, timings, file sizes, and open-work statements describe
those checkpoints.

This is the distance-27 encoded Y+ preparation fragment, not the full `cPrepMasked`
gadget or Shor algorithm. `input.qec` is byte-identical to the existing
`GE2021Preparation/input.qec`; the fixed machine is byte-identical to
`Audit/SystemPaperInputs/components/GE2021Surface27/input.machine`.

The production compiler now recognizes that `prepare |Y+>` needs extraction even
when there is no explicit `extract` in the source. It emits the common extraction
implementation once per register kind. Mixed call loops keep their boundaries;
the list scheduler must obtain a region summary before optimizing across them.
The extraction implementation itself still uses its optimized local schedule.

The new file contains one extraction call site under two retained loops: nine
decoder batches, each containing three rounds. The resource VM counts 27
calls and 166,868 physical instructions. It gives a peak of **1,358 qubits**
and a run-time bound of **11,396,320 ns**. The
file is 917,721 bytes, compared with the former 9,053,596-byte flat reference.
The old flat schedule was faster (9,813,580 ns) and used more peak qubits (1,457).
This checkpoint makes no optimal-scheduling claim.

Every gadget has a human-readable `resource_interface` in `input.sysprog` and its
input `input.sysspec`. One extraction borrows 729 qubits exclusively, uses 728
fresh virtual ancilla identities with 629 simultaneous private physical slots,
releases all private qubits, writes 728 pending syndrome records, and establishes
its own routes. Its caller must decode the records. All six service reservations
are explicit, separate from the physical private-space reservation. The two
ancilla bands of `surfaceRoundLogicalAncilla` must be disjoint at every call.

The input program spec declares 729/1,457 qubit and 9,568,125/11,500,000 ns
lower/upper bounds. The lower time comes from compulsory routing work, not from
the chosen schedule's reservation. The 729-qubit lower bound comes from the
collective return requiring all prepared-block qubits to be simultaneously live.
The resource VM checks the two upper claims and does not read the lower ones
(`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`): it refuses an upper qubit
claim of 1,357 or an upper time claim of 11,396,319 ns (`PROGRAM_BUDGET`), and it
validates the listing with both lower claims above the figures it reserves. Its
result is not a Lean premise.

The lower time is a property of the program, not of one compiler's encoder: the
source says only `prepare |Y+>`. 27 extraction rounds route `52 * 2 + 676 * 4`
check sites each. Every block qubit lies in a stabilizer of weight at least 2, so
any encoder applies a routed two-qubit gate to each of the 729 qubits: at least 729
routed sites. Each site reserves 1,500 ns on the 12 qubits/us routing bandwidth:
`(27 * 2808 + 729) * 1500 / 12 = 9568125` ns. Until 2026-10-01 the claim counted
R2's encoder (2 sites for each of 1,066 two-qubit gates: 9,743,500 ns). The staged
`.qec -> .sysprog` compiler's certified encoder routes fan-out corridors and needs
only 9,611,750 ns, so R2's number was not a program bound. The listing
was regenerated with the compiler of 2026-10-01, which also normalises three
arithmetic expressions (for example `8*rv_prepare_batch`).

The resource VM validates the eight small machine/code variants of
`../SharedPreparation` with the figures of that README, which also says what it
does on their failure controls: deficient supplies are refused, and the copies
without decoding or with a 628-qubit private reservation are validated (cases of
`ftq_vm/ocaml/test/cases/shared_preparation_controls.cases`).

The saved internal service envelope is 12 gates, 0 factories, 0 decoders,
12 bits/us classical traffic, 12 qubits/us routing, and 18 qubits/us preparation.
The public envelope is the more conservative 96, 0, 12, 192, 12, 20 printed in
`input.sysspec`. Both ownership and service reservations are required; a numeric
qubit peak alone cannot authorize overlapping borrowed and private ranges.

On copies of `input.sysprog` the resource VM refuses an overlapping workspace
(`USE_AFTER_RELEASE`). It validates the copies with hidden pending syndrome
outputs or a 628-qubit private reservation and counts nothing: it does not read
`resource_interface` clauses, a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. The full paper is not
proved.

The resource VM validates the full preparation
and three shifted-address controls that call the actual helper one/three/seven
times, each at 1,358 qubits and its hand-calculated completion (402,600 ns,
1,217,400 ns and 2,633,600 ns). Of the three invalid public boundaries above it
refuses the overlapping workspace and validates the other two.

On copies of `input.sysprog` whose machine and
helper contracts are changed together, the resource VM
accepts exactly 182 bits/us and refuses 181 bits/us and zero decoder slots
(`CAPACITY_NOT_ADMITTED`). It validates the copy with omitted decoding and
counts 19,656 bits in the report-only finding `syndrome_never_decoded` of
`protocol_findings`; the rule is one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. Increasing decoder latency
from 12,000 to 12,001 ns while keeping the schedule fixed is also refused: each
decoder then runs 1 ns into the next batch, and the VM charges the overlapping
batches together (`CAPACITY_NOT_ADMITTED`, 192 gate slots against 96).

The resource VM validates the actual
166,868-instruction listing. On copies of it, 1,358 machine qubits passes and
1,357 fails, ancilla bandwidth 19 qubits/us in the machine and the helper contracts
fails against demand 20 (both
`CAPACITY_NOT_ADMITTED`), and omitting the final release fails with
`ANCILLA_LEAK`.

**Still open:** the full `cPrepMasked` and GE2021 Shor resource theorems.
This standalone fragment releases its prepared block at the end; using it as a
state-producing gadget also needs the actual consumer's returned-ownership
contract. Arithmetic/factory contracts and whole-Shor composition remain
necessary. No full enclosing preparation or paper theorem is claimed.
The current
compiler intentionally requires extraction contracts and produces this new
hierarchical output instead of reproducing the old flat listing.

Historical names
are not simultaneous physical capacity. The resource VM refuses reuse of
the first round's retired workspace in the next batch (`LOOP_PRIVATE_ALIAS`).

The resource VM refuses the
control that shortens the round interval by one nanosecond as a capacity excess
(`CAPACITY_NOT_ADMITTED`): it charges the two overlapping calls together, 192 gate
slots against 96.

Reducing either declared ancilla
or syndrome width by one makes the resource VM refuse the listing with
`REGISTER_BOUNDS`; only the last maintenance batch reaches the removed address,
so this tests coverage beyond the first loop iteration.

The returning preparation boundary is now available in `retained.sysprog`. This is an explicitly labelled source-refactoring
control of the compiler output, not a newly compiled complete paper. The caller receives **729 ready ancilla qubits**
and is responsible for releasing them. The visible specification declares the
20,385 historical private names, a **1,358-qubit simultaneous reservation**, the
returned band, syndrome record effects, all six service axes, and both bounds:
**9,743,500–11,396,320 ns** and **729–1,358 qubits**.

The resource VM validates the returning gadget followed by a caller gate and
release: **166,869 operations**, **1,358 qubits**, **11,396,360 ns**. The Python
VM's lower-bound auditor includes the actual returned allocation as a mandatory
boundary footprint; it does not trust the declared return count or the observed
peak. The resource VM does not read lower claims. In
[return_lower_bound.cases](../../../ftq_vm/ocaml/test/cases/return_lower_bound.cases)
it refuses an incorrect return count and a gadget that releases an output it
declares returned (`GADGET_RETURN_SPEC`), and it validates the listing with an
inflated lower claim and counts nothing; that rule is one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. The run on the returning
gadget is:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/retained.sysprog --json --validate-resources
```

On copies of `retained.sysprog` the resource VM refuses early caller use
(`QUBIT_BUSY`), an omitted release (`ANCILLA_LEAK`), an incorrect return
count (`GADGET_RETURN_SPEC`), and insufficient ancilla bandwidth
(`CAPACITY_NOT_ADMITTED`). This is not the full `cPrepMasked` or GE2021 Shor
theorem.

There are two further controls on copies of `retained.sysprog`.
The resource VM validates both: it counts the copy without one local route in
the report-only finding `gate_without_route` of `protocol_findings` (one gate),
and it counts nothing for the copy with an under-declared record footprint,
because it does not read `resource_interface` clauses. Both rules are among
those listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. The
wrapper is still a refactoring of the preparation fragment, at its fixed
entry and identities. Integration/relocation inside `cPrepMasked`, arithmetic and
factory contracts, and the complete GE2021 Shor resource theorem remain open.

The VM controls are copies of `retained.sysprog` whose three caller
timestamps and program deadline are delayed, by 7,654,321 ns and by
4,294,967,313 ns (beyond 2^32 ns). The resource VM validates both at 1,358 qubits
and a completion of the delay plus 11,396,360 ns. On the first delayed copy it
refuses early use and early release (`QUBIT_BUSY`), and insufficient physical
qubits, insufficient preparation/routing/classical bandwidth, and fewer gate or
decoder slots than the declared reservations (`CAPACITY_NOT_ADMITTED`). The
gadget definitions and their elapsed specifications
remain unchanged; only caller timestamps and the program's concrete deadline move.
The entire GE2021 theorem remains open: address relocation, actual `cPrepMasked`
integration, its surgery steps, arithmetic/factory contracts and whole-Shor
composition have not been established by this preparation milestone.

## Register relocation and repeated returning calls

The public interface in `relocated.sysprog` is explicit:

| Clause | Value for one call |
| --- | --- |
| Borrowed inputs | None |
| Private ancilla identities | `prep_abase` through `prep_abase + 20384` |
| Simultaneous private reservation | 1,358 physical qubits |
| Returned ownership | `prep_abase` through `prep_abase + 728`, ready at return |
| Record inputs / controls | None |
| Written and decoded outputs | `prep_sbase` through `prep_sbase + 19655` |
| Pending records | None |
| Routing | Local; child routes cannot authorize caller gates |
| Services | 96 gates; 0 factories; 12 decoders; 192 bits/us classical; 12 qubits/us routing; 20 qubits/us preparation |

Historical identity ranges are not simultaneous physical storage. Releasing
qubits permits physical reuse but does not permit reusing their virtual SSA names.

The VM control calls preparation at `(abase, sbase) = (17, 13)` and `(30000, 40000)`.
Each call is followed by one 40-ns H gate and explicit release of all returned
qubits. Manual composition gives `7 + 2 * (11,396,320 + 40) = 22,792,727 ns` and
1,358 simultaneous qubits. Its routing work gives a 19,487,000-ns program floor.
The resource VM agrees with the upper figures: it validates 333,738 physical
instructions at 1,358 qubits and 22,792,727 ns, with both preparation calls and
their nested extraction calls held to their declared budgets.

**Scope of the relocation audit:** this control is an explicit source
refactoring, not new production QEC compiler output. `cPrepMasked` surgery,
arithmetic/factory contracts and the entire GE2021 Shor resource theorem remain open.

Reproducible checks:

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/relocated.sysprog --json --validate-resources
```

There are **11 negative controls** on copies of `relocated.sysprog`. The resource
VM refuses ten: reused qubit names (`SSA_REALLOCATION`), early use and early
release (`QUBIT_BUSY`), insufficient preparation/routing/classical bandwidth,
gate/decoder slots and physical capacity (`CAPACITY_NOT_ADMITTED`), and one
missing returned-qubit release (`ANCILLA_LEAK`). It validates the copy with
reused syndrome names and counts 19,656 bits in the report-only finding
`record_overwrite` of `protocol_findings`; the rule is one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

### Source-linked parameterized preparation

Reproduce the source-linked gate:

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/relocated.sysprog --json --validate-resources
```

A further VM control is a copy of `relocated.sysprog` under the compact,
faster-routing machine (1,358 qubits, zero factories, 24 qubits/us of routing).
The resource VM validates it with the same 333,738 instructions, 1,358 qubits
and 22,792,727 ns completion. By the routing-work inequality its whole-control
floor falls from 19,487,000 to 9,743,500 ns.

### Parametric preparation call boundary

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/relocated.sysprog --json --validate-resources
```

The resource VM validates the two-call control at 333,738 instructions, 1,358
qubits and 22,792,727 ns. The 11 negative controls are those listed above: it
refuses reused qubit identities, early access/release, insufficient bandwidth,
insufficient decoder/gate slots, insufficient qubits and an unreleased returned
ancilla, and it validates the copy with reused record identities, which it
counts in `record_overwrite`.

**Still required:** integrate preparation into `cPrepMasked`, complete the
arithmetic/factory contracts and full workload inputs, and compose the whole Shor
resource theorem.

### Exact two-call ownership, services and completion

The resource VM validates all **333,738 physical instructions** of the two-call
control at **1,358 qubits** and **22,792,727 ns**.

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/relocated.sysprog --json --validate-resources
```

The resource VM validates the complete two-call program: 333,738 instructions,
1,358 qubits and 22,792,727 ns completion.

Remaining paper work is integration with the actual `cPrepMasked` surgery,
arithmetic and factory contracts, full-workload inputs and whole-Shor composition.
The two-call text is an explicit source refactoring; this checkpoint does not
claim a new complete production compilation or universal QEC compiler correctness.

</details>
