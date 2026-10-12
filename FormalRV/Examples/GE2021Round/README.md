# GE2021 distance-27 extraction resource certificate

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

This component uses the exact code from `Audit/Resource/PaperInputs/GE2021/program.qec` and
the unchanged component machine. `compiler/test/ge2021_round.ml` emits its inputs; the
production `qec_sys` compiler emits `round.sysprog`. Both active extraction and idle
maintenance in the real GE2021 readout use this `surfaceRound` implementation.

**The complete certificate passed export and independent import. This is one extraction
call and its decoder, not a full readout or paper resource theorem.**

| Bound | Physical qubits | Time (ns) |
| --- | ---: | ---: |
| Written lower bound | 729 | 351,000 |
| Proved concrete schedule, independently observed by the VM | 1,358 | 365,800 |
| Written upper bound | 1,457 | 400,000 |

The lower bound ranges over every independently admitted retiming and reordering of the
same fixed instructions. It does not assume this compiler's schedule, but excludes circuit
rewrites and changed route partitioning. Its routing-work floor is 351,000 ns at the fixed
12 qubits/us routing capacity. The completed certificate also establishes that the actual
schedule is within 5% of every such admitted schedule.

## Local proof and caller interface

The fixed code has 6,084 physical extraction instructions. Their lifetime, protocol, service
and SSA obligations are saved once in separate Lean modules. The caller adds one decoder.
Its ownership proof reuses the saved leaf expansion and compares only the opaque call and
the decoder; it does not rebuild 6,084 ownership nodes. Source and service admission reuse
the same expansion by the materializer's uniqueness theorem.

`VerifiedResourceReindex.reindex` connects the physical certificate to its equal scheduled
source while keeping the ledger and operations as direct fields. This removes a large
conversion bottleneck in later budget/observation checks. The ordinary scheduled-certificate
command uses the same constructor. The final resource artifact is under 1 MB, and the
universally quantified register/time reuse interface is about 76 KB.

The extraction contract reserves 12 gate slots, 12 bits/us classical traffic, 12 qubits/us
routing and 18 qubits/us ancilla preparation. It uses no factory or decoder internally.
The enclosing decoder consumes one decoder slot and raises classical demand to 61 bits/us.
The machine remains at 96 gate slots, 12 decoders, and bandwidths 192/12/20 respectively.

The local interface borrows 729 data qubits and reserves 629 additional private qubits for
the whole 353,800-ns call. All 728 private ancilla identities are released; no private qubits
are returned. `LeafReuse.lean` transports the saved contract and every service axis to
arbitrary register bases and entry times. Callers still prove source binding, exclusion,
protocol composition and global SSA. These constructors do not unroll paper loops.

`LeafExecution.lean` also exposes the ready memory state and all 728 pending syndrome
records. `Repetition.all_counts` proves memory and protocol execution for every finite
number of rounds, with the same 1,358-qubit bound; `record_count` proves exactly `728*n`
retained records. Fresh register frames and entry times are transported from the saved
local proof. The exported repetition proof is about 194 KB, independent of the chosen
loop count.

`RepetitionDecode.all_counts` closes the retained records with one sized decoder for every
positive round count and positive input-transfer duration. It proves all producers have
completed, the exact record band is consumed, and no pending syndrome remains. Its protocol
proof permits any input size. `RepetitionServices` now supplies the separate capacity proof
for all six axes, deriving the input duration from the unchanged 192 bits/us bandwidth.

`RepetitionResource.certified` composes the loop, decoder, memory release, instruction
admission and service proofs into the canonical physical resource certificate for **every
`n > 0`**. Its upper bound is 1,358 qubits and
`353800*n + ceil(728000*n/192) + 12000` ns. The lower bound is 729 qubits and `351000*n` ns
for every independently admitted retiming/reordering of that instruction multiset.
`lower_every_machine` retains routing capacity explicitly in the work inequality.
`realized` supplies an admitted member of this scheduling class.

For 27 rounds the proved interval is **9,477,000–9,666,975 ns**. These bounds and explicit
machine/gadget specifications appear in `repetition.sysprog`, whose default witness is 27.
The fixture preserves the compiled extraction gadgets and adds a parametric caller; it
is not the output of a new QEC lowering. `RepetitionInput` checks
the current text, machine, exact extraction implementation and preserved loop.
`RepetitionBounds.authored_upper` connects its authored budget to the physical certificate.
The repetition resource proof artifact is about 170 KB and contains no unrolled round loop.

`LeafTemplate` checks the actual named operand template once. `RepetitionSource` then proves
the exact parsed call/loop expansion for every count, retaining arithmetic expressions in
the source trace. Operand and payload normalization connect that expansion to the saved
physical family. `RepetitionSSA` proves historical allocation uniqueness across all rounds;
classical uniqueness follows from the admitted protocol execution. `RepetitionOwnership`
proves whole-call exclusion using call intervals, without comparing internal instructions.

`RepetitionParsedResources.source_and_bounds` binds the physical upper bound, global SSA,
and lower bound to this exact source expansion in its actual
parameter environment. `lower` separately quantifies every admitted retiming/reordering;
`lower_every_machine` keeps routing capacity explicit. `machine_bound` binds the unchanged
printed machine. No round-count unrolling is used in these proofs.

`NormalizedResourceCertificate.restore` is a reusable canonical constructor for this bridge:
it preserves memory/protocol execution, all six service capacities, factory contracts and
authored budgets while restoring the original arithmetic syntax. The shared substitution
lemmas now live in `OperationSubstitution`, retaining their existing names while avoiding an
unrelated quantum-semantics dependency in resource-only builds.

`RepetitionCertificate.certificate` now provides the **complete canonical
`VMResources.Certificate` for every `n > 0`**. `parsed` specializes it to the exact current
27-round file. It packages parsed register bounds, machine/header binding, global SSA,
physical memory and protocol execution, whole-call ownership, source completion, and all
six reserved service axes. `every_schedule` supplies the separate scheduling-independent
lower bound; `lower_domain_nonempty` exhibits the admitted concrete schedule in that class.

The opaque caller has an exact 1,358-qubit peak and returns only its original 729 data
qubits. `RepetitionSummary` proves that every source call has the transported borrowed and
private identities; `RepetitionCallerMemory` composes those contracts without replaying
extraction instructions. `ClosedCallerPrimitiveSuffix.certificate` is a reusable rule for
adding a quantum-passive decoder to a saved closed caller, retaining canonical ordering,
memory and peak. Its protocol and service obligations are checked separately in the same
final VM certificate. The virtual ancilla and record widths are `728*n`; they do not add
physical qubits after the private frame has been released.

This closes the VM wrapper for the compact repeated-extraction fixture. Linking and
composing the complete readout's other blocks, maintenance and logical measurement remain
necessary. Full readout and whole-paper resource theorems remain open.

## Reproducible gate

Run from the repository root:

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Round/round.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Round/repetition.sysprog --json --validate-resources
```

`proofs.json` lists saved modules and logs; `inputs.json` registers external SysProg inputs.
The shared builder refreshes stale dependencies in order, including their callers. It checks
for concurrent source/import changes and records success only after a completed build.

The verdicts of the resource VM in this section are the cases of
`ftq_vm/ocaml/test/cases/ge2021_round_controls.cases`.

The resource VM validates `round.sysprog` at 1,358 qubits and 365,800 ns. It refuses a
machine one unit short of the program's demand on any axis: 1,357 qubits, 11 gates, no decoder,
60 bits/us classical, 11 qubits/us routing or 17 qubits/us ancilla preparation
(`CAPACITY_NOT_ADMITTED`), and validates on the machine that has exactly that demand on all
six. With the machine's decoder latency changed from 12,000 ns to 6,000
or 24,000 ns it validates the unchanged circuit at 359,800 or 377,800 ns. With the ancilla and
record addresses moved to 1,000,000 and 700,000 and the entry delayed by 42 ns it validates
the same 1,358 qubits; large virtual addresses add no physical qubits. With 100 more
resident data qubits the reserved peak is 1,458, one above the program's written budget of
1,457, and the VM refuses the listing (`PROGRAM_BUDGET`); with that budget raised by 100 it
validates at 1,458 qubits.

On `repetition.sysprog` at one round the resource VM refuses a one-nanosecond-short
transfer, 191 bits/us in place of the required 192 and a missing decoder slot
(`CAPACITY_NOT_ADMITTED`); it also refuses a zero-round instance (`DURATION`). On a
96 bits/us machine it refuses the unchanged transfer (`CAPACITY_NOT_ADMITTED`) and, with the
input interval recomputed, the unchanged runtime budget (`PROGRAM_BUDGET`); with the interval
and the budget both recomputed at 96 bits/us it admits one round at 373,384 ns and the same
1,358 qubits.
At two rounds it refuses a retired ancilla identity reused by the next call
(`LOOP_PRIVATE_ALIAS`). It validates the listing whose second call writes the first call's
syndrome record, and counts the 728 bits in the report-only findings `record_overwrite` and
`read_unwritten` of `protocol_findings`. It refuses one nanosecond of overlap between the two
calls on three sums in turn: 24 qubits/us of routing against the machine's 12, then
36 qubits/us of ancilla preparation against the machine's 20 (`CAPACITY_NOT_ADMITTED`), then
1,987 qubits against the program's written budget of 1,358 (`PROGRAM_BUDGET`). With those
three widened it validates the overlap on the borrowed data qubits at 1,987 qubits and counts
nothing. Both rules are among those listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. The resource VM refuses an ancilla
register shortened by one address, a syndrome register shortened by one bit
(`REGISTER_BOUNDS`), and a gadget return span shortened by one nanosecond (`CALL_SPAN`).

The repeated listing retains the source loop and batch-decodes its outputs. The resource VM
validates it at these round counts:

| Rounds | Decoder input bits | Input transfer (ns) | Physical completion (ns) | Peak qubits |
| --- | ---: | ---: | ---: | ---: |
| 1 | 728 | 3,792 | 369,592 | 1,358 |
| 2 | 1,456 | 7,584 | 727,184 | 1,358 |
| 27 | 19,656 | 102,375 | 9,666,975 | 1,358 |

These witnesses explicitly reserve input transfer at 192 bits/us followed by 12,000 ns
decoding. The physical bounds are now independently proved by the all-count certificate.
The original single-round certificate uses the existing fixed-duration decoder
whose entire 728-bit traffic fits its 12,000-ns interval; the repeated listing uses
the separate sized-decoder instruction. The all-count VM certificate also proves the
source-level composition obligations for the separate repeated-extraction fixture.

Complete paper resource theorems remain **0/3**; the next integration target is the
preserved-loop GE2021 readout.

## Check this example

The local [Resource.lean](Resource.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GE2021Round.Resource
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
