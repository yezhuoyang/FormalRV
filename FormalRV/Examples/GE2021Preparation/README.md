# GE2021 encoded-Y preparation on the fixed machine

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`input.qec` allocates one distance-27 Surface block and prepares its logical Y+ state,
including 27 rounds of extraction and nine bandwidth-limited decoder jobs. These are the
first two operations of an active `cPrepMasked` iteration in the regenerated paper QEC,
specialized to logical-ancilla block zero. This is not the complete `cPrepMasked` gadget.

This standalone program releases its 729-qubit block before termination. Its eventual closed
resource certificate cannot be used unchanged as a gadget that returns a live prepared block.
That caller interface must retain the block, transfer its lifetime to the caller, and release
only private workspace at the gadget boundary. This is a resource-composition obligation.
The existing `CallLifetimeContract` and `CallMemoryReturn` rules already support such returned
leases; the remaining task is to instantiate those rules for the paper preparation interface.

`input.machine` is a byte-identical copy of the existing GE2021Surface27 component machine.
Its values remain fixed engineering assumptions. This work changes scheduling and program
contracts; it does not tune or strengthen the machine assumptions.

| Result for the actual emitted file | Value |
|---|---:|
| Primitive instructions | 166,868 |
| Maximum simultaneously allocated qubits | 1,457 |
| Authored qubit lower bound | 729 |
| Time lower bound embedded in this listing | 9,743,500 ns |
| Authored program time floor in `input.sysspec` (since 2026-10-01) | 9,568,125 ns |
| Concrete scheduled upper bound | 9,813,580 ns |
| Original input schedule | 59,407,720 ns |

The lower bound uses routing work, independently
of the selected timestamps. A Surface-27 round has 52 weight-2 boundary checks and 676
weight-4 bulk checks. Their routing corridors include the check ancilla and reserve respectively
2 and 4 qubits/us for 1,500 ns. The encoder has 1,066 two-qubit routes, each reserving
2 qubits/us. Thus routing work is

`(27 * (52 * 2 + 676 * 4) + 1066 * 2) * 1500 = 116922000`,

which requires at least `116922000 / 12 = 9743500 ns` on the fixed routing bandwidth.
The 729-qubit lower bound follows from the collective release of the complete encoded block.

**Authored claim, 2026-10-01.** 9,743,500 ns is a bound for this listing, whose encoder routes
2 sites for each of its 1,066 two-qubit gates. It is not a bound for the program: the source
says only `prepare |Y+>`, and the staged `.qec -> .sysprog` compiler's certified encoder needs
only 9,611,750 ns. `input.sysspec` therefore now claims the program floor. Every block qubit lies
in a stabilizer of weight at least 2, so any encoder routes a two-qubit gate on each of the 729
qubits: `(27 * 2808 + 729) * 1500 / 12 = 9568125` ns. The checked-in `input.sysprog` was
compiled by an earlier compiler from the earlier spec and still embeds 9,743,500 ns. Today's R2 compiler no longer accepts this flat input
(it requires extraction contracts, as in `../GE2021PreparationShared`), so the listing is kept
as it is rather than regenerated or hand-edited.

No Lean module checks the files of this folder.

No test case of the resource VM runs `input.sysprog`; the first command of the list at the
end of this README is that run. The VM's cases on this preparation are on its shared form,
`../GE2021PreparationShared/input.sysprog`. There are no factory requests in this fragment,
so its factory work is zero; factory admission must be exercised by a different component.

## Small boundary and machine-sensitivity tests

`chunk_linear.sysprog` requests 65 distinct ancillas in consecutive 400 ns intervals, then
releases all 65 at 26,000 ns. Each request reserves `ceil(1000/400) = 3 qubits/us`. On a 3-qubit/us
machine, the 78,000 units of reservation work require at least 26,000 ns.

`chunk_overlap.sysprog` moves the last request to 25,400 ns and supplies 6 qubits/us. It overlaps
the previous request across the 64-instruction proof boundary. These hand-written
timestamps are not claimed optimal. The resource VM observes 65 qubits and 26,000 ns and refuses
reducing its bandwidth to 5 (`CAPACITY_NOT_ADMITTED`); these are cases of
`ftq_vm/ocaml/test/cases/ge2021_preparation_controls.cases`.

An independent encoder audit of 2026-09-15 read the actual scheduled gates acting within the
encoded block and the declared QEC operators. It evolved a complete stabilizer basis forwards
using integer bitsets, then checked signed subgroup membership of all 728 checks and logical Y.
This differed from the compiler's backwards observable validator. Removing S or changing it
to S-dagger failed. It checked the encoder projection, not a complete noisy preparation or
a proof of the interleaved maintenance instruments.

## Compiler fixes exercised here

The scheduler now treats a concrete program qubit budget as a search constraint. Previously
it searched using only the 20-million-qubit machine capacity, chose an 18,264-qubit candidate,
and rejected the valid 1,457-qubit program budget afterward. The machine declaration itself
is unchanged.

Ready instructions with equal duration, demand and private-storage shape share capacity
checks. Their individual quantum ownership is still checked. Instructions with internal
service phases stay in separate groups. Grouped selection preserves the original priority
ordering among feasible instructions. The printer traverses sequences using an explicit
work list, avoiding quadratic copying and recursion through a 100,000-instruction spine.

`budget.qec` is a small regression on this same machine: three distinct virtual ancillas
are prepared, used for a 40 ns H, and returned. A one-qubit program budget produces three
440 ns intervals, for 1,320 ns total.

Run from the repository root:

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/input.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/budget.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/chunk_linear.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Preparation/chunk_overlap.sysprog --json --validate-resources
```

The resource VM validates `budget.sysprog`
at 1 qubit and 1,320 ns and both boundary programs at 65 qubits and 26,000 ns, and it refuses
each boundary program at an ancilla bandwidth one unit lower (`CAPACITY_NOT_ADMITTED`). On the
shared form of the large preparation, `../GE2021PreparationShared/input.sysprog`, it refuses a
program budget below the reserved peak (`PROGRAM_BUDGET`). It
validates that listing without its first route and counts one gate in the report-only finding
`gate_without_route` of `protocol_findings`, and it validates it without its decode
statement and counts 19,656 bits in `syndrome_never_decoded`
(cases of `ftq_vm/ocaml/test/cases/ge2021_preparation_shared_controls.cases`). Both rules are among those
listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
