# VM: two switches of the maintenance contract

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/SYMBOLIC_OCAML.md) ·
[Code map](../codemap/README.md)

`spec maintenance` declares what one encoded block needs while the program does nothing with it: the measure
qubits, gates, bandwidths and decoders of its syndrome rounds. The VM charges this load for every block over
the whole run. Two optional fields describe machines that need less. `round_credit` says that a round run by
the program replaces a background round of the same block. `check_bases` says that the X checks and the Z
checks take turns on one set of measure qubits. Without the fields nothing changes.

## A program round replaces a background round: `round_credit`

A program that runs the syndrome round of a block itself is charged for the round, and the background load of
that block is charged beside it. With `round_credit: 1 total` on `spec maintenance`, the block's background load
is taken off while the program's round runs.

### When a call is credited

`round_body rb(0)` in the maintenance contract names the gadget `rb` whose body is one round. A call `rb(a)` is
credited when all of these hold:

- `a` is the number j · `block_qubits`, for a block j of the data register;
- the data qubits that the call touches are exactly that block;
- the calling frame stands at exact times: no base has moved and no period is charged at its upper end.

The credit covers the window in which the call holds the first qubit of the block and its services are
charged. For gates, classical bandwidth, routing bandwidth and ancilla bandwidth it is the smaller of the
block's load and the call's own charge. Decoders, factories and qubits are never credited.

| Refusal | Cause |
|---|---|
| `MAINTENANCE` | the value is not 1; the contract has phases or belongs to one of several codes; there is no `round_body`; the round body does not have exactly one formal, or has a data operand that does not name it; the blocks do not tile the data register |
| `SPEC_FIELD` | the field stands on another kind of contract |

### Example

From `ftq_vm/ocaml/test/cases/round_credit.cases`. The machine has an ancilla bandwidth of 4 qubits/µs, and the
data register holds 4 blocks of 2 qubits. Each block needs 1 qubit/µs.

```text
spec maintenance:
  resource { block_qubits: 2 total, measure_qubits: 1 total, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 40 bits/us, ancilla_bandwidth: 1 qubits/us, qubit_routing_bandwidth: 1 qubits/us, round: 200 ns, decode_batch_rounds: 1 total, round_credit: 1 total }
  round_body rb(0)
program[data: 8, ancilla: 0, c: 2, syndrome: 1]:
  @0 ns  call rb(0)
```

The call needs 1 qubit/µs as well. With the field, the listing is validated at 4 qubits/µs and 5 decoders.
Without it the sum is 5 qubits/µs, and the listing is refused with `CAPACITY_NOT_ADMITTED`.

### Why it is sound

The VM measures the round body against the contract, so a call of that gadget over a whole block measures every
check of the block. A background round of the block in the same window would measure the same checks again.

A block is credited at most once at any instant. The credit covers only the time in which the call holds the
block's first qubit, and the VM refuses two operations or calls that hold one qubit at the same time.

The credit is never more than the call's own charge. The charged demand is therefore at least the demand without
the call, and for the credited block it is at least the larger of the background load and the call's use.

Decoders stay charged because the last background batch of the block can still be decoding. Qubits stay charged
because nothing says that the program's round uses the measure qubits of the background round.

**The premise.** The VM charges background maintenance as a rate, not as a schedule of rounds, so it does not
see a background round in progress. The field declares that the controller runs no background round of a block
while a program round holds the block's first qubit, and that a round in progress has ended or stops at that
moment. The VM does not check this.

## One check basis at a time: `check_bases`

A CSS code can measure its X checks in one round and its Z checks in the next, with the same measure qubits. The
listing then has two contracts: `spec maintenance` for the first round and one phase, such as
`spec maintenance.z`, for the second. By default the VM adds the loads of a contract and its phases. With
`check_bases: 1 total` on `spec maintenance` the two rounds alternate:

| Quantity of a block | Charge with `check_bases: 1 total` |
|---|---|
| Measure qubits | the larger of the two contracts |
| Gates, classical, ancilla and routing bandwidth | the larger of the two contracts |
| Decoders | the sum of the two contracts |
| Rounds completed (`location.block_rounds`) | one for each `period` of the phase |

`check_bases: 2 total` is the same as no field.

| Refusal | Cause |
|---|---|
| `MAINTENANCE_BASES` | the value is not 1 or 2; the base contract has no `round`; the code does not have exactly one phase |
| `MAINTENANCE_PERIOD` | the `period` of the phase is shorter than both rounds together |
| `MAINTENANCE_DECODE` | with `decode_batch_rounds`: the two contracts use different batch sizes, or one batch of each stream takes more time than the decoders of both contracts have in that many periods |
| `SPEC_FIELD` | the field stands on the phase |

In the listing `one_basis` of `one_basis.cases`, 4 blocks of 2 data qubits have 1 measure qubit in each
contract. The peak is 8 + 4 = 12 qubits with the field, and 8 + 8 = 16 without it.

### Why it is sound

At every instant a block runs one of the two rounds, so its use is at most the larger of the two loads. The
condition on `period` makes sure that both rounds fit. Decoders are different: a batch of the first round can
still be decoding while the second round runs, so both contracts keep their decoders, and the batch condition
says that these decoders keep up with both streams.

That the controller alternates the rounds is a premise. With `--require-specs` the field must be restated in
`spec inputs.maintenance` of the machine file, like the other model inputs of the contract.

## The compiler

- The option `merge-maintenance` lets the scheduler place a round helper without the background load of its
  block (`Sysc_schedule.call_services`, test `compiler/test/qec_to_sys/merge_maintenance.ml`). The verdict is the VM's.
- A machine file whose `spec inputs.maintenance` holds `check_bases: 1 total` makes the compiler split the
  checks into the phases `x` and `z` (`Code.with_basis_phases`) and print the two contracts.

## How it is checked

| Cases in `ftq_vm/ocaml/test/cases` | What they cover |
|---|---|
| `round_credit.cases` | the field on and off, another gadget, symbolic and unaligned blocks, loops, overlapping calls, two blocks, a guarded call, decoders and qubits, the limit by the call's charge, each refusal |
| `one_basis.cases` | the field on, off and equal to 2, a short period, no phase, two phases, the field on a phase |
| `review_r5.cases`, `review_r5b.cases` | a round body with a fixed data address; the sum of the decoders and the count of rounds |

## Limits

- `round_credit` covers data blocks only. A round on a `patch` allocation is not credited, although the
  scheduler counts on it with `merge-maintenance`, so the VM can refuse such a listing.
- A call whose block is a symbolic expression is not credited, also when every value is a whole block.
- `check_bases` covers a base contract with one phase.
- Neither rule has a Lean proof.
