# Machine specification

[FormalRV](README.md) · [Resource VM and instruction reference](ftq_vm/README.md) ·
[Specifications of the examples](FormalRV/Examples/SYSTEM_SPECIFICATIONS.md)

A `.sysprog` listing is scheduled on one declared machine. The declaration says how long each primitive
operation takes and how much the hardware can do at the same time. The compiler reads it to place the
operations, and the resource VM reads the same text to check the result. Neither supplies a default: a
missing value is an error, never a guess.

One format serves every platform. Superconducting qubits, neutral atoms and trapped ions differ in the
values, not in the fields.

## An example

A `.machine` file holds one `machine` block and the contracts of its magic-state factories. This is the
input of the Gidney-Ekerå 2021 audit, in part:

```text
machine { qubits: 19248768 total, decoders: 12276 total, factories: 28 total,
          classical_data_bandwidth: 17873856 bits/us, qubit_routing_bandwidth: 1862784 qubits/us,
          ancilla_bandwidth: 35747712 qubits/us, max_parallel_gates: 8936928 total,
          decoder_bandwidth: 728 bits/us,
          gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns,
          route_latency_ns: 100 ns, decoder_latency_ns: 9450 ns, magic_state_latency_ns: 135000 ns,
          pauli_frame_update_ns: 40 ns, decoder_window_rounds: 10 total }

spec factory_ccz:
  resource { output_qubits: 2187 total, workspace_qubits: 142688 total, latency: 135000 ns,
             gates: 66248 total, decoders: 91 total, classical_data_bandwidth: 132496 bits/us,
             qubit_routing_bandwidth: 2187 qubits/us }
```

Give the file to the compiler with `--machine FILE`, or place it beside the `.qppm` source as
`<stem>.machine`. The compiler copies the block into the `.sysprog` it writes, and the VM compares the two
when it is started with `--machine FILE`.

## Required fields

### Capacities

At every instant the sum of the reservations in progress must stay within each capacity.

| Field | Unit | Bounds |
|---|---|---|
| `qubits` | `total` | physical qubits allocated at one time: data, ancillas and factory workspace |
| `max_parallel_gates` | `total` | physical gates in progress |
| `factories` | `total` | magic-state requests in progress |
| `decoders` | `total` | decoding jobs in progress |
| `classical_data_bandwidth` | `bits/us` | measurement records sent to decoders and to frame updates |
| `qubit_routing_bandwidth` | `qubits/us` | qubits moved by `route` |
| `ancilla_bandwidth` | `qubits/us` | ancilla qubits prepared by `request_ancilla` |

### Durations

Every duration is positive.

| Field | Time of |
|---|---|
| `gate1q_ns` | a one-qubit gate |
| `gate2q_ns` | a two-qubit gate |
| `measure_ns` | a physical measurement |
| `reset_ns` | the preparation of ancilla qubits (`request_ancilla`) |
| `route_latency_ns` | a `route` |
| `decoder_latency_ns` | a decoding job, after its input has arrived |
| `magic_state_latency_ns` | a magic-state request whose factory contract states no latency |
| `pauli_frame_update_ns` | a Pauli-frame update, a `parity` of records, and the evaluation of a record guard |

## Optional fields

| Field | Unit | Meaning |
|---|---|---|
| `decoder_bandwidth` | `bits/us` | syndrome that one decoder takes in per unit of time |
| `decoder_window_rounds` | `total` | rounds of syndrome that a decoder keeps for each maintained block. The VM needs it to bound a decoding batch of idle blocks and to compute their classical memory |
| `classical_memory` | `bits` | classical bits that may be live at one time |
| `decoder_latency_model` | `ns` | the decoder's latency as a function of its input, [below](#decoder-latency-as-a-function-of-the-input) |

An unknown field is refused, and so is a field that appears twice.

## Units

Every value carries its unit, also when the field name ends in `_ns`: a bare number is refused.

| Unit | For |
|---|---|
| `total` | counts |
| `ns` | times; `us` is also accepted and converts exactly to nanoseconds |
| `bits` | classical memory |
| `bits/us` | classical rates |
| `qubits/us` | rates of qubits moved or prepared |
| `ppq` | the error rate of a factory contract, in parts per 10¹⁵; `ppm`, `ppb` and `ppt` (parts per 10⁶, 10⁹ and 10¹²) are also accepted |

The values are natural numbers. There is no rounding: a fraction, a unit of the wrong dimension and an
unknown unit are three distinct errors.

| Input | Result |
|---|---|
| `measure_ns: 550` | refused: missing unit |
| `measure_ns: 550 total` | refused: wrong dimension |
| `classical_data_bandwidth: 64 checks/cycle` | refused: unknown unit |
| `route_latency_ns: 1 us` | accepted as 1000 ns |

## How a rate is charged

An operation that transfers or prepares `N` items in `D` nanoseconds reserves `ceil(1000·N/D)` items per
microsecond during its whole interval `[start, start + D)`. This is a reservation, not an average over the
program: there is no allowance for bursts, and a request that is too large for the machine is refused.

The compiler splits a request that does not fit:

- **Ancilla preparation** is divided into requests of at most `floor(ancilla_bandwidth · reset_ns / 1000)`
  qubits, each lasting `reset_ns` ([example](FormalRV/Examples/AncillaPreparation)).
- **A decoding job** keeps all its records and gets an explicit input phase, `decode_syndrome rounds=27
  input_ns=1500 ns`. The job then holds its decoder for the input phase and the latency together
  ([example](FormalRV/Examples/SizedDecode)).
- **The syndrome of repeated rounds** is decoded in batches of complete rounds, so that the age of a record
  does not grow with the number of rounds ([example](FormalRV/Examples/StreamingMaintenance)).

A qubit counts against `qubits` from its allocation to its explicit release. Completing a preparation frees
the bandwidth, not the qubit.

## Decoder latency as a function of the input

`decoder_latency_ns` is one number for every job. A decoder's work grows with its input, so the machine may
instead state the latency as an expression in `n`, the number of bits that a job reads:

```text
machine { ..., decoder_latency_ns: 10000 ns, decoder_latency_model: 10000 + 1000*n/624 ns }
```

- **Grammar.** Natural numbers, `n`, `+`, `*`, `/` by a positive constant (rounded down), `^` by an exponent
  without `n`, parentheses, and `log2(x)`, which is ⌈log₂ x⌉ and 0 for `x ≤ 1` (a listing prints it as
  `log2[x]`). `-` and `%` are refused, so the latency never falls as the input grows. Examples:
  `10000 + 2*n`, `5000 + n*log2(n)/4`, `10000 + n^2/1000000`.
- **A batch decode** of `n` bits lasts `F(n)` after its input. The input is taken in during the latency when
  it fits at the decoder's rate (`decoder_bandwidth`, else `classical_data_bandwidth`), and in an input phase
  before it otherwise.
- **A streamed decode**, `decode_syndrome rounds=R bits=N streamed window_ns=W`, takes its syndrome in while
  the rounds run, in jobs of `w = min(decoder_window_rounds, R)` rounds. After the last round it lasts `F` of
  the last job's ⌈N·w/R⌉ bits, and it holds ⌈F / (W·w/R)⌉ decoders, so that the jobs keep pace
  ([streamed decode](docs/design/STREAMED_DECODE.md)).

`decoder_latency_ns` stays required. The compiler
([`decoder_latency.ml`](compiler/lib/inputs/decoder_latency.ml)) and the VM read the same text and compute the
same numbers.

## Factory contracts

A magic-state request is served by a contract declared beside the machine, not by a field of the machine
block:

| Requested state | Contract |
|---|---|
| T | `spec factory` |
| CCZ | `spec factory_ccz`, else `spec factory` |
| AutoCCZ | `spec factory_autoccz` |
| \|Y+⟩ | `spec factory_y`, else `spec factory` |

| Field | Unit | Meaning |
|---|---|---|
| `output_qubits` | `total` | physical qubits of one delivered state |
| `workspace_qubits` | `total` | physical qubits of the factory. The request allocates them and releases them at its end |
| `latency` | `ns` | time of one request |
| `gates`, `decoders` | `total` | gates and decoding jobs in progress inside the factory |
| `classical_data_bandwidth` | `bits/us` | classical traffic inside the factory |
| `qubit_routing_bandwidth` | `qubits/us` | qubits moved inside the factory |
| `error_rate` | `ppq` | optional: the probability that a delivered state is faulty. The VM adds it up over the requests |
| `output_period`, `delivery` | `ns` | optional, declared together: a factory that produces ahead of demand, one state per `output_period`, handed over in `delivery` ([rule](docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)) |

A contract is an assumption about the factory. The VM charges it in full and does not derive it from a
factory circuit.

## What is not a machine field

Quantities that follow from other declarations are not declared a second time, because a second value could
disagree with the first.

| Quantity | Where it comes from |
|---|---|
| code distance, qubits per patch, checks per round | the `code` line and the code's definition |
| duration of a QEC cycle | the extraction circuit, scheduled with the primitive durations |
| duration of a logical operation | the number of rounds and the schedule of one round |
| reaction time | the measurement, the transfer of its record and the decoding job |
| workspace of a factory | its contract |

## Budgets of gadgets and of the program

A `spec NAME:` block in a listing states what one gadget, or the whole program, may use:

```text
spec pulse:
  resource { qubits: 1 total, runtime: 1000 ns, gates: 1 total, factories: 0 total, decoders: 0 total,
             classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us,
             ancilla_bandwidth: 0 qubits/us }
```

A called gadget declares all six services. A call reserves them for its whole interval, idle time included,
or for the part named by `service_window: LO .. HI ns`. The body must fit the budget, and a caller adds up
the budgets of the calls in progress without counting their contents again. `returned_ancilla_qubits: N total`
states how many ancillas the call hands to its caller. Budgets are upper bounds: they say nothing about the
least work a task needs. [GadgetServices](FormalRV/Examples/GadgetServices) and
[CallStorage](FormalRV/Examples/CallStorage) are examples.

## Guards on measurement records

A block runs under a parity of decoded records. Reading the guard is an operation of its own, a frame update
without a quantum target, which lasts `pauli_frame_update_ns` and pays for its bits also when the body does
not run:

```text
@4000 ns  c[0] -> pauli_frame_update
when c[0]:
  @4500 ns  c[1] -> decode_syndrome  rounds=1
```

`when ¬c[0]:` is the other branch: its body runs when every listed parity is 0. A guard does not mix plain
and negated records. The VM reserves the body of a guard as if it runs, for both signs, and evaluates no
record value. The Lean semantics of listings covers the plain guard, not yet the negated one.

## Where the format is implemented

| Component | File |
|---|---|
| Compiler | [`compiler/lib/syntax/machine_decl.ml`](compiler/lib/syntax/machine_decl.ml) |
| Resource VM | [`ftq_vm/ocaml/resource_vm.ml`](ftq_vm/ocaml/resource_vm.ml) |
| Lean reader (it refuses `decoder_latency_model`) | [`FormalRV/QParamSpecSys/Core/MachineUnits.lean`](FormalRV/QParamSpecSys/Core/MachineUnits.lean) |
| Lean checks of a schedule against a machine | [`FormalRV/QParamSpecSys/Machine/MachineContract.lean`](FormalRV/QParamSpecSys/Machine/MachineContract.lean) |
