# Contracts that the compiler derives and the VM checks

A `.sysprog` listing prints a contract (`spec G: resource {...}`) for each gadget, for the program and for
the maintenance of idle blocks. With the option `derive-contracts`, the staged compiler computes every
number of these contracts from the schedule it wrote, and the resource VM, with `--require-specs`, measures
every contract against a body in the listing. A number is then either derived by the compiler and verified
by the VM, or it is a model input that stands in the machine file and is only copied. No gadget
contract is written by hand, and none goes unchecked.

Related: [QEC_TO_SYS_PASSES.md](QEC_TO_SYS_PASSES.md) (the compiler and its options),
[MachineSpectable.md](../../MachineSpectable.md) (the machine file and what a gadget contract means),
[PROGRAM_STAGE_FOLDERS.md](PROGRAM_STAGE_FOLDERS.md) (the folder of a compiled machine point),
[ftq_vm/README.md](../../ftq_vm/README.md) (the VM).

## Use

```
qec_sys_staged x.qec --machine M.machine --point P.inputs --opt ...,derive-contracts -o x.sysprog
resource_vm x.sysprog --json --require-specs --machine M.machine --inputs P.inputs
```

The compiler refuses `derive-contracts` when

- `--point` is missing: a contract bounds the calls made at one parameter point;
- `--system-spec` is given: no authored contract is read;
- the machine file is not in canonical form (`--canonical-machine` prints it), because the listing repeats that
  text and the VM compares it;
- maintenance is `background` and the machine does not declare `decoder_window_rounds`.

A requirement of the user is a line of `--budgets FILE`, `<gadget or program> <field> <value>`. The compiler
compares it with the derived contract after scheduling and refuses a derived value above it. No scheduling
decision reads it.

`derive-contracts` can change the schedule, because no authored contract is left. A call reserves the derived
peaks of its callee (`actual-services`), the decoders of background maintenance are derived
(`derive-decoders`), and a gadget is scheduled against the machine and not against an authored budget. The
printed contracts are computed after scheduling and change nothing.

## The gadget contract

```
spec spacelikeTrip_cuccaroMAJ:
  resource { qubits: 230449 total, runtime: 333440 ns, service_window: 0 .. 333440 ns, gates: 107312 total, factories: 1 total, decoders: 143 total, classical_data_bandwidth: 215488 bits/us, qubit_routing_bandwidth: 64841 qubits/us, ancilla_bandwidth: 75764 qubits/us }
```

(from `FormalRV/Audit/GidneyEkera2021/GE2021.sysprog`). The fields are literals, in this order. Each is a
bound over all calls of the gadget at the point.

| Field | Meaning | How the compiler derives it |
|---|---|---|
| `qubits` | the most ancillas the body holds at once, plus the qubits that its caller lends it | `Sysc_qubits`: the live peak of the printed body at the called arguments, plus the size of the union of the lent addresses |
| `runtime` | the longest span of a call | upper end of the declared span over the instance box of the gadget |
| `service_window: LO .. HI ns` | the part of the call that holds every service reservation | earliest start and latest end of the operations with a demand |
| the six services | the most of each service in use at once | the peaks of the schedule, each callee at its own printed peaks, plus the maintenance load of the encoded ancilla blocks that the body holds |

The instance box (`Sysc_box.compute`) gives an interval for every formal argument: the hull of the arguments
over all calls, from the program downwards. A caller reserves the printed peaks over the printed window.

- **A gadget that no call reaches** keeps its body and gets no contract. The compile report lists it as
  unreached.
- **A value without a literal bound** is printed at the capacity of the machine: a service is then listed as
  `capacity_fallback`, and `qubits` as `qubits_at_machine`, with the reason. A span without a literal bound is
  refused.
- **A service peak above the machine** is refused, with every such gadget in one message.
- **A gadget with more qubits than all of its callers** is refused as an error of the derivation
  (`Sysc_qubits.check`).

`region-qubits` counts `qubits` per summarized region of calls instead of per call. It serves programs
that the VM walks one loop of calls at a time. The report lists where the two counts differ.

## The program contract

`spec program` has exactly `qubits` and `runtime`.

- `qubits` is the data register, the measure qubits of its maintained blocks, the live peak of the program,
  and, with `factory-supply`, the workspace of the factories.
- `runtime` is the span at the point, and with `factory-supply` one factory latency more.

The program has no service contract. The report compares its peaks plus the background maintenance with the
machine (`root_precheck`). This sum is an upper bound, so the compiler refuses it only when the
maintenance alone exceeds the machine; otherwise the VM decides.

## The maintenance contract

One line before the gadgets declares who keeps idle blocks alive.

| Declaration | Listing | What the VM requires with `--require-specs` |
|---|---|---|
| `maintenance background` | one `spec maintenance` per code, and one per check phase | the contracts, each with a `round_body` |
| `maintenance explicit G(0, 0, 0)` | the idle rounds are operations; no maintenance contract | the program calls the round gadget `G` on the data register, and `G` is one fixed round. The compiler prints `none` when the program calls no such round. |
| `maintenance none` | nothing keeps idle data alive | only the declaration; the verdict records it |

A program with a data register and none of these lines is refused (`MISSING_SPEC`). For `explicit`, the VM
does not check that every block gets its rounds; check L2 of the compiler does
([QEC_TO_SYS_PASSES.md](QEC_TO_SYS_PASSES.md#47-checks-of-the-final-listing)).

An example of `background`, from the same listing:

```
spec maintenance:
  resource { block_qubits: 729 total, measure_qubits: 728 total, gates: 704 total, decoders: 1 total, classical_data_bandwidth: 1456 bits/us, ancilla_bandwidth: 2912 qubits/us, round: 1075 ns, decode_batch_rounds: 9 total, buffer_bits: 7280 bits }
  round_body surfaceRound(0, 0, 0)
```

`round_body` names one call that is one round of one block. The compiler adds the round gadget to the listing
when the program itself does not call it. Before the program, the VM walks that call and compares. The body
must be a fixed list of statements that its arguments only shift, and it must not use a factory, a premise or
the frame table.

| Field | Source | Check of the VM |
|---|---|---|
| `block_qubits` | the code | equal to the data qubits that the body touches, one contiguous block; the data register is whole blocks |
| `measure_qubits` | the round gadget | at least the syndrome bits that the body writes and the ancillas that it holds |
| `round` | span of the round gadget | equal to the duration of the body |
| `gates`, `classical_data_bandwidth`, `ancilla_bandwidth` | peaks of the round gadget | at least the measured peaks; the VM charges the declared value |
| `qubit_routing_bandwidth` | routing peak of the round gadget; absent when it is 0 | must be declared when the body routes |
| `decoders`, `decode_batch_rounds` | the least number `k` of decoders that keeps up, then the least batch `r` | recomputed: one job of `r` rounds ends within `k * r * round` |
| `buffer_bits` | `measure_qubits * decoder_window_rounds` | the same product |
| `syndrome_bits` | the round gadget of a check phase | at least the syndrome bits that the body writes |
| `period` (check phase), `idle_period`, `check_bases`, `logical_ancilla`, `blocks` (several codes) | model inputs | restated in the machine file and equal there; `round <= period` |

With several codes the contracts are named `maintenance@<Code>` and `maintenance@<Code>.<phase>`, and each opens
with `blocks`. A phased code uses its phase of period 1 as the base contract; background maintenance of a code
without such a phase is refused.

**Model inputs.** A field that no body can verify stands in the machine file as
`spec inputs.<contract>:`, for example

```
spec inputs.maintenance@RepCat13:
  resource { blocks: 406 total, logical_ancilla: 1 total }
```

The compile report prints the blocks that the machine file needs. The VM refuses a model input that is not
restated, that differs, or that it verifies itself.

`reserve-maintenance` and the maintenance load of encoded ancilla blocks use the same numbers as the printed
contract (`Service_demand.maintenance_services`).

**Room for a round.** A round may hold at most the qubits of the machine less the data register and, under
background maintenance, less the measure qubits of its blocks. `round-room=K` lowers that bound for a program
that holds other ancillas during its rounds.

## Refusals of the VM

| Code | Reason |
|---|---|
| `MODE` | An option that does not judge the whole listing by its printed contracts is set together with `--require-specs` |
| `MACHINE_MISMATCH` | The machine block or a factory contract of the listing differs from the file of `--machine` |
| `MISSING_SPEC` | A called gadget, or a field, has no contract |
| `SPEC_NOT_CONSTANT` | A field of a gadget or program contract is not a literal |
| `UNCHECKED_SPEC` | No body was measured against a contract: the gadget is not called, the maintenance contract has no `round_body`, or the name belongs to nothing |
| `UNCHECKED_FIELD` | No check reads a field, or a model input is not restated in the machine file |
| `GADGET_BUDGET` | The measured qubits or runtime of a call exceed the contract |
| `GADGET_PROFILE_NOT_ADMITTED` | A measured service exceeds the contract |
| `GADGET_WINDOW` | The window is malformed, or a service is used outside it |
| `MAINTENANCE_ROUND` | The `round_body` is not one fixed round of one block, or exceeds its contract |
| `MAINTENANCE_DECODE` | The decoders do not keep up, or the batch exceeds `decoder_window_rounds` |
| `MAINTENANCE_INPUT` | A `spec inputs` field differs from the contract, or is one that the VM verifies |
| `MAINTENANCE_MODE` | The declaration and the listing disagree |

`--collect-contract-violations` lists all fields that are too small in one run and ends with
`CONTRACTS_NOT_ADMITTED`. It never gives an accepting verdict when there is one.

A refusal of a derived contract is an error of the derivation or a real limit of the machine. It is corrected
in the compiler. Copying the VM's measurement into the listing would hide the disagreement.

## Checks

- `compiler/test/qec_to_sys/derive_checks.ml` compiles two programs and repeats every shared step of the derivation
  (`SYSC_QUBITS_CHECK=1`, `SYSC_BOX_CHECK=1`): `dune build @test/qec_to_sys/runtest-derive_checks` in `compiler/`.
- `ftq_vm/ocaml/test` has cases of accepted and refused contracts: `dune test` in `ftq_vm/ocaml`.
- `python3 scripts/check_audit_layout.py` checks the stored machine points, among others that a gadget
  without a contract is one that the compiler and the VM both list as unreached.

## Limits

- No Lean theorem says that a derived value bounds what the VM measures. The VM's measurement decides.
- A contract holds for the calls made at its point, not for other parameters.
- A bound is not always tight. Fields at the capacity of the machine are sound and say nothing more.
- The contract hides the services, the window and the span of a callee. The VM still reads the callee's body
  for the storage it returns, its record windows and its classical memory.
- Factory contracts are model inputs. No check looks inside a factory.
