# The frame table, the factory supply and the idle cadence

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) ·
[Machine fields](../../MachineSpectable.md)

This document describes three rules of the resource VM that a listing switches on by its syntax. The frame
table lets a Pauli frame update run without occupying its target qubit. The factory supply models magic state
factories that produce ahead of demand. The idle cadence counts the syndrome rounds of blocks that wait in
storage at a slower rate. A listing without the syntax of a rule is judged as if the rule did not exist.

The rules are part of `ftq_vm/ocaml/resource_vm.ml`. The VM README describes the
[resource model](../../ftq_vm/README.md#the-resource-model) that they extend.

## Rule 1: the frame table

```
c[0] -> pauli_frame_update table X data[1]
```

A plain `pauli_frame_update` holds its target qubits while it runs. No physical operation acts on them: the
classical controller records the Pauli in a table. With the word `table` the update holds no qubit, so a gate
on the target may overlap it. Its duration, its record reads and its classical bandwidth are charged as for a
plain update.

### What replaces the hold

Holding the qubit gave two guarantees, and the rule gives both in another way.

| Guarantee | How the rule keeps it |
|---|---|
| A later guard sees the update | The table is one cell. Every update writes it and every `when` reads it, under the [record rules](VM_RECORD_READINESS.md) |
| The target exists | An ancilla target must be allocated during the whole update, and every target must lie in its register |

The rules for the cell, in a listing that has at least one table update:

- A guard waits for every update that is issued before it on the clock, in its own frame, in a call, in
  another trip of a loop, or in a caller.
- A plain update with targets writes the cell too. An update without targets, which is how the compiler prints
  the selection of a guard, reads the cell and writes nothing.
- An update inside the body of a guard comes after the choice to run the body, and does not block that guard.
- A summary keeps the start and the end of each update (at most 64 merged windows per frame), so a guard in a
  loop with overlapping trips is not refused for an update of a later trip that has not begun.

One cell is enough, because a guard reads the whole table.

### Refusals

| Code | Cause |
|---|---|
| `RECORD_NOT_READY`, `LOOP_RECORD_NOT_READY` | A guard starts before an update issued earlier completes, in a frame or between trips |
| `USE_BEFORE_ALLOCATION` | An ancilla target is not allocated, or its allocation is not complete when the update starts |
| `USE_AFTER_RELEASE` | An ancilla target is released before the update ends |
| `REGISTER_BOUNDS` | A target lies outside its register |
| `FRAME_TABLE` | An update without targets after `table`, or an input table named like a register (`c`, `syndrome`, `s`, `data`, `ancilla`, `d`, `a`) |
| `MAINTENANCE_ROUND` | A maintenance round body updates the frame. It runs outside the clock of the program, so no guard could wait for it |

### Example

The listing `flat` of `ftq_vm/ocaml/test/cases/frame_table.cases` is validated. With a plain update in its
third line it is refused with `QUBIT_BUSY`, because `H data[1]` runs at the same time:

```
  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @100 ns  c[0] -> decode_syndrome  rounds=1
  @200 ns  c[0] -> pauli_frame_update table X data[1]
  @200 ns  H  data[1]
  @300 ns  c[0] -> pauli_frame_update
  when c[0]:
    @350 ns  H  data[2]
```

### Compiler side and limits

The compiler option `software-frames` prints the table form.

- The VM checks what the listing states. It does not check that the listing names every update of the program,
  or the right target.
- The check follows the clock. An update issued after a guard has read the table is not waited for, whatever
  the source program says. The scheduler keeps the source order between guards and updates
  (`Service_demand.software_frames`). This is not proved in Lean.
- Merged windows only grow, so some correct schedules with many updates are refused.
- The Pauli frame's classical memory is charged for every listing with `--classical-memory`, two bits per
  qubit of the peak. The table adds nothing to it.

## Rule 2: the factory supply

```
spec factory_ccz:
  resource { output_qubits: 3 total, workspace_qubits: 10 total, latency: 1000 ns, gates: 1 total,
             decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us,
             output_period: 1000 ns, delivery: 100 ns }
```

In the default model a `request_magic` starts a factory and waits for its whole latency. A factory that runs
all the time finishes a state before it is asked for. A contract that declares `output_period` P and
`delivery` D describes such a factory: it makes one state per period and hands it over in time D.

### Declaration

The fields belong to `factory`, `factory_ccz`, `factory_autoccz` and `factory_y` only (`SPEC_FIELD`
elsewhere).

| Condition | Refusal |
|---|---|
| `output_period` and `delivery` are declared together | `FACTORY_SUPPLY` |
| `latency` L, `output_qubits`, `workspace_qubits`, `gates`, `decoders`, `classical_data_bandwidth` and `qubit_routing_bandwidth` are declared | `MISSING_SPEC` |
| P, D, L, `output_qubits` and `workspace_qubits` are positive | `FACTORY_SUPPLY` |
| P is at least L | `FACTORY_SUPPLY` |

A factory makes at most one state per latency. A pipelined factory, or one that makes b states at a time, is
declared as more factories in the machine field `factories`, each with P = L and with its share of the
services, rounded up. All fields of a factory contract are read in the global scope of the program, so a loop
index or a gadget parameter with the same name has no effect.

### What is charged

| | Default model | With a supply |
|---|---|---|
| Output qubits of the request | busy for L | busy for D |
| `factories` | one over L | one over [t, t + P) for a request at time t |
| Workspace and services of the factory | during the request | for the whole run, for each of the F factories of the machine |
| Runtime | as scheduled | plus one latency, in which the factories make their first states |

For every supply contract, requested or not, the run is charged F × (`workspace_qubits` + `output_qubits`)
qubits, F times the contract's gates, decoders and bandwidths, and the ancilla bandwidth to prepare those
qubits once per latency. The verdict states this under `factory_supply`. With several supply contracts the
machine is charged F factories of each.

Refusals are the usual ones: `CAPACITY_NOT_ADMITTED` when more than F requests fall in one period or the
constant load does not fit the machine, `PROGRAM_BUDGET` when `spec program` leaves out the warm-up or the
workspace, and `CALL_SPAN` when a call ends before the period of its last request does.

### Why it is sound

Let requests use the F factories in turn. If at most F of the windows [t, t + P) overlap at any time, request
i + F comes at least P after request i. The factory of request i + F has then had a full period, and P is at
least L, so its next state is finished. The first state of each factory is finished during the warm-up. The
model needs only the number of earlier requests, so a guard that is decided late does no harm: a request that
does not run removes a window.

`FormalRV/Resource/Runtime/FactorySupply.lean` proves this: `windows_spaced`, `previous_on_slot`,
`ready_by_request`, and `period_needed`, which shows that the condition P ≥ L cannot be dropped. The file
proves the statement about windows. That the VM computes the peak of those windows is tested, not proved. The
summaries can only count too much: a call must span its windows, overlapping trips are charged over the whole
trip, guards count as taken, and a case counts its larger arm.

**Factories that make batches.** For b states every T, declared as b factories with P = L = T,
`batch_takes_le` and `batch_taken_is_finished` show that no batch is overdrawn and that each batch is finished
when it is used. A factory that starts its next batch only after the last state is taken can serve fewer
schedules. For such a factory a pause of T before each new batch is enough (`consumed_batch_ready`,
`first_batch_ready`, `pause_active`, `pause_keeps_order`). With R requests the runtime then grows by at most
⌊(R − 1) / b⌋ · T. `service_check batch` in `compiler/bin` computes this bound from a verdict. It is a
separate figure, not part of the verdict.

### Compiler side and limits

The compiler option `factory-supply` schedules under this rule. A machine file that declares a supply is
refused without the option.

- The production rate is a machine value. For a factory that rejects some outputs, the declared P and L are
  effective values, and the VM does not bound the chance of a stall. `service_check factory` evaluates that
  assumption outside the verdict.
- A finished state may wait in its factory. The `error_rate` of the contract has to cover the wait. The VM
  cannot see it.
- The circuit of the factory is not compiled or checked.

## Rule 3: the idle cadence

```
spec maintenance:
  resource { block_qubits: 2 total, measure_qubits: 1 total, ..., round: 200 ns, idle_period: 1000 ns }
  round_body rb(0)
```

`spec maintenance` charges every data block one syndrome round per `round`, for the whole run. Some
architectures run the rounds of a stored block less often than those of a block in use. The field
`idle_period` P states the time between two rounds of a stored block. The VM then reports how many rounds run
at each rate.

### Declaration

The field stands on `spec maintenance` only (`SPEC_FIELD` elsewhere). `IDLE_MAINTENANCE` refuses it when P is
not positive or is below `round`, when `round` or `round_body` is missing, when the listing has maintenance
phases or contracts per code, and when the round body's block does not start at a multiple of `block_qubits`.

P is an input of the machine model and nothing in the listing verifies it. With `--require-specs` it must be
restated in `spec inputs.maintenance` and agree with the machine file (`UNCHECKED_FIELD`,
`MAINTENANCE_INPUT`).

### What is counted

Block j is `data[j·b, (j+1)·b)` with b = `block_qubits`. It is busy during every action of the program frame
that names one of its qubits. A call counts with the windows of its borrowed qubits, a guard counts as taken,
and a case counts all its arms. A gap of s ns between two busy times, or at an end of the run, is treated as
follows:

- n = ⌊s / `round`⌋ − 2 active rounds are removed. One round into and one round out of storage stay active;
- ⌈n · `round` / P⌉ storage rounds are added;
- with n ≤ 0 nothing changes.

| Field under `location` | Meaning |
|---|---|
| `block_rounds` | All rounds at the active rate, as without the rule |
| `block_rounds_active` | `block_rounds` less the removed rounds |
| `block_rounds_idle` | The storage rounds |
| `idle_stretches`, `block_idle_ns` | The number of counted gaps and their stored time |
| `idle_blocks_never_used` | Blocks that no action names |
| `idle_period_ns`, `idle_checked` | P, and whether the gaps were computed |

The services and the classical memory stay charged at the active rate for the whole run. Patches allocated
with `request_ancilla … patch` count as active.

The case `idle_counts` of `idle_cadence.cases` has four blocks, a round of 200 ns and P = 1,000 ns, over a run
of 10,100 ns. It counts 40 storage rounds and 11 active rounds in place of 202 active ones.

### Rule 3b: one window per trip

A loop of the program frame would hide every gap between its trips, since its windows span the whole loop. For
an `every` loop whose trips start exactly one period apart, a window on `data[c + k·v, +len)`, with trip index
v, a constant c and a constant k ≠ 0, is split into one window per trip. The split serves the idle count only.
The qubit checks keep the window of the whole loop. These keep the whole window as well:

- a `step` loop, a loop whose period is charged from a bounded table, and a loop walked by residue classes;
- a site that does not move with the trip index, or moves in another way;
- a loop inside a call, and windows beyond one million trips in one loop.

### Why it is sound

The busy times come from the same actions the qubit checker uses. Each is a lower bound of the start and an
upper bound of the end of the uses it stands for. For rule 3b, trip j starts exactly j periods after the
first, so its uses lie in its own window. A reported gap therefore holds no use of the block.

For P ≥ `round` the counts have three properties:

- joining two gaps, or lengthening one, never adds an active round, so a coarser view of a program never
  counts fewer active rounds than its written-out form;
- the same holds for the sum of active and storage rounds;
- `block_rounds_active` + `block_rounds_idle` · P / `round` is at least `block_rounds`, so no part of the run
  is left out.

In a success estimate the two counts need two error rates. `idleSplit_ge` in
`FormalRV/Descent/Passes/Noise/IdleCadence.lean` shows that the split never gives a smaller error budget than
all rounds at the active rate, if one storage round is charged at least the budget of P / `round` active
rounds.

### Limits

- The VM takes block j to be the range above. It checks the round body for this, not every address of the
  program.
- `block_idle_ns` is not an achievable storage time. A guarded use splits a gap even if it does not run, and
  the end of the run is its upper bound.
- `--bounds-only` keeps no actions, so nothing is idle and `idle_checked` is false. The same holds when the
  computation exceeds its work limit.
- A call shows no gap inside it. The compiler option `root-inline` replaces calls of the program frame by
  their bodies.

## How the rules are checked

`dune runtest --root ftq_vm/ocaml` runs these case files of `ftq_vm/ocaml/test/cases`. Many cases stand beside
the same program written out.

| File | Cases | Covers |
|---|---|---|
| `frame_table.cases` | 91 | Rule 1: overlap, order of guards and updates, calls, loops, arms, liveness of ancilla targets, refusals |
| `factory_supply.cases` | 72 | Rule 2: bursts, loops, calls, arms, declarations, the scope of contract fields |
| `idle_cadence.cases` | 39 | Rule 3: counts, refusals, calls, loops, guards, supply and routes |
| `idle_trips.cases` | 8 | Rule 3b |

`compiler/test/qec_to_sys/software_frames.ml`, `compiler/test/qec_to_sys/factory_supply.ml` and `compiler/test/qppm_passes/root_inline_tests.ml` test
the compiler options.
