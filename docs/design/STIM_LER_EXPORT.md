# Simulated logical error rates from `.sysprog` schedules

[Documentation guide](../README.md) · [Why the noise follows the schedule](SCHEDULE_NOISE_JUSTIFICATION.md) ·
[Logical noise by location](LOGICAL_NOISE_LOCATIONS.md) · [`.qec` to `.sysprog`](QEC_TO_SYS_PASSES.md)

`sys_stim` turns a gadget of a compiled `.sysprog` listing into a noisy Stim circuit. The noise comes from a
hardware profile and from the times printed in the listing: how long each qubit waits, which operations run
beside it and how often it is routed. Sampling the circuit gives the logical error rate of the schedule that
was compiled, not of an ideal round of the code.

The rates feed the bound of [LOGICAL_NOISE_LOCATIONS.md](LOGICAL_NOISE_LOCATIONS.md), which subtracts from the
ideal success probability a sum of (number of locations) times (error rate of a location). The resource VM
counts the locations. This tool replaces an asserted rate by a simulated one.

## 1. A first run

The memory experiment of the distance-3 round in
[`ZZmerge.sysprog`](../../FormalRV/Examples/QParamPPM/ZZmerge.sysprog), under the superconducting preset:

```sh
compiler/_build/default/bin/sys_stim.exe memory FormalRV/Examples/QParamPPM/ZZmerge.sysprog \
  --gadget surfaceRound --code surface --distance 3 --rounds 3 --basis Z \
  --noise compiler/test/fixtures/sys_stim/si1000.noise -o memory.stim --summary memory.json
```

| Command | Result |
|---|---|
| `memory` | one block prepared, a round gadget called `--rounds` times, every data qubit read. The gadget's formals are `dbase`, `abase` and `cbase` |
| `program` | the program body, or one call of a gadget with `--call`, between the preparation and the readout of the listed blocks |
| `logical` | no circuit: the fault locations of a `.qppm` and the effect of each fault ([Logical noise by location](LOGICAL_NOISE_LOCATIONS.md)) |
| `census` | the intervals at which the listing repeats each round gadget on one block |
| `distance` | the graph-like distance of a Stim error model |
| `fit` | rates, confidence bounds and extrapolations from sinter's counts |

The comment at the head of [`compiler/bin/sys_stim.ml`](../../compiler/bin/sys_stim.ml) lists the options.

## 2. Pipeline

```text
.sysprog text ──────► parse ─► unroll one gadget or program into timed operations
machine latencies ──►                          │
.noise profile ─────► rates at this machine    │   preparation, cadence and readout (the experiment)
                                 └──────► noisy circuit ◄── detectors and observables, checked without noise
                                                │
                                     .stim file and a JSON summary
                                                │
                        Stim, sinter and a decoder (external programs) ─► counts
                                                │
                            sys_stim distance, sys_stim fit ─► rates and bounds
```

The reader takes the printed text, as the VM does, so a result describes the artifact itself. Stim, sinter and
the decoder are external programs. What decides whether an experiment is correct is OCaml: the detectors, the
observables, the distance search and the statistics.

| Part | File in `compiler/lib/sys_to_stim` |
|---|---|
| Unrolling into timed operations | `sys_expand.ml` |
| Noise profiles and their rates | `noise_profile.ml`, `pauli_lindblad.ml` |
| Records, detectors, observables | `record_tracker.ml`, on the stabilizer simulator `Sysc_stab` |
| Timeline, noise and Stim text | `noisy_circuit.ml`, and a module for each part of the circuit in `circuit/` |
| Experiments | `memory_harness.ml`, `program_harness.ml` |
| Distance, contexts, rates | `dem_distance.ml`, `context_census.ml`, `ler_fit.ml` |

Supported operations are one- and two-qubit Clifford gates, measurements, routes, ancilla requests and
releases, linear record parities, `case` on a parameter, guards of Pauli gates on one record band, and
Pauli-frame updates. The exporter refuses by name `request_magic`, `ppm_rotate` and `idle_extract`, guards
over several bands, and guards of anything but a Pauli gate or a frame update.

## 3. Noise model

Every platform model has the same shape: a Pauli channel at each location, plus erasure where the hardware has
it, with a rate that depends on the operation, its duration, the state of the hardware and what runs beside
it. The exporter uses sparse Pauli-Lindblad rates driven by the schedule. A probability is computed from
measurable parameters (coherence times, gate, readout and reset errors, loss rates) and from real durations,
never from a constant per layer. [SCHEDULE_NOISE_JUSTIFICATION.md](SCHEDULE_NOISE_JUSTIFICATION.md) gives the
reasons and the sources.

### 3.1 Activities

A live qubit is either busy with an operation (`gate1q`, `gate2q`, `measure`, `reset`, `route`) or idle. The
durations are the machine's latencies. A data qubit is live from the experiment's preparation, an ancilla from
its `request_ancilla`, until it is read or released.

### 3.2 Continuous noise

An activity carries rates `r_X`, `r_Y`, `r_Z` per nanosecond. Over a window the integrated weights
`w_P = ∫ r_P dt` give the Pauli fidelities

`f_X = exp(−2(w_Y + w_Z))`, `f_Y = exp(−2(w_X + w_Z))`, `f_Z = exp(−2(w_X + w_Y))`

and the channel `p_X = (1 + f_X − f_Y − f_Z)/4`, and cyclically. Windows compose by adding their weights. This
is exact, so a longer wait is exactly a larger channel. The idle noise of a gap is emitted just before the
qubit's next operation. A qubit that was measured and is next reset or released carries none in between.

| Channel | Rates | Meaning |
|---|---|---|
| `relax t1=T1 t2=T2` | `r_X = r_Y = 1/(4·T1)`, `r_Z = 1/(2·T2) − 1/(4·T1)`; refused when `T2 > 2·T1` | twirled amplitude and phase damping |
| `dephase t2=T2` | `r_Z = 1/(2·T2)` | dephasing alone |
| `depolarize1 p per D` | `−ln(1 − 4p/3)/(4D)` on each Pauli | depolarizing with probability `p` over a time `D` |
| `pauli1 px, py, pz per D` | solved from the fidelities; refused when a rate would be negative | a Markovian Pauli process |
| `erase p per D heralded` | a loss rate `−ln(1 − p)/D`, emitted as `HERALDED_ERASE` | loss that is noticed at once |
| `erase p per D unheralded` | that rate divided by four on each Pauli | loss nobody notices before the readout |

### 3.3 Discrete noise

At the start or the end of an operation: `depolarize1 p`, `depolarize2 p`, `pauli1 px, py, pz`, `pauli2` with
15 probabilities in Stim's order, `flip p` (a wrong outcome or preparation), and `erase p heralded` or
`erase p unheralded`. An error model with heralded erasure needs Stim's `--approximate_disjoint_errors`.

A benchmarked gate infidelity `r` is not itself a depolarizing probability: a profile uses `1.5·r` for a
one-qubit gate and `1.25·r` for a two-qubit gate.

### 3.4 Hardware state

A profile can declare counters per qubit, for example the motional quanta `n` of an ion. Operations change
them (`n += 6` on a route, `n = 0` on a reset) and later rates read them. An operation reads the largest value
over its operands.

### 3.5 Neighbors

A listing has no geometry, so the only neighbors are those it shows: `all_live` (every live qubit that is not
an operand), `routed_with` (the other qubits of the same `route`) and `parallel_ops` (operands of operations
that overlap in time). A spectator rule gives these qubits extra continuous noise for the duration of an
operation, for example dephasing while others are measured. The rate applies over the union of the windows,
not their sum: many simultaneous readouts are one readout window for a waiting qubit. A rule marked
`replaces idle` suspends the idle rate for the window.

### 3.6 Origin tags

Every noise instruction carries its origin as a Stim tag: `idle`, `busy`, `gate`, `measure`, `reset`, `route`,
`spectator` or `erase`. `--drop TAG` leaves one origin out, and the change of the logical error rate is that
origin's share.

## 4. Routing noise

A `route` names the qubits that the machine brings together, and the VM charges its bandwidth per named qubit.
Every route carries noise, in up to four forms:

1. transit: each named qubit is busy for `route_latency_ns` at the profile's route rates;
2. a discrete channel on each named qubit at the end, for example `h` SWAP steps of a chain,
   `0.75·(1 − (1 − 4p/3)^h)` with `h = route_latency_ns/gate2q_ns`;
3. heating: a counter that raises later gate errors until a reset;
4. loss, per route or per transit time.

Waiting for routing bandwidth is part of the schedule and appears as idle time. No parameter of a route is a
distance or a speed, because the machine model has only the declared latency. A profile whose route rule is
absent or has no effect at the given machine is refused.

## 5. The `.noise` profile

This is the preset for superconducting qubits,
[`si1000.noise`](../../compiler/test/fixtures/sys_stim/si1000.noise):

```text
noise si1000:
  const p = 0.001
  idle: depolarize1 p/10 per gate1q_ns
  after gate1q: depolarize1 p/10
  after gate2q: depolarize2 p
  before measure: flip 5*p
  after measure: depolarize1 p
  after reset: flip 2*p
  spectator measure all_live: depolarize1 2*p per measure_ns; replaces idle
  spectator reset all_live: depolarize1 2*p per reset_ns; replaces idle
  busy route: depolarize1 p/10 per gate1q_ns
  after route: depolarize1 0.75*(1 - (1 - 4*p/3)^(route_latency_ns/gate2q_ns))
```

The file starts with `noise NAME:`. Each further line is one of these:

- `const NAME = EXPR`, or `state NAME = EXPR` for a counter;
- `TRIGGER: CHANNEL; CHANNEL; …`, where the trigger is `idle`, `busy KIND`, `before KIND`, `after KIND`,
  `spectator KIND RELATION` or `program`. `KIND` is one of the five kinds of [3.1](#31-activities) or a gate
  name such as `CZ`; the rule of a gate name takes precedence over the rule of its kind.

`idle`, `busy` and `spectator` take continuous channels; `before` and `after` take discrete channels and the
updates `NAME = EXPR` and `NAME += EXPR`. An expression has numbers, constants, counters, the machine's
latencies in nanoseconds, `tau` (the operation's duration), `+ − * / ^`, `exp`, `ln`, `sqrt`, `min` and `max`.
A duration is followed by `ns`, `us`, `ms`, `s` or `min`, or is a latency name.

The reader refuses a second rule for one trigger, a profile without an idle rule or without a route rule, one
whose idle or route rule has no effect at the machine, an unknown name, a value that is not a probability, and
`#` comments. Provenance goes into a file beside the profile.

The [presets](../../compiler/test/fixtures/sys_stim/README.md) are `si1000`, `uniform_depolarizing`,
`trapped_ion_qccd` and `neutral_atom`. They are test inputs. A noise model that a paper states is an input of
that paper's audit.

## 6. Detectors and observables

**Detectors.** A detector is a set of measurements whose parity is fixed without noise. Each check has a role
(its ancilla's place in the round, or the instruction and block it belongs to). A measurement is compared with
the previous one of the same role, and the last one with the final readout of the data its ladder touched.
Around a merge the checks change; there the exporter chooses the combination of recent outcomes that reaches
back least far, so that one fault lights few detectors and a matching decoder can use the error model.

Two checks decide whether the choice is right:

- a declared detector must be constant. The stabilizer simulator gives every record an expression in the
  random outcomes, and a parity that is not constant is not declared;
- the detectors must be complete. A record whose expression lies in the span of the earlier ones closes one
  more independent detector, and the number of such records is the dimension of the detector space. An export
  with fewer detectors is refused, because a decoder with fewer detectors overstates the error rate
  (`--allow-incomplete-detectors` writes it anyway).

**Observables.** After preparation the experiment flips the logical operator conjugate to the observable by a
hidden random bit in the noiseless simulation. No detector can then depend on the logical value. In `memory`
the observable must read exactly that bit; in `program` it must be constant up to the hidden bits, and the
summary says which bits it reads. This is the logical action of the program. An observable that is not
deterministic stops the export.

**Pauli frames.** `pauli_frame_update` changes no state. Its Pauli is carried forward through the gates and
flips every later measurement that it anticommutes with, also an ancilla's. An observable is corrected by the
frames that flip an odd number of its records.

**Conditional Paulis.** A reset is a Z measurement with an internal outcome, followed by X on that outcome
(`Sysc_stab.apply_pauli_if`). A guarded Pauli on a record band follows the same rule.

**Background maintenance.** A listing with `maintenance background` keeps its blocks alive by a reservation
and need not print the rounds. The `program` experiment runs them: each interval in which a block is free for
at least one round is filled with its round helper. `--no-maintenance` and `--maintain` override the listing's
declaration, and `--maintain-with LISTING` takes the round helper from another listing of the same code and
machine.

## 7. Distance and rates

`stim analyze_errors --decompose_errors` writes the error model of a circuit. `sys_stim distance` finds in it
the smallest set of graph-like components that lights no detector and flips an observable, by breadth-first
search. This is the number that Stim's `shortest_graphlike_error` reports, an upper bound of the circuit
distance.

### What to simulate

A paper's program runs far more rounds than can be sampled, so the units to simulate are chosen from the
listing.

- **Units.** A listing is built from few gadgets: the round of each code, the merges, the readouts. The
  circuit of a unit is fixed. Its calls differ by context, above all by how long the block waits before the
  next call.
- **The worst context.** `sys_stim census` lists the intervals between two calls of a round on one block,
  without unrolling the program. A longer interval is a shorter one followed by more idle noise, so the
  longest interval is the worst context, and `memory --period NS` simulates it. This takes for granted that
  more noise does not lower the logical error rate. The census sees direct calls only and can overstate an
  interval.
- **Merges and readouts.** `sys_stim program` runs them between a preparation and a readout. A destructive
  logical readout is compiled to a readout of every qubit of the block, not only of the logical operator's
  support (`rest_of_block` in `expand_extract.ml`). With the support alone, one readout error would flip the
  logical outcome and no check would see it.
- **Reaching the target distance.** `sys_stim fit` reads sinter's CSV. Each point gets a rate per round and a
  one-sided Clopper-Pearson upper bound (confidence 0.999 unless stated). Two extrapolations follow: a fit
  `ε(d) = A/Λ^((d+1)/2)` over distances, which is an estimate; and, with `--circuit-distance`, a bound at the
  target distance from samples at `λ` times the noise, `ε(1) ≤ ε(λ)·λ^(−t)` with `t = ⌈d_c/2⌉`. The bound
  holds if `ε(λ)/λ^t` does not decrease between 1 and `λ`; the command reports whether the samples agree with
  this.

### The paper's own noise rule on the compiled schedule

A paper usually states one error probability per operation and says nothing about waiting. On a schedule with
real durations this leaves one free parameter, the idle rate. The comparison with the paper takes four steps:

1. Write the paper's rule as a profile: `p` after every gate, before every measurement and after every reset,
   and an idle rate `q` per unit of time.
2. Find the `q` at which the compiled round, called back to back, reaches the paper's rate at the paper's
   distance. For a qubit with `T1 = T2 = T`, a Pauli error `q` over a time `t` corresponds to `T ≈ 3t/(4q)`,
   so this is the coherence the paper needs and does not state.
3. Simulate the other contexts at that `q`: the longest wait, a merged round, a CNOT by merges.
4. Charge each context its own volume. `export_hierarchy --context-counts ARTIFACT.qec INPUTS` counts merges,
   merged block-rounds, logical measurements and magic states of a `.qec`; the VM counts all block-rounds.
   `sys_stim fit --term NAME:VOLUME:KEY=VALUE,…` multiplies each volume by the fitted upper rate of its
   context and adds the terms. `--premise A,LAMBDA` prints the ratio to the paper's law `A/Λ^((d+1)/2)`.

This separates two questions: whether the stated noise rule fits the hardware, and whether the compiled
schedule keeps the paper's rate under the paper's own rule.

### Hook order

A fault on a check's ancilla between two of its gates spreads the check's Pauli to the data qubits that the
ladder has still to reach. When the last two data qubits of a weight-4 check lie along a logical operator of
the same Pauli, such hooks build that logical from half as many faults. The compiler therefore orders each
weight-4 face so that its last two sites lie across that logical (`hook_safe` in `expand_checks.ml`). It reads
the tiles and the directions from the code's declaration; a check of another shape keeps its declared order.
Under `layered-rounds` the two pairs of a face stay apart, and either may go first.

| Round (graph-like distance, Z / X memory) | Declared order | Hook-safe order |
|---|---|---|
| d = 5, sequential | 5 / 3 | 5 / 5 |
| d = 5, layered | 4 / 3 | 5 / 5 |
| d = 7, layered | 6 / 4 | 7 / 7 |
| d = 27, layered, GidneyEkera2021 machine | 26 / 14 | 27 / 27 |

The gates of one check commute, so the order changes no measured operator, and the compiler's checks C2 and L1
([list of checks](QEC_TO_SYS_PASSES.md)), which simulate every check's circuit, are the same. The constraint
can cost one more step per round, about 5% of the d = 27 round. The textbook round of four steps is shorter,
but it interleaves the gates of X and Z checks, which C2 and L1 refuse.

### Lattice surgery

Without an option the compiler measures a product of logicals through one check qubit that touches both
logical operators. One fault on that qubit can put a logical error on a block, so the circuit distance is 1. A
cat state (`cat-checks`) also spreads faults and does not reach the distance of the code. The option
`lattice-surgery` measures the product by a merge with new data qubits between the blocks.

| Product | Construction in [`seam_surgery.ml`](../../compiler/lib/qec_admission/seam_surgery.ml) |
|---|---|
| one or two blocks | a strip of `w` qubits along the logical, `w` the face width of the code |
| three or more blocks, or a family selected by a mask | a bus, a patch `w` rows deep along all blocks |
| a factor of the other letter (X beside Z) | that block is turned by H before the merge and back after the split |

Along each interface the block's boundary checks of the other letter are extended onto the new qubits, and new
checks of the product's letter fill the gaps. The new checks multiply to the product, so every merged round
measures it. The split reads the new qubits; the last merged round protects these outcomes, and their parity
along one line is a byproduct in the Pauli frame.

`Seam_surgery.certify` runs on every construction. It checks that all rows commute, that the product rows
multiply to the product, that the merged code measures nothing else on the data and keeps the other logicals,
and that each byproduct line commutes with every row. C2 checks the circuits of the merged round, L2 counts it
as a round of each block, and L3 follows its record bands. The `.qec` does not change.

The graph-like distance of the compiled merges is d in both bases at d = 3 and 5, measured with Stim: `Z·Z`
and `Z·X` with the strip; `Z·Z·Z`, `X·Z·Z` and a masked family of three members with the bus. For the
check-qubit construction it is 1.

Options that go with it:

| Option | Effect |
|---|---|
| `defer-frames` | a frame update waits for its decoder, and the next merge on its block would wait too. The update is held and folded into the outcome of a later lattice merge whose product it anticommutes with. A destructive readout with which it commutes ends it. Any other use of its blocks writes it first |
| `early-readouts` | under `late-items`, a measurement of a program or gadget keeps its early start, so that a strip or a readout does not wait. The check measurements of a round still move |
| `bounded-peaks` | keeps a known bound on live qubits when a family's bus has a symbolic size. Without it the merges of a large family run one after another |

A product keeps the check-qubit construction when it has a Y factor, when a factor is not logical 0 of its
block or is selected at run time (`mask=input`), when its blocks are of different codes, when the file
declares several code families, and, for a masked family, under explicit maintenance.

### Tests

`dune build @test/FOLDER/runtest-NAME` in `compiler/` runs one test.

| Test | Checks |
|---|---|
| `fault_locations` | the effect that `logical` predicts for a fault, against the simulated run with that fault |
| `sys_stim_noise` | the rate formulas against closed forms, and the acceptances and refusals of the profile reader |
| `sys_stim_memory` | a memory experiment: complete and constant detectors, the observable, tags, more idle noise at a slower cadence |
| `sys_stim_program` | the logical action of a product measurement, and the refusal of an observable that is random |
| `sys_stim_scale` | census, statistics, extrapolations, the bound by context, the distance search |
| `hook_order` | the last two gates of every face, for sequential and layered rounds |
| `logical_readout` | the readout of the whole block |
| `seam_surgery` | the strip and the bus: algebra at d = 3, 5, 7 and noiseless circuits |
| `lattice_merge` | compiled merges and a CNOT by merges, with and without `defer-frames` and `early-readouts` |

Stim is not a dependency of the tests. `LATTICE_STIM_OUT=DIR` (with `LATTICE_D=5` for the larger distance) and
`SEAM_STIM_OUT=DIR` write the circuits of the last two tests, from which the distances above were measured by
hand.

## 8. Limits

- **Leakage.** There is no leakage model. The profile reader refuses `leak`, `seep` and `leakage`.
- **Bursts.** `program: burst RATE per DURATION` is parsed, but no command charges it. A burst that hits a
  whole chip is not an independent error of a gadget and needs its own term in the bound.
- **Coherent errors.** The model assumes Pauli noise. Without twirling, coherent errors at small distance can
  be worse than their twirled form
  ([reasons](SCHEDULE_NOISE_JUSTIFICATION.md#1-from-hardware-parameters-to-pauli-rates)).
- **Crosstalk.** Spectator noise acts on one qubit at a time. There are no two-qubit spectator terms.
- **Magic states.** `request_magic` is refused, so the gadgets that consume magic states are not simulated.
- **Y products.** A product with a Y factor keeps the check-qubit construction and its circuit distance of 1.
- **Extrapolation.** Rates at large distances are estimates or rest on the condition of the pinned bound.
  Nothing here proves them.
