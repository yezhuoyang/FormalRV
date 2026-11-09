# Simulated logical error rates from `.sysprog` schedules

[Design index](../README.md) · [Logical noise by location](LOGICAL_NOISE_LOCATIONS.md) ·
[`.qec` → `.sysprog`](QEC_TO_SYS_PASSES.md) · [Conventions](../reference/CONVENTIONS.md)

## 1. Purpose

The location bound of [LOGICAL_NOISE_LOCATIONS.md](LOGICAL_NOISE_LOCATIONS.md) proves

`Pr_noisy[success] ≥ Pr_ideal[success] − L`, with `L = Σ_k V_k·ε_k + Σ_r M_r·q_r + Σ_s Q_s·μ_s`.

The VM counts `V`, `M` and `Q` on the compiled schedule. The rates `ε` (per block-round) and `q` (per
logical measurement) have so far been the papers' asserted figures. This design replaces them with rates
simulated on the physical circuit the `.sysprog` actually prints, under a noise model whose parameters are
computed from that schedule's durations, idle gaps, routes and concurrency.

The schedule matters. The GE2021 distance-27 round component
(`FormalRV/Examples/GE2021Round/round.sysprog`, on its component machine) measures its checks six
ancillas at a time, each with a 1,500 ns route and its whole CNOT ladder, so one round spans 353.8 µs and
every data qubit is idle for almost all of it; the location bound's first GE2021 figures used that
listing. A rate fitted to a 1 µs cycle does not describe such a round.

## 2. Pipeline

```
.sysprog (printed artifact) ─┐
.qec codes: (logical rows)  ─┼─► Sys_text_input ─► expand one gadget at a point ─► activity timeline
machine latencies           ─┤                                                     │
.noise profile              ─┘   harness (preparation, cadence, readout) ─────────┤
                                 detectors and observables (Sysc_stab) ───────────┤ deterministic without noise
                                                                                   ▼
                                 .stim + provenance ─► Stim error model ─► circuit distance and witness (OCaml)
                                                    └► sinter (Stim + PyMatching, BP-OSD for LP codes) ─► counts
                                 OCaml: rates with confidence bounds, Λ fit ─► the location bound L
```

- The reader works on the printed text, like the VM, so a result describes the artifact of record and
  covers listings from both `.qec` → `.sysprog` compilers.
- Stim, sinter, PyMatching and a BP-OSD decoder are external tools run as command-line programs at pinned
  versions; no Python file is added to the repository. Everything that decides correctness is OCaml with
  dune tests: detector and observable determinism, distance witnesses, statistics and composition.
- `resource_vm.ml` is not touched. Rates are per block-round, matched to the unit `V` counts. Until the VM
  counts rounds per block kind, `L` uses `V_total · max_k ε_k`.

## 3. Noise formalism

No single published noise model covers every platform, but every platform model has the same shape: a
Pauli channel at each location, plus erasure or leakage where the hardware has them, whose rate depends
on the operation kind, its duration, accumulated hardware state and what runs at the same time. The
formalism is a time-dependent sparse Pauli–Lindblad model (van den Berg et al., Nature Physics 19, 1116,
2023) driven by the schedule.

Every probability is computed from a few measurable parameters (coherence times under the decoupling the
hardware runs, benchmarked gate errors, readout and reset errors, heating and loss rates) and the compiled
schedule's real durations, never from a per-layer constant: a paper's per-layer idle probability is
converted to a rate over its own layer's duration, and the compiled schedule then sets how long each qubit
waits. [SCHEDULE_NOISE_JUSTIFICATION.md](SCHEDULE_NOISE_JUSTIFICATION.md) gives the literature behind
each step (Lindblad dynamics, the Pauli twirling approximation and when it is pessimistic, the failure of
linear accumulation under 1/f noise, coherent errors), the parameters each platform needs, and the
standard models (SD6, SI1000, Google's error budgets, trapped-ion and neutral-atom models) as special
cases. Two of its conversions apply to every profile built from hardware figures: a randomized-benchmarking
infidelity `r` is a depolarizing parameter of `1.5 r` for one-qubit and `1.25 r` for two-qubit gates, and
`T2` is the coherence time under the decoupling actually compiled.

### 3.1 Activities

Every interval in which a qubit is live is covered by exactly one activity: busy with an operation of a
given kind (`gate1q`, `gate2q`, `measure`, `reset`, `route`), or idle. Durations come from the operations'
start times and the machine latencies (`gate1q_ns`, `gate2q_ns`, `measure_ns`, `reset_ns`,
`route_latency_ns`). A qubit is live from its `request_ancilla` (or, for data, from the harness's
preparation) to its measurement or release. The exporter checks that the activities of each qubit cover
its lifetime exactly once.

### 3.2 Continuous noise

An activity carries Pauli–Lindblad rates `r_X, r_Y, r_Z` (per ns) on each qubit it covers. Over a window
the integrated weights `w_P = ∫ r_P dt` give the Pauli fidelities

`f_X = exp(−2(w_Y + w_Z))`, `f_Y = exp(−2(w_X + w_Z))`, `f_Z = exp(−2(w_X + w_Y))`,

and the channel `p_X = (1 + f_X − f_Y − f_Z)/4` (and cyclically), emitted as one `PAULI_CHANNEL_1`.
Windows compose by adding weights, which is exact, so a longer idle gap is exactly a larger channel.
The exporter integrates each qubit's idle noise over the gap since its last activity and emits it just
before the qubit's next operation; a qubit that was measured and is next reset or released carries none
in between.

Primitives, each with its derivation:

| Primitive | Rates | Source |
|---|---|---|
| `relax t1=T1 t2=T2` | `r_X = r_Y = 1/(4T1)`, `r_Z = 1/(2T2) − 1/(4T1)`; requires `T2 ≤ 2T1` | Pauli-twirled amplitude and phase damping (Ghosh, Fowler, Geller, PRA 86, 062318, 2012) |
| `dephase t2=T2` | `r_Z = 1/(2T2)` | Jones and Murali, arXiv:2510.23519, channel e1 |
| `depolarize1 p per D` | `r = −ln(1 − 4p/3)/(4D)` on each Pauli | equal-rate case |
| `pauli1 px py pz per D` | solved from the fidelities; refused when a rate would be negative | general Markovian Pauli process |
| `erase p per D heralded` | a loss rate `r_E = −ln(1 − p)/D` of its own: over a window the qubit is erased with probability `1 − exp(−∫r_E)`, emitted as `HERALDED_ERASE` with the window's Pauli channel | trap lifetime of an atom, loss in a delay line; windows compose by adding `∫r_E` |
| `erase p per D unheralded` | the fully mixing process, `r_X = r_Y = r_Z = r_E/4` | a loss nobody sees until the qubit is read |

### 3.3 Discrete noise

At an operation's start or end: `depolarize1 p`, `depolarize2 p`, `pauli1 px py pz`, `pauli2` (15
probabilities, Stim's order), `flip p` (an outcome or preparation flip), `erase p heralded` (Stim
`HERALDED_ERASE`; the error model then needs `--approximate_disjoint_errors`) and `erase p unheralded`
(a fully mixing error with probability `p`).

### 3.4 Hardware state

Per-qubit counters declared by the profile, for example motional quanta `n`. Operations update them
(`n += 2` on a route, `n = 0` on a reset), and later rates read them: a trapped-ion two-qubit gate error
`p0 + Γτ + A(2n + 1)` (Murali et al., arXiv:2004.04706; Jones and Murali). A rate on an operation reads
the largest value over its operands.

### 3.5 Context

The IR has no geometry, so the only neighbourhoods are those the listing shows:

- `all_live`: every live qubit that is not an operand;
- `routed_with`: the other qubits named by the same `route`;
- `parallel_ops`: operands of other operations overlapping in time.

A spectator rule adds continuous rates to the qubits in one of these relations for the duration of an
operation: measurement-induced dephasing, or idling during a long readout (SI1000's `2p` during
measurement and reset, Gidney, Newman and McEwen, Quantum 6, 813, 2022). A rate applies over the union of
the windows of the operations that expose a qubit, not their sum: 728 simultaneous readouts are one
readout window for an idle data qubit, and a qubit busy in the same time slot is not a spectator. A rule
marked `replaces idle` suspends the qubit's idle rate for the window, as SI1000's resonator idle replaces
its idle noise.

### 3.6 Program-level terms

Rare correlated events are not simulated in a gadget circuit. A burst rate `λ` (per unit time) whose
bursts each cause a logical failure with probability `q` contributes `1 − exp(−λ·q·T_run)` to `L`, with
`T_run` the VM's runtime of the whole program, in its own column. For superconducting papers this is the
cosmic-ray term (McEwen et al., Nature Physics 18, 107, 2022), so a slower schedule pays for it as well.
With `q = 1` the term is the probability of any burst at all; Google measures about one correlated burst
per hour (Acharya et al., arXiv:2408.13687), so over a run of days the term approaches 1 unless `q` comes
from a time-local simulation of a burst.

### 3.7 Origin tags

Every noise instruction carries its origin as a Stim tag: `[idle]`, `[busy]`, `[gate]`, `[measure]`,
`[reset]`, `[route]`, `[spectator]`, `[erase]`. Sampling again with one class removed gives that class's
share of the logical error rate; the route share is reported for every result.

## 4. Routing noise

A `route` names a set of qubits the scheduler makes mutually interactable, and the VM charges its routing
bandwidth per named qubit. There is one route rule, and every route carries noise:

1. **Transit.** Each named qubit is busy with `route` for `route_latency_ns`, under the profile's route
   rates. Other live qubits keep accruing their own idle noise meanwhile.
2. **Per-route channel.** A discrete channel on each named qubit. A platform whose routes are SWAP chains
   writes it as an expression in the declared latency, for example
   `1 − (1 − p2)^(route_latency_ns / gate2q_ns)`.
3. **Heating.** State increments that raise later gate error until a declared cooling resets them.
4. **Loss.** Heralded or unheralded erasure per route, and a loss rate over its transit.
5. **Contention.** Bandwidth delays are longer idle windows; the schedule already contains them.

No route parameter is a distance, speed or acceleration: route noise is a function of the declared route
latency, per-route constants and hardware state, as the machine model requires. The profile reader refuses
a profile whose route rule is absent or has no effect.

## 5. The `.noise` profile

A profile is the hardware assumption. A paper's stated noise model is that paper's premise and lives in
`Audit/<paper>/Resource/Inputs/`; platform presets live with the exporter's tests. Like the program stages,
a profile carries no `#` comments; its provenance is an adjacent Markdown or JSON file.

```
noise si1000:
  const p = 0.001
  idle: depolarize1 p/10 per 25 ns
  after gate1q: depolarize1 p/10
  after gate2q: depolarize2 p
  before measure: flip 5*p
  after measure: depolarize1 p
  after reset: flip 2*p
  spectator measure all_live: depolarize1 2*p per measure_ns; replaces idle
  spectator reset all_live: depolarize1 2*p per reset_ns; replaces idle
  busy route: depolarize1 p/10 per 25 ns
  after route: depolarize1 0.75*(1 - (1 - 4*p/3)^(route_latency_ns / gate2q_ns))
```

```
noise trapped_ion_qccd:
  const A = 0.0001
  state n = 0
  idle: dephase t2=2.2 s
  busy route: dephase t2=2.2 s
  after route: n += 6
  after gate2q: depolarize2 0.001 + A*(2*n + 1)
  after gate1q: depolarize1 0.0001 + A*(2*n + 1)/10
  before measure: flip 0.001
  after reset: flip 0.005; n = 0
```

Grammar, one rule per line under `noise NAME:`:

- `const NAME = EXPR` and `state NAME = EXPR` (a per-qubit counter);
- `TRIGGER: CHANNEL; CHANNEL; …` with `TRIGGER` one of `idle`, `busy KIND`, `before KIND`, `after KIND`,
  `spectator KIND RELATION`, `program`; `KIND` one of `gate1q`, `gate2q`, `measure`, `reset`, `route` or a
  gate name (`CZ`, `H`, …), a gate name taking precedence over its kind;
- channels as in 3.2 and 3.3, state updates `NAME += EXPR` and `NAME = EXPR`, `replaces idle` (spectator
  rules only) and `burst EXPR per DURATION` (program trigger only);
- `EXPR`: numbers, constants, state counters, the machine latencies in ns (`gate2q_ns`, …), `tau` (the
  operation's duration in ns), `+ − * / ^`, `exp`, `ln`, `sqrt`, `min`, `max`;
- durations with units `ns`, `us`, `ms`, `s`, `min`, or a latency name.

## 6. Detectors and observables

The harness names the gadget, the code, the preparation basis, the number of repetitions and the cadence
of the program (the period of the loop that calls the gadget). Data qubit `i` of the block is `data[i]`.

- **Detectors are declared from the checks' roles and checked.** A check's role is its ancilla's offset
  in the gadget call. A measurement is compared with the previous measurement of the same role; after the
  final readout each role's last measurement is compared with the final records of the data its ladder
  touched (read from the gadget's two-qubit gates). The stabilizer simulator `Sysc_stab`, with signs
  affine in the outcomes, gives every record an expression in the free random variables; a declared
  parity is a detector only when its expression is constant.
- **Completeness is checked.** A record whose expression lies in the span of the earlier records'
  expressions closes one more independent detector; the number of such records is the dimension of the
  detector space. An export whose declared detectors do not reach it is refused, since a decoder given
  fewer detectors overstates the logical error rate. Detectors found directly from the tableau's forms are
  valid but mix many records, which makes the error model non-graph-like; the roles give the local basis.
- **Detectors are local across merges.** A program runs a block's checks under several roles: its own
  round gadget, then one merge's round unit, then another's. A detector must still compare each outcome
  with the most recent outcomes it rests on, or one fault lights three detectors and the matching decoder
  sees a hyperedge (Stim refuses to decompose it, or decomposes it with a bare observable component). The
  rules, all in `Noisy_circuit`:
  - A role's outcome is compared with its own previous outcome. Failing that, three options are
    considered and the one that reaches back least far wins (`Record_tracker.reach`: its earliest record,
    or the earliest preparation it rests on): the outcome alone (against its preparations), another
    role's last outcome of the same value, and a combination from the neighbourhood. The neighbourhood
    is each role whose ladder shares a qubit with this one, through its last outcome and the records of its
    qubits since (a split's strip readout). The combination is found by elimination over GF(2), with
    starts tried latest first (only pool records from the start on).
  - Values alone cannot tell two combinations apart when a record in them is constant only because its
    preparation is known: the last merged round's seam check is constant in the X experiment, so a
    combination of the next round's boundary check with the strip readout alone is valid, and it skips the
    merged rounds. Each preparation therefore carries a variable of its own in the tracker (X to its power
    on the fresh |0>, 0 in the circuit). The values set it to 0; the elimination keeps it when two of the
    records rest on it and it is older than the start, which forces the seam check into the combination. A
    preparation newer than the start, or only one record's (a check qubit's), is the detector's own
    reference: a merge's fresh strip for its first round.
  - At the final readout each role closes on the final records of its qubits, the role with the latest last
    outcome first: when one stabilizer was measured under two roles, the later one closes and the earlier
    one's parity, which would span the later rounds, is dependent. Then each outcome that reads hidden
    logicals (a product's) is compared with observables of the same logicals, with every check in it that
    closed on its own data replaced by that data.
  - A check's qubits are the names its ladder's partners had at the time of the gate. The first version
    read the last name a Stim qubit held, which is wrong once a released strip qubit is reused.

  Effect at d = 3 and 5 on GE2021's machine (SI1000): the merge CNOT through a port block (Z̄_c Z̄_p, then
  X̄_p X̄_t) had 181 (Z) and 203 (X) of about 4,100 fault mechanisms that Stim could decompose only with a
  bare observable; now none, in the lattice ZZ and CNOT at both distances, and the d = 5 lattice ZZ in the
  Z experiment, which Stim refused, decomposes. Memory experiments keep the same detectors. The canonical
  cat-state ZZ product at d = 5 still has one fault Stim cannot decompose (the cat readout in three
  detectors); it is the construction that lattice surgery replaces.
- **Background maintenance is simulated, not left out.** Every paper listing declares `maintenance
  background`: the VM keeps each live block alive by a reservation whose round body the listing need not
  print. The program harness therefore runs it (`Program_harness`, `maintain`; `sys_stim program` follows
  the listing's declaration, `--maintain` and `--no-maintenance` override it). A block is each listed
  block and each port a round helper was called on; its idle time is its life (a listed block up to the
  final readout, a port up to its readout's first measurement) less every operation on its qubits and
  less each merge it is in (from the first to the last round-unit call on it with one strip: between a
  merge's units the block belongs to the merged patch). Every idle interval of a round or more runs the
  block's round helper back to back on fresh check qubits; the calls are expanded after the program, so
  the block's names are bound to its own qubits during each. A listing that prints no round helper of the
  data register (lattice-surgery listings touch data blocks only through merge units) borrows one compiled
  for the same code and machine (`--maintain-with LISTING`); the summary records the rounds run per block.
  Before this, a block waiting for a decoder idled bare: a merge's per-round logical error rate was 10 to
  20 times higher with idle noise than without (d = 5, 7; memory changed by 1.1 times).
  The final readout follows the last operation on the listed blocks' data (not a decode, a record parity,
  a release or an operation on other qubits), and a frame update placed after it (it waits for its
  decode) takes effect at the readout: the readout stands for the end of the program.
- **A stale role is not compared with itself.** A role's own previous outcome is taken at once unless
  another gadget's checks measured its qubits since (a block's maintenance rounds around a merge's units);
  then it is one option among those above, and the most recent wins. A role's neighbourhood includes the
  qubit it measures (a strip readout meets the checks that touched the strip), and the pool includes the
  roles that share a neighbour's qubits and were measured after it (the other block's boundary check,
  measured again after the split before the strip was read). A record's own preparation (the latest
  reset of the qubit it measures) is excused in the solve only for a check qubit (a qubit in no ladder);
  a strip or data qubit's preparation is a reference that must cancel. A check's pool holds only checks
  prepared before it: two new checks of one round share their references (the fresh strip) and their
  parity sees no fault on them. With the pair units, the merge CNOT and the ZZ merge decompose without a
  bare observable at d = 3 and 5, with and without maintenance, at circuit distance d.
- **The observable reads the logical, exactly.** After preparation the harness flips the logical operator
  conjugate to the observable by a hidden random bit in the noiseless simulation. No detector can then
  depend on the logical, and the observable's expression must be exactly that bit. Observables come from
  the code's logical rows, and for a merge from the listing's own `parity` record.
- **A frame update is read as a frame tracker reads it.** `pauli_frame_update` changes no state; it says
  how later outcomes are read. Its Pauli is carried forward through the gates (conjugated by each one,
  dropped from a qubit at its reset or release) and flips every later measurement it anticommutes with,
  an ancilla's included once a ladder carried it there. An observable takes a frame's records when the
  frame flips an odd number of the observable's records; the frames are applied newest first, since a
  frame's records were written before it and only older frames flip them. The first version flipped only
  the readouts of the framed qubits themselves. That is enough for corrections at the end of a program
  and not for a byproduct in the middle: the lattice ZZ split leaves Z̄ on its second block, and when an
  XX merge follows on that block, its product (the seam checks' parity) is flipped. Test: the `cnot` case
  of `compiler/test/lattice_merge.ml` (Z̄_c Z̄_p, then X̄_p X̄_t, port first), which the first version
  refused as nondeterministic.
- Resets are a Z measurement whose outcome is internal, followed by X conditioned on it
  (`Sysc_stab.apply_pauli_if`); a guarded Pauli on one record band is the same rule, and Stim's
  `CX rec[-k] q`.

## 7. Rates and composition

- Circuit distance: the shortest graph-like logical error of Stim's error model
  (`stim analyze_errors --decompose_errors`), found in OCaml by a breadth-first search over
  (detector, observable parity) (`sys_stim distance`). It counts decomposed components, as Stim's
  `shortest_graphlike_error` does, so it bounds the circuit distance from above. As Stim does, it leaves
  out a component of no detector inside a decomposed error (the first version counted one as a distance-1
  error and reported 1 for the lattice CNOT, whose distance is 3). An independent OCaml
  error model, to re-check the witness by fault injection, is open.
- At a target distance and a realistic rate, logical errors are too rare to sample. Two fits check each
  other: distances 3 to 13 with the target distance's idle profile, and a scan in the physical rate at the
  target distance. Results are estimates with stated confidence, not certificates.
- Reports give three columns: the paper's asserted rates; rates simulated on the same gadget compiled for
  the paper's cycle; rates simulated on the compiled schedule. The difference between the last two is the
  cost of the schedule.

## 8. What to simulate

A paper-scale program runs about 10^12 block-rounds and thousands of product measurements, and in
principle each sees its own schedule. Simulating them all is out of reach; what is simulated is chosen
from the listing.

- **Units.** A listing is built from few gadgets: per code its round helpers, per merge its
  product-measurement code, per magic-state consumption its gadget. A unit's circuit is fixed; what
  differs between its calls is the context, above all how long its block idles before the next call.
- **The census.** `sys_stim census` reads the listing without unrolling and lists, per round gadget, the
  intervals (start to start) at which a call is repeated on one block: the period of the innermost loop
  with more than one trip whose variable the call's block argument does not mention, the longest gap when
  that loop's body calls it more than once, and the maintenance round for background maintenance
  (`Context_census`). Only direct calls are seen, so a loop body that also runs another gadget on the
  block makes the census overstate the idle time, which errs on the safe side.
- **The worst context first.** Idle noise composes: a longer interval is the shorter one followed by more
  idle noise. Per gadget the longest interval is the worst context, and `memory --period` simulates it.
  That it bounds the other contexts rests on the premise that the logical error rate does not fall when
  noise is added; the sampled points check it, nothing proves it.
- **Scaling to the target.** At the target distance and noise the rate is too small to sample (`Ler_fit`,
  `sys_stim fit`): a fit across distances at one noise strength, `ε(d) = A / Λ^((d+1)/2)`, the papers'
  method and an estimate; and a bound at the target distance from rates sampled with every rate of the
  profile scaled by `λ > 1`, with the exponent pinned to the measured circuit distance `d_c`:
  `ε(1) ≤ ε(λ)·λ^(−⌈d_c/2⌉)` whenever `ε(λ)/λ^⌈d_c/2⌉` does not decrease on `[1, λ]`. Leading-order
  fault counting gives that shape; the sampled points check it. Each point carries a one-sided
  Clopper–Pearson upper bound (default confidence 0.999).
- **Composition.** The location bound charges every block-round the worst rate, `L_QEC = V_total · ε`
  (owner decision: the safe bound until the VM counts rounds per context class).
- **Merges are units too.** `sys_stim program` runs a program body, or one call of a gadget, between the
  preparation and the readout of the listed blocks: each block's logical and each named product
  outcome is an observable, constant up to the blocks' hidden bits; detectors pair the same instruction
  on the same block (its site), repeated measurements of one operator from unrolled instructions, record
  parities, and a product's last outcome with the observables that read the same bits.

Census of the listings of record (round gadget, its span, the longest interval at which it is repeated on
one block):

| Listing | Round span | Longest interval | Where |
|---|---|---|---|
| GE2021, GE2021Fixed, Textbook | 1,075 ns | 2,250 ns | magic-state items (`synthItemZZ*`) |
| Beverland2022 | 600 ns | 1,800 ns | |
| Jacinto2026 | 1,000 ns | 2,000 ns | |
| Gidney2025 | 1,075 ns | 21,325 ns | a hot patch held through the yoked block's 44 inner rounds |
| Zhou2025 | 1.003 ms | 54.2 ms, and symbolic intervals growing as `2^k` | |

The worst context of GE2021's listing of record (md5 `a91094b0…`, compiled before the hook-safe order:
circuit distance 26 against X̄, 14 against Z̄), its `surfaceRound` under the SI1000 preset scaled to
`p = λ·10⁻³`, 27 rounds, PyMatching, per-round rates (2026-11-04):

| `λ` | Z memory, back to back (1,075 ns) | Z memory, worst (2,250 ns) | X memory, back to back | X memory, worst |
|---|---|---|---|---|
| 2 | 0 in 30,000 shots | 1.2·10⁻⁵ | 1.2·10⁻⁶ | 2.2·10⁻⁵ |
| 3 | 6.1·10⁻⁵ | 3.1·10⁻³ | 1.6·10⁻⁴ | 4.1·10⁻³ |

Near threshold the worst context costs 18 to 50 times the back-to-back rate. At `λ = 1` the pinned bounds
are, per round, 4.8·10⁻¹¹ (Z, back to back) and 2.3·10⁻⁹ (Z, worst) with `t = 13`, and 8.9·10⁻⁸ and
3.4·10⁻⁷ for X with the hook-limited `t = 7`. Charged to 10¹² block-rounds, none of them certifies the
run: the conservative bound needs the hook-safe rounds and the distance fit. SI1000 is a platform preset,
not the paper's premise.

Product measurements as compiled. The compiler measures a product of logicals through one check qubit
laddering CZ onto both logical rows (and, with `cat-checks`, through a cat state for more than eight
sites). The ladder is not fault-tolerant: an X fault on the check qubit between the two blocks puts Z̄ on
the second block. Stim's shortest graph-like error of the `ZZmerge` example (the program harness, X basis,
the joint logical X̄aX̄b) is one fault at d = 3 and at d = 5; in the Z basis it is d.

GE2021's own merge-based CNOT, `cPrepMasked` of the listing of record (`--call
'cPrepMasked(0,1,1,1,0,0,0,0,0,0,2000000,1000000)'`, control and target blocks at d = 27, 735,000
operations on 3,698 qubits): the detectors are complete (98,022 of 98,022) and, without noise, the
observables read exactly a CNOT (Z̄c → u_c, Z̄t → u_c + u_t; X̄c → v_c + v_t, X̄t → v_t). Its
shortest graph-like logical error (Stim, and the OCaml search):

- Z basis, one fault: a readout error on one qubit of the logical ancilla's Z̄. The listing reads that
  logical by measuring only the 27 qubits of its row (`measure basis=Z ancilla[rv_anc + k] ->
  c[rv_qrec + 108 + k]`) and applies X̄ to the target on their parity; the patch's other 702 qubits are
  not measured, so no check sees the error.
- X basis, two faults: two-qubit gate faults on one qubit 1,755 ticks apart, each tripping the same
  two detectors, together flipping X̄cX̄t: the cat-state product measurement lets an error stand on a
  block through the measurement undetected. In `cPrepMasked` the 27 product measurements run first and
  the 27 rounds of the merged code's base checks only after them.

The readout is fixed: a destructive logical readout now measures every qubit of the block
(`Sysc_expand.expand_measure`, `rest_of_block`; test `compiler/test/logical_readout.ml`). On a d = 3
merge-and-readout program the readout error that was Stim's shortest X-basis logical error is gone;
the one that remains is a gate fault in the ladder of the merge.

The rest of the block is read as one loop per run of consecutive qubits (33231d593): written out flat,
a block's readout had passed the pipeliner's 1,024-item cap in Gidney2025's loop bodies (its closure
rows +19 to 46%). The loop is not timing-neutral. The pipeliner's least period is 1 ns (`floor_p` in
`Sysc_schedule.pipeline`), so read `i` of the rest lands at `t + i`, and the block's release moves up to
`n − d − 1` ns later (599 ns for Gidney2025's d = 25). Runtimes move by at most 0.01%. In Gidney2025's
`bridged_measure` rows (Abr2, Ar2) the VM-measured decoders rise by 5/4: the patch's maintenance decoder
now overlaps the readout's decode, times the 22 trips the VM charges together (`cxCascade` 88 → 110,
`--root "cxCascade(22, 3, 1488, 3, 1557, 0, 0, 0, 0, 0, 0, 0, 100000)"`; lane mac's diagnosis on #27).
A loop `every 0 ns` of the independent reads, with the release flat, restores the earlier timing
exactly (the VM accepts period 0); it is proposed for the next compiler change, since it reruns every row.

No product measurement the compiler has is fault-tolerant at full distance:

- the ladder (one check qubit) and the cat with four sites per cat qubit spread one fault along the
  logical;
- a cat with one site per cat qubit still spreads a preparation fault: after layer `l` of the doubling
  tree it reaches the cat qubits `i + t·2^(l+1)`, Z on every other site of a row at `l = 0`, which about
  `d/2` more faults complete to a logical; an unverified cat cannot measure a weight-`2d` product at
  full distance, and verifying it needs postselection, which a fixed schedule does not express;
- the surgery windows (`merge-windows`, a gauging measurement with new low-weight checks, certified for
  the ideal circuit only) cover 32 of GE2021's 229 product sites at d = 5. On a ZZ window
  (d = 3, 5, 7) the observables are not deterministic: the window's correction `by X[0.0]X[1.0]
  bridge[0]` has the wrong Pauli type (Z̄x commutes with every measured operator, and the conserved
  joint logical is X̄xX̄y with Z on the bridge). With a Z̄ correction on the bridge's bit both bases are
  deterministic, and the X-basis distance is 1: the correction rests on one bridge readout.

A fault-tolerant product needs lattice surgery: a seam of new data qubits between the patches, the
merged patch's stabilizers measured for d rounds together with the patches' own, and a seam readout
whose outcomes the last round's checks protect.

### Lattice surgery

`Seam_surgery` builds the fault-tolerant product of two same-letter logicals of one planar code, read
from the declaration (face width, the direction of the product letter's logical). A strip of w new
qubits lies between the blocks along that logical. Along each interface the faces alternate: a block's
weight-2 boundary check of the other letter is deformed by the other letter on the two strip qubits
beside it, and between them a new check of the product's letter covers two boundary qubits and two
strip qubits (the end faces are kept when the alternation makes them that letter). The strip starts in
the other letter's basis, so the deformed checks keep their values; the new checks are random, and with
the blocks' checks of that letter they multiply to the product, so every merged round measures it. The
split reads the strip in the other basis: the last round's deformed checks check those outcomes, and
their parity on one strip qubit is the byproduct, the product letter's logical of A in the frame.
`certify` checks the rows commute, the product rows multiply to the product, nothing else is measured
(the strip-free part of the merged group lies in the blocks' checks and the product and contains the
product), and the joint logical of the other letter with the byproduct line commutes with every row.

As a circuit (`compiler/test/seam_surgery.ml`: d merged rounds, hook-safe ladders in merged coordinates,
the strip read, the byproduct in the frame), Stim's shortest graph-like logical error of a ZZ product is
3 and 5 in the X basis and 5 and 9 in the Z basis at d = 3 and 5: the full distance, where the ladder
had 1.

The compiler lowers a canonical merge of two same-letter logicals (logical 0) of two distinct blocks of
one planar code to the strip under `lattice-surgery` (`Sysc_expand.expand_lattice_merge`; the `.qec`
is unchanged). The strip is the window bridges of four round units: each block's own checks (deformed
where they meet the strip) and each side's strip faces, Hadamard-rotated into the windows' convention for
a Z product, laddered hook-safe in the merged patch's coordinates; C2 checks their rows as window rows.
The blocks' rows go to the declared syndrome band, laid out slot-major as the canonical extraction lays
it, block B under its presence; the strip faces to an invented band; each round writes the product's
parity and the helper's X (0) to the outcome band's two bits; L2 counts a block-checks unit's call as a
round of that block. The split reads the strip, decodes it and applies the byproduct. Compiled and run
through the program harness, the ZZ and XX merges at d = 3 and 5 have complete detectors and Stim's
shortest graph-like logical error 3 and 5 in both bases (test: `compiler/test/lattice_merge.ml`).

A product of two letters turns B by H on every qubit before the merge and back after the split: its code
is then the Hadamard view of A's (`Seam_surgery.hadamard`), its logical of the other letter one of the
product's letter along its columns, and B is attached mirrored along the strip when its boundary checks
sit at A's positions (the two interfaces of one merged patch alternate oppositely). One logical alone
has a strip of its own, whose far side is the product's letter on the strip's pairs and single qubits.
Compiled and measured the same way, at d = 3 and 5: a Z̄·X̄ product has distance 3 and 5 in both basis
pairs, and a single Z̄ measurement 3 and 5.

A product of three or more blocks, or of a family (a fan: the fixed factors and every member whose mask
bit is 1), is measured through a bus (`Seam_surgery.bus`, owner decision 2026-11-04): a patch of new
qubits w rows deep along every block, one segment a block (a gap column, then the block's w columns; a
gap column after the last), its outer edges of the product's letter. A strip along several blocks would
measure the products of neighbouring blocks too (an L string from its far edge to the corner between two
blocks is one qubit long); w rows put the far edge d away from every gap. Each block faces the bus with
the line of its declared logical, so the product is all the bus's faces of the product's letter and reads
no block's own checks; a factor of the other letter is turned by H as on the strip. A member whose mask
bit is 0 is left alone and the bus keeps its own near edge along it. The byproduct of block b is the
parity of a riser in the first block's segment, the row-1 run of the segments between and a riser in
b's segment (one shape a block), and L̄_b goes in the frame on it; for a family the run is a prefix of
segment parities, one loop. `certify` holds for every bus, and for a family for every pattern of three
representative members read or not; it also checks that no logical lives on the ancilla (the merged
code keeps exactly the read blocks' logicals but one).

Hooks on the bus: strings of the product's letter run along the bus (a block's logical moved onto it)
and across it (from the far edge to a gap), so an axis-aligned hook halves one of them. The bus's rows
are laddered with their last two sites diagonal, which advances a string along neither axis: the
three-block bus at d = 3 measured 2 with the blocks' axis rule and 3 with the diagonal one.

The lowering (`Sysc_expand.expand_lattice_merge`) gives each block its own checks and its faces with the
ancilla (on a bus with its segment's faces, and for the last block the faces past the last segment) as
round units. A block whose slot is surely present has both in one unit, which writes its own checks to
the declared band (`cbase`) and its faces to an invented band (`cbase2`); a block under a symbolic
distinct-block presence keeps them apart, its own checks under the presence. A family's member has a unit
of its own checks (one loop over the members, as the declared band lays their slots out), one of its faces
and segment when read and one of its near edge and segment when not, the faces in loops of even and of odd
members (two neighbours share a bus column, two members two apart nothing) whose trips are independent.
The strip, or the unit's bus segment, is its part ancilla (`pbase`); the bus qubits it reaches outside it
are bridge sites, with the facts that place them (below the part ancilla, above it, in increasing order:
without them P6 could not tell two bridges, or a bridge and a part-ancilla qubit, apart and ran their gates
one at a time); units of one shape are one unit, named by a digest of their rows. Each unit is one layered
round, as the round helper's and `layered-windows`' (each row keeps its last pair, the hook it was ordered
for; the distances above were measured on these listings), routed as one under `route-rounds`. Each loop's
slots are a region of the invented band, round by round. As in the canonical extraction, a member's slots
are decoded whether it is read or not (L3 reports them as masked slots); the product reads only what was
written. A member's presence is written `1 - (1 - mask)` so that P5 reserves its frame at the bound.

Compiling the papers with `lattice-surgery` is a test of the compiler, and it found these (2026-11-04):
- a window round unit ran its rows in program order, one row's ladder after another (a Zhou2025 strip unit
  37 ms against a 1.1 ms round): now layered, about 1.7 ms;
- P6 packs a call with private ancillas only within a known live budget, and a request of symbolic size
  (a family's bus) leaves the count unknown, so every later call ran alone and Zhou2025's QROM fan of
  2,048 members overflowed the 63-bit span `derive-contracts` bounds. Compiled with `bounded-peaks` (the
  literal count kept, the symbolic sizes summed as a bound; the VM judges the qubits) the member trips
  overlap. A listing with a family compiled with `lattice-surgery` is compiled with `bounded-peaks` too;
- P5's facts check stated a loop range as `v <= hi - 1` with a truncated subtraction, which loses the
  bound where `hi` may be 0: now `v + 1 <= hi`;
- `Sysc_prove.geq` normalized `a mod g` as `a - g (a / g)`, so a remainder times another atom lost its
  nonnegativity (`554 + 90 (1 - m%2) r + 170 (m%2) r >= 388` was not proved); its second attempt now keeps
  remainders as atoms, reads the goal with a fresh memo (a caller's tier with `use_monus_facts` off met
  the polynomials its first tier memoized), and a caller may ask for it under a context (`~retry`, the P5
  facts check). The canonical Zhou2025 listing compiles byte for byte the same.
- L2b could not prove an encoded block held across a merge whose times carry the pipelined member loops'
  indicators, and routed that block's round helper (500 us more a round on Zhou2025's machine); the prover
  fix is meant to close it (to be confirmed on the paper compile).
- A merged round unit writes its own rows to the declared band (`cbase`, the `.qec` frame) and its faces
  to an invented band (`cbase2`). P6 cannot tell a write of one from one of the other unless a fact says
  the bands are apart, and ran the unit's measurements one at a time (Zhou2025's d = 27 unit 14.9 ms,
  1.6 ms with the fact). The fact `cbase2 >= cbase + k` is true everywhere (`Sysc_alloc` puts every
  invented record above the program's `.qec` records), but inside a gadget the two bases are unrelated
  formals (`rv_is`, `rv_qsyn`) and P5 cannot prove it: the first version refused Zhou2025. The fact is now
  optional (kept where every call establishes it, by the prover or by the `frame-order` rule,
  `Sysc_lin.frame_above`), and the unit measures its own rows first and its faces after, so without the
  fact P6 still runs each band's measurements together (one measurement more a round, not one per row).
  `frame-order` does not yet compile Zhou2025 (C4c refuses 157 `.qec` frames of its QROM gadget).
- The split waited for the merge's decodes: a loop of decodes is a barrier of P6, so the strip was read a
  decoder latency (or two) after the last merged round and sat bare meanwhile (the d = 5 ZZ test: strip
  readout at 38.8 us after rounds ending at 18.6 us). A lattice merge now holds its decodes from its
  extraction to its split, which emits them after its readout, byproduct parities, turn-back and frames:
  the strip is read right after the last round.
- The held decode of a merge's invented band (strip, faces, bus) was one job, so every row streamed
  through one decoder at the machine's `decoder_bandwidth`: GE2021's merge CNOT fan `cPrepMasked` (n
  targets, 40,824 bits a member at d = 27) took `n · 56 µs` of decoding, 123 ms a call against 0.48 ms
  for the canonical listing, and GE2021's run 745 days. The band is now decoded a job per unit's region
  and per fan member, each one unit's rows over the merge's rounds, as a block's own checks are decoded
  block by block (a decoder per tile keeping pace, the papers' model).
- A strip's two blocks had a merged unit each, called one after the other every round because both touch
  the strip (a merged round 1,650-1,700 ns on GE2021's machine, 4.7 ms on Zhou2025's, against rounds of
  1,125 ns and 1.1 ms). Where both blocks' slots are surely present (a data block and a port, or literal
  blocks) one pair unit now measures both blocks' own checks and faces as one layered round (formals
  `dbase`, `dbase2`; bands `cbase`, `cbaseB` for the second block's declared band, `cbase2`): 1,225-1,275
  ns, and consecutive merged rounds overlap (fresh check qubits), a loop period of 550 ns. L2 counts a
  call as a round of each block. Blocks named by parameters keep a unit each (the second is under its
  presence). Zhou2025 with `lattice-surgery` before the pair and the held decodes: 4.28e17 ns (the
  canonical listing 3.89e17; 8.12e17 with every measurement serialized).
- A frame update on a block (a lattice split's byproduct, a `.qec` `frame on`) waits for its condition's
  decode, and it is a guarded call on the block's qubits, so the next merge on the block waited a decoder
  latency (the merge CNOT: M1 started 10 us after M0's split). In every paper's model a Pauli frame is
  classical and nothing physical waits for it (only a non-Clifford correction waits for the decoder). Option
  `defer-frames` (P2, owner decision 2026-11-04; any `.qec`, not one paper's): a frame update with a
  one-band condition is held instead of written. A later lattice merge whose product it anticommutes with
  gets the condition folded into its outcome: applying P and then measuring Q is measuring Q, flipping the
  outcome, then applying P. The merge's rounds write raw products to a scratch band and its split writes
  each round's corrected product into the outcome cells next to the held decodes, so no round waits for the
  condition and every reader (a frame, a guard, a caller) sees the corrected value. A destructive readout
  the frame commutes with ends it with the block. Anything else that may involve its blocks writes it first,
  as before: a canonical merge on a block it may share, a family merge, a readout it anticommutes with, a
  logical preparation of a port, a call, a loop, a guard, a transversal gate, a magic state, the end of a
  loop or guard body and the end of the unit. Blocks whose indices may coincide count as shared. Neither
  the VM nor the exporter changes: the frame updates that remain are written where they act.
- With `late-items` the late pass moved measurements to the end of their segment: a split's strip readout
  waited for the classical work after it (the CNOT's M1 strip, 8 us), the qubits idle, and background
  maintenance then ran rounds on a port still joined to its strip. Option `early-readouts` (P6): under
  `late-items` a measurement of the program or a gadget keeps its list-scheduled start; gates, frames,
  requests, releases and packed calls still move, and so do a round helper's or a merge round unit's own
  check measurements (their place is the round's layout: kept, Zhou2025's merged rounds lost their overlap,
  1.2 to 1.5 ms a round, +1.3% in all). A readout moved late saves nothing, since its qubit stays allocated
  until its release either way. Zhou2025 with `lattice-surgery`, `defer-frames` and `early-readouts`:
  3.756e17 ns (lattice surgery alone 3.752e17, the canonical listing 3.89e17).
- The two together on the merge CNOT (GE2021's machine, d = 3): M0 at 3.65 us, its split at 6.1 us, M1
  at once, its split at 8.5 us, the port read at 8.5 us; before, M1 started at 16.7 us and the port was read
  at 26.3 us. Detectors complete, the logical action the same, circuit distance d (3, 5), with and without
  maintenance. Test: the `cnot_defer` case of `compiler/test/lattice_merge.ml` (no guard between the two
  merges' round units; the check fails without `defer-frames`).

A family whose mask is read at run time (`mask=input`, CainXu2026 only, a
multi-code file the lowering does not take) or a compile under explicit maintenance (which would maintain
the members read with their undeformed checks) keeps the canonical product.

Compiled, run through the program harness (complete detectors, every observable reading its blocks'
bits) and measured with Stim (`compiler/test/lattice_merge.ml`, `compiler/test/seam_surgery.ml`):

| Merge | d = 3 | d = 5 |
|---|---|---|
| Z̄Z̄ (strip) | 3, 3 | 5, 5 |
| Z̄·X̄ (strip, B turned) | 3, 3 | 5, 5 |
| Z̄Z̄Z̄ (bus) | 3, 3 | 5, 5 |
| X̄Z̄Z̄ (bus, the X factor turned) | 3, 3 | 5, 5 |
| X̄_0 · PROD X̄_(1+i), three members, masks 5, 7 (bus) | 3, 3 | 5, 5 |
| the same, mask 0 (X̄_0 alone) | 3 | 5 |
| Z̄Z̄Z̄Z̄ (bus, algebra and circuit only) | 3, 3 | |

(both basis patterns of each; the canonical ladder's is 1.)

On the papers' `.qec` every X/Z product is now one of these shapes: one to four blocks, mixed letters, and
the fans (all with masks fixed at compile time). The remaining canonical products are those with a Y
factor, `merge Y[w0] Z[|Y+> port]` (and in GE2021 `Y[w0] Z[w1] Z[port]`), one or two sites a paper, in the
gadgets that apply a phase correction from a |Y+> state. Ȳ = iX̄Z̄ on one block needs both of its
boundaries on the bus with a twist defect (Litinski), in-place Y-basis access (Gidney, arXiv:2302.07395)
or the twist-free scheme (Chamberland and Campbell, arXiv:2109.02746); none is built, so those sites stay
at circuit distance 1 and are reported as the authors' and this lowering's open gap.

### The study on GE2021's machine (2026-11-04)

Compiled on GE2021's paper machine (`RuntimeGap/paper_title.machine`) at d = 3, 5, 7, 9, exported with
background maintenance, decoded with PyMatching through sinter (up to 10⁶ shots, 200 errors): memory of
the compiled round back to back and in GE2021's worst idle context (2,250 ns), a ZZ merge of two literal
blocks (the pair unit) against the canonical cat product, and the merge CNOT through a port block
(Z̄_c Z̄_p, X̄_p X̄_t, Z̄_p read) with lattice and canonical merges. Every lattice model has circuit distance
d (Stim) and decomposes without a bare observable (up to 267,000 fault mechanisms at d = 9); the canonical
ZZ has 1, 2, 3, 3 and the canonical CNOT 1, 2, 2, 2. Per round (memory, ZZ: rounds = d) or per CNOT,
the larger of the two basis patterns, SI1000 at p = 10⁻³ (λ = 1):

| | d = 3 | d = 5 | d = 7 | d = 9 |
|---|---|---|---|---|
| memory | 1.6·10⁻³ | 3.2·10⁻⁴ | 5.1·10⁻⁵ | 9.4·10⁻⁶ |
| memory, worst context | 3.5·10⁻³ | 8.6·10⁻⁴ | 2.1·10⁻⁴ | 4.9·10⁻⁵ |
| ZZ merge, lattice (pair unit) | 9.2·10⁻³ | 2.1·10⁻³ | 5.4·10⁻⁴ | 1.5·10⁻⁴ |
| ZZ merge, canonical | 1.3·10⁻² | 4.8·10⁻³ | 3.2·10⁻³ | 2.6·10⁻³ |
| CNOT, lattice (per CNOT) | 1.5·10⁻¹ | 4.8·10⁻² | 1.9·10⁻² | 5.6·10⁻³ |
| CNOT, canonical (per CNOT) | 1.2·10⁻¹ | 1.8·10⁻¹ | 1.7·10⁻¹ | 1.8·10⁻¹ |

Fitted Λ (the factor per two steps of distance, `sys_stim fit`) and the extrapolation to d = 27, Z / X
pattern:

| | SI1000, λ = 1 | SI1000, λ = 2 | uniform, λ = 1 |
|---|---|---|---|
| memory | 5.7, 1·10⁻¹² / 5.6, 2·10⁻¹² | 2.7, 4·10⁻⁸ / 2.6, 6·10⁻⁸ | 2.7, 4·10⁻⁸ / 2.6, 6·10⁻⁸ |
| memory, worst context | 4.1, 1·10⁻¹⁰ / 4.1, 1·10⁻¹⁰ | 2.0, 2·10⁻⁶ / 1.9, 4·10⁻⁶ | 1.6, 5·10⁻⁵ / 1.7, 4·10⁻⁵ |
| ZZ merge, lattice | 5.6, 3·10⁻¹² / 3.9, 6·10⁻¹⁰ | 2.5, 2·10⁻⁷ / 1.9, 1·10⁻⁵ | 3.2, 7·10⁻⁹ / 2.2, 2·10⁻⁶ |
| ZZ merge, canonical | 2.0, 7·10⁻⁷ / 1.7, 2·10⁻⁵ | 1.1, 2·10⁻³ / 1.3, 1·10⁻³ | 0.8 / 1.1 (no suppression) |
| CNOT, lattice | 4.1, 2·10⁻⁹ / 4.6, 6·10⁻¹⁰ | 2.1, 2·10⁻⁵ / 2.2, 2·10⁻⁵ | 2.0, 3·10⁻⁵ / 3.3, 6·10⁻⁸ |
| CNOT, canonical | 1.3 / 1.2 (no suppression) | below 1 | below 1 |

GE2021's premise, `0.1 (100 p)^((d+1)/2)` a round a patch, is Λ = 10 and 10⁻¹⁵ at d = 27. Under SI1000 at
the paper's p = 10⁻³ the compiled round has Λ ≈ 5.7 (10⁻¹² at d = 27, a thousand times the premise), its
worst idle context Λ ≈ 4.1 (10⁻¹⁰), a lattice merge round Λ ≈ 4 to 5.6 and the merge CNOT about 10⁻⁹. The
canonical constructions do not improve with distance (circuit distance 2 to 3). Twice the noise, or the
uniform profile, brings everything near threshold. That profile charges idle `p` per `gate2q_ns` (50 ns),
11p on a data qubit during one 550 ns measurement; it is not a standard uniform model, and its column
measures a harsher rule than any paper states (the next section uses the paper's rule). Before the pair
unit, background maintenance and the held decodes, a lattice merge round was idle-dominated: 2.9·10⁻² at
d = 9, Λ 2.6. These are estimates from four distances (the fit's statistics are `sys_stim fit`'s); the
volumes that turn them into the location bound are the next step.

### The paper's own noise rule on the compiled schedule (2026-11-05)

Two questions are kept apart. The premise gap: does the paper's stated noise rule describe the platform
it targets? The compilation gap: under the paper's own rule, does the compiled schedule keep the paper's
rate? Both are the authors' gaps, and they compound.

**Textbook circuits.** Stim's generated rotated memory (`surface_code:rotated_memory_z`/`_x`, no
FormalRV compiler), p = 10⁻³, d rounds, PyMatching, fitted over d = 5, 7, 9 (`sys_stim fit`), the larger
of the two bases:

| Model | Λ | ε at d = 27 |
|---|---|---|
| GE2021's premise, `0.1 (100 p)^((d+1)/2)` | 10 | 10⁻¹⁵ |
| uniform as Stim generates it (p after each Clifford, on data qubits before each round, on each measurement and reset) | 10.3 | 1.7·10⁻¹⁶ |
| SD6 (p on every operation and every idle layer) | 7.4 | 2.8·10⁻¹⁴ |
| SI1000 by layers (measurement 5p, reset 2p, idle p/10, 2p beside a measurement or reset) | 6.0 | 4.8·10⁻¹³ |

GE2021's premise is the uniform model's figure, seven times above it. SI1000 (Gidney, Newman, Fowler and
Broughton, 2021, the first author's own group) is the accepted model of the platform GE2021 targets, and
on it the textbook round is 480 times the premise at d = 27. The premise is SI1000 at p = 6.5·10⁻⁴
(sampled: Λ 9.4 to 10.1, 1.0·10⁻¹⁵ at d = 27), hardware 1.5 times better than the stated p. This is the premise gap:
p = 10⁻³ for every operation requires readout and reset as good as a two-qubit gate and no noise on the
data qubits during a 550 ns readout. The compiled round of the study above, under SI1000, is 1.4 to 1.9
times the textbook round at d = 3 to 9.

**The paper's rule on the compiled schedule.** The profile charges `p` after every gate, before every
measurement and after every reset, a route as two two-qubit gates, and idle depolarizing `q` per µs, the
one parameter a per-operation rule leaves free once durations are real:

```
noise premise_q2:
  const p = 0.001
  const q = 0.002
  idle: depolarize1 q per 1000 ns
  after gate1q: depolarize1 p
  after gate2q: depolarize2 p
  before measure: flip p
  after reset: flip p
  busy route: depolarize1 q per 1000 ns
  after route: depolarize1 0.75*(1 - (1 - 4*p/3)^(route_latency_ns/gate2q_ns))
```

The compiled back-to-back round meets the premise at d = 27 for `q` between 1 and 2·10⁻³ per µs. Inside
that bracket each compiled context is compared with the paper's charge for it, priced at the back-to-back
round's simulated rate under the same `q`: a round in the worst context as one block-round, a merged
round as two, a CNOT as its three blocks for its compiled span in rounds (19.3 to 32.7 µs at d = 3 to 9;
its length is a runtime cost the VM counts, not counted again here). The circuits of the study above,
sampled under `q` = 1, 2 and 4·10⁻³ per µs (up to 3·10⁷ shots or 200 errors), fitted over d = 5, 7, 9,
both bases:

| Compiled context ÷ the paper's charge | q = 10⁻³/µs, d = 9 | d = 27 (fit) | q = 2·10⁻³/µs, d = 9 | d = 27 (fit) |
|---|---|---|---|---|
| back-to-back round ÷ the premise | 0.2 | 0.03–0.09 | 0.5–0.7 | 1.7–1.9 |
| worst idle context (2,250 ns); Λ 9.0, 6.3–6.4 | 3.3–3.5 | 23–48 | 5–6 | 90–110 |
| ZZ lattice merge, per merged round, X pattern (the Z pattern is at most 1) | 9.4 | 190 | 5.8 | 40 |
| lattice CNOT | 2.7–4 | 25–170 | 1.7–3.4 | 5–37 |

At `q` = 4·10⁻³ the back-to-back round itself misses the premise (25 to 40 times at d = 27) and the worst
context is 890 to 1,400 times the round.

- The gap is in the slope. At d = 3 and 5 every context is within a few times of the paper's charge; each
  ratio grows with every two steps of distance, because the context's Λ is 6 to 9 where the round's is 9
  to 12. The d = 9 columns are sampled; the d = 27 columns extrapolate three distances.
- Where it comes from: rounds on one block 2,250 ns apart (the magic-state items of the census above)
  leave its data qubits 1,175 ns idle; a merge routes its strip's part ancillas (550 routes at d = 5) and
  its pair round spans 1,225 to 1,275 ns; the CNOT's qubits idle 44% of its span, with 1,100 routes at
  d = 5.
- The paper specifies none of these schedules. A better scheduler could narrow part of the gap; what is
  shown is what the paper's machine gives the paper's program under this compiler.
- Routes: the table prices a route as two two-qubit gates. Priced as one operation (`after route:
  depolarize1 p`, the plain form of the paper's rule, used for every paper below), at `q` = 2·10⁻³ a
  round the compiled round meets the premise at d = 27 (1.0 to 1.3 times), the worst idle context is 69
  to 140 times the premise at d = 27 and 140 to 350 times at d = 31, the ZZ merge's X pattern 2.8 times its
  two block-rounds at d = 27 (the Z pattern below them) and the CNOT within its charge. The merges' gap is
  the routes' price; the idle context's is not.

**The location bound by context, GidneyEkera2021Fixed (d = 31).** Volumes: the VM's block-rounds of
the listing of record (4.07·10¹⁵; the lattice listing's VM run is pending), and the `.qec`'s at its
point (`export_hierarchy --context-counts`): 1.015·10¹³ merged block-rounds (5.07·10¹² merged rounds of
two blocks), 1.45·10¹¹ logical measurements (d rounds each), no gadget rounds; the worst idle context
taken as each of the 6.91·10⁹ CCZ-type states' three blocks for d rounds (6.4·10¹¹, an estimate: the
census places the 2,250 ns interval in the magic-state items). The rest of the block-rounds are
background maintenance, back to back. Rates under the plain rule, fitted over d = 5, 7, 9 (`sys_stim fit
--term`, the fit of the upper bounds; the estimates' fit in brackets), plus the factory's 0.0071:

| Idle `q` a round (T1 = T2 = T) | maintenance | merged rounds | worst idle context | L | success `e^−L` |
|---|---|---|---|---|---|
| 10⁻³ (0.8 ms) | 0.067 | 2·10⁻⁵ | 2·10⁻⁵ | 0.074 | 0.93 |
| 2·10⁻³ (0.4 ms) | 0.113 (0.061) | 4·10⁻⁴ | 0.003 | 0.12 (0.071) | 0.88 (0.93) |
| 4·10⁻³ (0.2 ms) | 10.1 | 0.011 | 0.71 | 10.9 | 2·10⁻⁵ |

The paper's own budget is 0.051 (success 0.95). Under the paper's rule the compiled schedule's bad
contexts are rare (99.7% of block-rounds are maintenance), so the budget grows 1.4 to 2.4 times; what
decides the run is the idle rate. A qubit idle for `t` under amplitude and phase damping with
T1 = T2 = T has Pauli error `3t/(4T)` to first order, so `q` a round of 1,075 ns is coherence
`T ≈ 3·1,075 ns/(4q)`: the premise holds with T ≳ 0.4 ms, and at T = 0.2 ms the run fails. The idle rate
the premise needs is a statement about the hardware the paper leaves implicit.

**Each paper's own rule.** The same study on each paper's machine with its recipe (and the lattice
options), its law at its distance and its census's worst interval: the plain rule at the paper's `p`, `q`
= 0.5, 1, 2, 4 times `p` a round, d = 3 to 9, fitted over d = 5, 7, 9. The calibration is the bracket of
sampled `q` in which the compiled back-to-back round meets the paper's law at the paper's distance (`T`
as above). Ratios are to the paper's charge (a merged round as two block-rounds); the budget is the QEC
part of the location bound by context over the VM's block-rounds of the listing of record and the
`.qec`'s counts at the point, against the paper's law over the same volumes (the fit of the upper bounds;
of the estimates in brackets).

| Paper (law, d) | calibrating `q` a round (T) | worst idle context | merged round | QEC budget ÷ the paper's |
|---|---|---|---|---|
| GE2021 (`0.1 (100p)^((d+1)/2)`, 27) | 1 to 2·10⁻³ (0.8 to 0.4 ms) | 1.8 to 140 | 0.2 to 2.8 | 1.3 (0.45) to 2.2 (1.3) |
| Textbook (the same, 27) | 1 to 2·10⁻³ | 5 to 150 | 0.5 to 1.2 | (no VM report read) |
| Jacinto2026 (`2α (p/p_th)^((d+1)/2)`, Λ 7.43, 35) | 2 to 4·10⁻³ (0.4 to 0.2 ms) | 1.7 to 810 | 0.05 to 0.65 | 0.07 (0.05) to 4.8 (3.8) |
| Zhou2025 (`0.1·10^(−(d+1)/2)`, 27; 1 ms rounds) | 1 to 2·10⁻³ (0.75 to 0.4 s) | not used (below) | 7 to 500 | 0.24 (0.05) to 4.8 (2.8) |
| Gidney2025 (10⁻¹⁵ at 25) | 0.5 to 1·10⁻³ (1.6 to 0.8 ms) | 6·10⁵ to 2·10⁸ (21,325 ns, a transfer) | 2.3 to 2.5 | 11 (7) to 2,400 (1,900) |
| Beverland2022 (`0.03 (p/0.01)^((d+1)/2)` a cycle of d rounds, p = 10⁻⁴, 13), sampled at p = 4 and 8·10⁻⁴ against the law at the same p | none: at `q` = p the round is 7.7 times the law | 110 to 1,300 (1,800 ns) | 280 to 1,800 | (not composed) |

- Merges hold 0.15% to 0.28% of the block-rounds and the worst contexts fewer, so the budget follows
  the back-to-back round, and so the idle rate: across each bracket the budget moves by a factor of 2
  (GE2021) to 70 (Jacinto2026). Zhou2025 is the exception: a merged round on its machine moves atoms for 500 µs, its data idle for
  milliseconds, and at `q` = 2·10⁻³ its merged rounds carry 5.7 of its 18.7.
- Gidney2025's worst context is a cold-to-hot transfer: `merge Z[Cold[..]] Z[LogicalAncilla[0][0]]` (or a
  `Hot2` block), extracted `phase=inner rounds=44`, runs in a loop of 44 trips every 21,325 ns, each trip
  the yoked block's inner round and one round of the d = 25 surface partner, so the partner waits 20 µs
  between its rounds (`gLoop1`, `gQftStage__Cold`, `gQftMeasure`, `tailAfterPrimes`, the program). The
  `.qec`'s phased extractions at the point (`phased_rounds`, an upper bound on the partners' rounds: 11
  of its 13 sites have one surface partner) are 2.44·10⁹; at `q` = 0.5 and 1·10⁻³ they carry 1.9 and
  527 of a QEC budget of 2.5 and 528, against the paper's 0.224 for the same hot block-rounds (its cold
  storage, 0.32, is not simulated here). The paper does not state the transfer's schedule; a lowering
  that kept the partner's own checks back to back while the yoked block finishes its inner round would
  remove most of it, and the context is to be measured again after such a change.
- Beverland2022 at p = 10⁻⁴: 2·10⁷ shots fail only at d = 5 and a few times at 7, so its circuits were
  sampled at p = 4 and 8·10⁻⁴ (`q` = 1 and 2 times p a 600 ns round) against its law at the same p. The
  back-to-back round has the law's slope (Λ 28 against 25, 12.7 against 12.5) and 7.7 to 23 times its
  rate at d = 13, at the lowest idle rate sampled: the law's prefactor per round (0.03/d) is about ten
  times below the textbook circuit under uniform noise at the same p (the calibration above, 9 times at
  d = 13 and 14 at 27), so Beverland's premise is short before any compilation. Its worst idle context
  (1,800 ns) is 110 to 1,300 times the law and a merged round 280 to 1,800 times two block-rounds, with
  slopes below the law's, so the contexts' ratios grow with distance; with the same slope the round's
  prefactor gap carries to p = 10⁻⁴.
- Zhou2025's census interval of 54 ms (in `powerProductRelease`, whose body works on other blocks
  between a block's rounds) is the census's safe overstatement, not a measured wait; its worst-context
  rates (no suppression) are not used.
- Gidney2025's test merge on blocks named by parameters is refused by C4 under its recipe's
  `frame-order`, canonical or lattice alike (the second block's band, under its presence, is not proved
  inside the extent when the blocks may coincide); its study uses the literal-block merge's rounds.

**Without a premise.** The same compiled circuits under SI1000 at each paper's stated p, untuned (a
route one operation at p; Beverland2022 sampled at p = 4 and 8·10⁻⁴ against its law at the same p, the
ratio stable between them), fitted over d = 5, 7, 9, against each paper's own rate at its distance; then
the distance at which the QEC part of the location bound over the run (the VM's block-rounds, growing
with d) is at most 0.05, under the paper's law and under the compiled rates, and their ratio as time per
run (about linear in d) and qubits (d²). Zhou2025 runs on neutral atoms, outside SI1000, and is not
included.

| Paper | back-to-back round | worst idle context | merged round (per round) | d for L ≤ 0.05: law, compiled | time per run, qubits |
|---|---|---|---|---|---|
| GE2021Fixed (31) | 2.5·10³ (at 27) | 3.3·10⁵ | 4.6·10⁴ | 31, 43 | 1.39, 1.92 |
| GE2021 (27) | 2.5·10³ | 3.3·10⁵ | 4.6·10⁴ | 33, 45 | 1.36, 1.86 |
| Textbook (27) | 3.3·10³ | 3.9·10⁵ | 2.0·10⁴ | (no VM block-rounds read) | |
| Jacinto2026 (35) | 230 | 1.9·10⁴ | 6.5·10³ | 39, 45 | 1.15, 1.33 |
| Gidney2025 (25) | 1.3·10⁶ | 6·10¹³ (Λ 1.0) | 3.5·10⁵ | 27, 51 (hot rounds only) | 1.89, 3.57, and its transfers at no distance |
| Beverland2022 (13) | 5·10³ to 7·10³ | 1.4 to 2.7·10⁴ | 1·10³ to 2.9·10⁴ | 17, 21 (slope taken as half the law's, as sampled) | 1.24, 1.53 |

- The compiled back-to-back round under SI1000 has Λ 5.2 to 5.4 on the superconducting machines (3.6 on
  Gidney2025's, whose round is longer), against the laws' 7.4 to 12; at the papers' distances that is a
  factor of 230 to 10⁶, and the runs do not succeed at the audited distances (QEC budgets of 130 to
  3·10⁵).
- Gidney2025's transfer context is above threshold under SI1000 (Λ 1.0, 6.5% a round at d = 25): no
  distance absorbs it as compiled.

**Neutral atoms.** The machine is hardware-agnostic: a neutral-atom machine is its latencies (Zhou2025's:
two-qubit gates 100 µs including the move into the entangling zone, imaging 500 µs, a route, an atom's
move between traps, 500 µs) and a platform profile (`compiler/test/fixtures/sys_stim/neutral_atom.noise`,
its sources in that folder's README): CZ 99.5%, one-qubit gates 99.912%, readout 99.8%, dephasing at
`T2` = 1.5 s and loss at the trap lifetime (`erase p per D unheralded`, the loss rate added for it) while
idle, moving or in a gate's window, a move's 0.1% at its end, imaging loss, and up to 0.1% per 500 µs on
every live atom while others are imaged. `s` scales them together. Zhou2025's compiled round, ZZ merge
and lattice CNOT (d = 3 to 9, its recipe), against its own `10⁻¹⁵` at d = 27:

| Profile | back-to-back round | ZZ merge, per round | lattice CNOT, per round of its span |
|---|---|---|---|
| `s = 1`, the published hardware | Λ 1.7 to 1.8, 3 to 5·10⁹ | 3·10⁷ to 3·10¹⁰ | 3 to 5·10¹⁰ |
| `s = 0.2`, CZ at 10⁻³ with the platform's proportions | Λ 10.6 to 11.9, 0.03 to 0.11 | 0.003 to 0.6 | 0.7 to 3 |

- With the published figures the compiled code barely suppresses (Λ < 2): no distance gives a run, and
  the gap at d = 27 is 10⁹ to 10¹⁰. At the paper's p in the platform's proportions the premise holds:
  readout is 0.4 of the CZ error (SI1000 takes 5), idling costs little at `T2` = 7.5 s, and the plain round
  is ten times below the premise. Zhou2025's gap is the hardware's: a CZ error five times smaller than
  the published 0.5%.
- Attribution at `s = 0.2`, d = 5 and 7 (`--drop`, one origin at a time): without the gates' noise the
  merge and the CNOT lose 98 to 100% of their logical errors, without the imaging spectators 20 to 45%;
  without the routes' noise (transit and the move's depolarizing; its loss is tagged `erase`) or without
  idle the change is +18 to −19%, inside the sampling spread. Moves cost these circuits time, not fidelity,
  as Bluvstein et al. report; the census's 54 ms context, an overstatement, is not simulated.


**CainXu2026's LP24 blocks on neutral atoms.** CainXu2026 runs high-rate lifted-product blocks, LP24
`[[5278,1480,≤24]]` with weight-10 checks, at an assumed block error of `10⁻¹¹` a 1 ms cycle at physical
error 10⁻³. Its listing's round gadget (5,278 data and 3,822 check qubits, 951 µs) was cut verbatim into
a small listing (the joined listing's md5 kept beside it), its code read from the `.qec` (`--codes-from`),
every one of the 1,480 logicals an observable (a block fails when any does), one round in the Z basis
under the neutral-atom profile, decoded with BP-LSD (`stimbposd` 0.2.0 on `ldpc` 2.4.1, minimum-sum,
30 iterations, LSD order 0; PyMatching cannot decode a weight-10 code). A one-round experiment carries
the block's preparation and readout as well, so it errs high against a steady round.

| `s` (CZ error) | shots | block failures | rate |
|---|---|---|---|
| 1 (0.5%, published) | 5 | 5 | ≳ 0.5 (21% of detectors fire) |
| 0.8 | 30 | 20 | 0.67 |
| 0.6 | 120 | 18 | 0.15 |
| 0.4 | 800 | 2 | 2.5·10⁻³ (95%: 3·10⁻⁴ to 9·10⁻³) |
| 0.2 (CZ 10⁻³, the paper's p) | 4,000 | 0 | < 7.5·10⁻⁴ (95%) |

- With the published figures the block is above threshold.
- Between `s` = 0.6 and 0.4 the rate falls as `s^10`, an effective distance near 20. Extrapolated from
  `s` = 0.4 with that slope (to 12), the block error at the paper's p is 6·10⁻⁷ to 2.4·10⁻⁶ a round
  (7·10⁻⁸ to 9·10⁻⁶ with the point's spread): 10⁴ to 10⁶ times the paper's `10⁻¹¹`, an estimate from
  an empirical slope, not a bound (LP24's circuit distance is not computed); see the withdrawal below.
- Withdrawn as a gap (2026-11-06): the decoder above is weak. Under the paper's own noise model
  (two-qubit depolarizing `p` after each CNOT, depolarizing `p` after preparation and before
  measurement, nothing else), the X basis, one round, at p = 0.4%: 40 failures in 133 shots with the
  decoder above, 3 in 400 (7.5·10⁻³) with the paper's BP (min-sum, serial schedule, 100 iterations; LSD
  order 0). The paper decodes with an ensemble of five BP-LSD at LSD order 5 and converts a 12-round
  experiment to a rate a cycle; its `10⁻¹¹` at 0.1% with slope 12 implies 1.7·10⁻⁴ a cycle at 0.4%,
  40 times below the matched point, a factor those differences can account for. The paper's value is an
  extrapolation: `y = a·p^12` (slope d/2, the steepest a distance-24 code allows, with 24 an upper
  bound) through its smallest simulated p only. Our compiled one-round circuit has an undetectable
  logical error of 26 faults (Stim's bounded search, an upper bound), no sign of a distance lost to hooks.
  The slope at lower p under matched decoding is being measured.

- Next: the lattice listings' VM block-rounds, and the worst context's volume from the listing rather
  than the estimate.

**Distances 11 and 13 (7 to 9 November 2026).** The same test programs compiled at d = 11 and 13 by the
same compiler and recipes, exported under the same profiles, decoded with PyMatching (100 to 150 errors a
point; some Z-pattern points at d = 13 have under 30, and Gidney2025's ZZ merge at d = 13 none), fitted
over d = 5 to 13. Ratios are a round of the experiment against one block-round of the paper's law (the
paper charges a merged round as two block-rounds, a CNOT's span as three).

Under SI1000 at each paper's p the gap splits in two: the noise model (Stim's textbook rotated memory, no
FormalRV compiler, against the law) and the compilation (the compiled circuit against that textbook
circuit, both under SI1000). Measured at d = 13, fitted to the paper's distance:

| Paper (d) | noise model, d = 13 → d | compiled round ÷ textbook, d = 13 → d | ZZ merge, X pattern ÷ two textbook rounds, d = 13 → d |
|---|---|---|---|
| GidneyEkera2021 (27) | 14–15 → 470–580 | 1.8–2.2 → 2.7–4.6 | 26 → 220 |
| Textbook (27) | 14–15 → 470–580 | 1.8 → 2.1–3.7 | 25 → 180 |
| Jacinto2026 (35) | 1.8–1.9 → 17–23 | 1.8–2.1 → 3.4–7.9 | 23 → 660 |
| Gidney2025 (25) | 49–53 → 2,800–3,500 | 17–20 → 270–330 | 26 → 180 |
| Beverland2022 (13, sampled at p = 8·10⁻⁴) | 620 (textbook 3.0·10⁻⁸, law 4.8·10⁻¹¹) | 10 (3.0–3.3·10⁻⁷) | |

- The ZZ merge's Z pattern is 1.5 to 2.2 times two textbook rounds for every paper.
- The back-to-back round holds at least 99.7% of a run's block-rounds, so it sets the QEC budget, and its
  gap is mostly the premise: the laws are what uniform per-operation noise gives (Stim's uniform model,
  Λ 10.3, GE2021's law; SD6, Λ 7.4, Jacinto2026's 7.43), with readout and reset at `p` and nothing on
  the data during a 550 ns readout. SI1000 charges readout `5p`, reset `2p`, `2p` on the waiting data,
  and idle `p/10` per 25 ns (coherence about 0.2 ms).
- The compilation's share is largest in the merges, 180 to 660 times at the papers' distances, but
  merges are 0.15 to 0.28% of the block-rounds: an estimated 7 to 23% added to a run's budget.
- Gidney2025 is the exception: its compiled round (Λ 3.8) is 270 to 330 times the textbook round, and
  its transfer context decides its budget (above).

Each paper's own rule at the top of its calibration bracket, so that the back-to-back round's ratio near
1 holds by construction (X / Z pattern):

| Paper (`q` a round) | back-to-back round | ZZ merge | lattice CNOT |
|---|---|---|---|
| GidneyEkera2021 (2·10⁻³) | 1.47 / 0.20 | 8.2 / 0.11 | 2.66 / 1.51 |
| Textbook (2·10⁻³) | 1.05 / 0.67 | 7.9 / 0.046 | 4.3 / 1.8 |
| Jacinto2026 (4·10⁻³) | 2.25 / 0.53 | 2.87 / 0.032 | 0.35 / 0.23 |
| Gidney2025 (1·10⁻³) | 0.61 / 0.86 | 7.6 / 0.043 | 12.5 / 1.36 |
| Zhou2025 (2·10⁻³) | 0.56 / 0.35 | 1,490 / 5.9 | 10.5 / 11.7 |

- Zhou2025's X-pattern merge (1,490; 2,150 by the fit of the upper bounds; local Λ 4.7 from d = 9 to 11
  and 7.1 from 11 to 13, 103 errors at d = 13) is at `q` = 2·10⁻³ a 1 ms round, coherence about 0.4 s.
  At `q` = 0.5·10⁻³ (about 1.5 s, the platform's published `T2`) it is 2.3 (d ≤ 9), and under the
  neutral-atom profile at the paper's p the merge is 0.003 to 0.6 of the paper's charge (above). The gap
  holds only if the idle coherence is as short as the round allows; the paper does not state it.

## 9. Implementation

| Piece | Where |
|---|---|
| `.sysprog` text → `Sys_ast` | `compiler/lib/syntax/sys_text_input.ml` |
| Pauli-Lindblad calculus | `compiler/lib/sys_to_stim/pauli_lindblad.ml` |
| `.noise` profiles | `compiler/lib/sys_to_stim/noise_profile.ml` |
| Unrolling a gadget into timed operations | `compiler/lib/sys_to_stim/sys_expand.ml` |
| Records, detector checks, observables | `compiler/lib/sys_to_stim/record_tracker.ml` (on `Sysc_stab`) |
| Timeline, noise, Stim text | `compiler/lib/sys_to_stim/noisy_circuit.ml` |
| Memory experiment of a round gadget | `compiler/lib/sys_to_stim/memory_harness.ml` |
| Experiment of a program body or gadget call (merges) | `compiler/lib/sys_to_stim/program_harness.ml` |
| Graph-like distance | `compiler/lib/sys_to_stim/dem_distance.ml` |
| Round contexts of a listing, the worst one | `compiler/lib/sys_to_stim/context_census.ml` |
| Rates, bounds, extrapolations, `V·ε` | `compiler/lib/sys_to_stim/ler_fit.ml` |
| Command line | `compiler/bin/sys_stim.ml` (`memory`, `program`, `census`, `fit`, `distance`) |
| Tests and preset profiles | `compiler/test/sys_stim_*.ml`, `compiler/test/hook_order.ml`, `compiler/test/fixtures/sys_stim/` |

Supported operations: one- and two-qubit Clifford gates, measurements, routes, requests and releases,
linear record parities, `case` on a parameter, guards of Pauli gates on one record band, Pauli frame
updates (carried through the gates to the observables they reinterpret). Refused by name: `request_magic`, `ppm_rotate`,
`idle_extract`, guards over several bands or of non-Pauli bodies.

## 10. Hook order

The first exports showed that the compiled rounds did not have the distance of their code. A fault on a
check's ancilla between two of its CNOTs spreads the check's Pauli onto the data qubits the ladder has
still to reach (a hook). The compiler laddered every face in the order the code declares its sites, row by
row, so a Z check's hook was a pair along one row, the direction of Z̄; hooks then build Z̄ from half as
many faults. The layered rounds (`layered-rounds`) re-sorted each ladder by when its data qubits were
free, which put some X checks' hooks along X̄ as well.

| Round (Stim's shortest graph-like error, Z / X memory) | declared order | hook-safe order |
|---|---|---|
| d = 3, `ZZmerge` example | 3 / 2 | 3 / 3 |
| d = 5 sequential / layered | 5 / 3, 4 / 3 | 5 / 5, 5 / 5 |
| d = 7 sequential / layered | 7 / 4, 6 / 4 | 7 / 7, 7 / 7 |
| d = 27 on GE2021's paper machine (layered) | 26 / 14 | 27 / 27 |

The compiler now ladders a weight-4 face so that its last two sites lie across the logical of the check's
Pauli: one column when that logical runs along a row of the tile, one row when it runs along a column
(`Sysc_expand.hook_safe`). Tiles and directions are read from the declaration, as `local-rounds` reads
tiles; a check that is not such a face keeps its declared order. The layered scheduler keeps each face's
two pairs apart and lets either pair go first (`layer_ladders ~split`). C2 and L1 are unchanged: the gates
of one check commute, and both compare each check's simulated outcome. Test: `compiler/test/hook_order.ml`.

The constraint costs time. A round is its checks one after another, so on a data qubit the gates of one
Pauli wait for the other's, and with every ladder split the layering needs one step more: the d = 27 round
on GE2021's machine takes 1,125 ns instead of 1,075 ns (d = 5 unchanged, d = 7 25 ns more). A uniform
choice of pairs per Pauli and reordering the last checks first did not remove the step. The textbook
four-step round is shorter, but it interleaves X and Z checks in no order of the checks, which C2 and L1
refuse; accepting it would need checkers that simulate the whole round.

The listings of record were compiled before this change (their VM verdicts pin their md5), so they keep
the halved distance until they are compiled again and the VM is run on them again.

## 11. Open items

- Leakage (phase 2): a leakage-aware sampler in the style of Google's Pauli+ (`leaky`), with leakage and
  seepage channels and leakage-removal operations. The profile reader refuses `leak` until it exists.
- Harnesses beyond memory and products: transversal gates, `|Y+>` preparation, and magic-state
  consumption with a stabilizer stand-in for the state (`request_magic` is refused today).
- Lattice surgery for products with a Y factor (twist, in-place Y access or twist-free); the surgery
  windows' correction type, if the windows stay; `lattice-surgery` as the default once the listings of
  record are regenerated with it.
- The formalism's extensions the literature asks for, in its order (the loss rate per waiting time is
  done, `erase p per D`): weight-2 spectator Pauli terms for
  crosstalk, a burst as a time-local state with its own simulated `q`, polynomial state laws (the `n̄²`
  term of trapped-ion gates), dephasing tied to the time since the last echo for 1/f platforms.
- Each paper's own noise premise as a profile beside its machine, for the paper's rates on its own
  compiled schedule, calibrated as GE2021's rule is above (the idle rate at which the compiled
  back-to-back round meets the paper's law at the paper's distance).
- Coherent errors: results assume Pauli-twirled noise. Pauli twirling can underestimate the logical error
  rate (Tomita and Svore, arXiv:1404.3747), so each result states that premise, which randomized compiling
  makes exact in expectation (Wallman and Emerson, arXiv:1512.01098).
- Rounds per block kind in the VM, to replace `V_total · max_k ε_k`; a VM edit needs the owner's approval.
- Modular links: Bell-pair noise on routes that cross a module boundary needs an annotation of which
  routes cross one.
- Retire `FormalRV/QEC/LatticeSurgery/StimEmit.lean` and `boardStim`/`surgeryStim` once the exporter covers
  them.
