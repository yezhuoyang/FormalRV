# Logical noise by spacetime location

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) ·
[Simulated error rates](STIM_LER_EXPORT.md) · [Noise counts of a `.qppm`](../../scripts/noise/README.md)

A run of an error-corrected program succeeds with the probability of the ideal circuit, less what logical
errors can take away. This page says how FormalRV counts logical errors: each error belongs to one place and
time of the run, a location, and every location is counted once.

## Why locations

It is also correct to give each logical instruction the error of the whole machine during that instruction.
The theorem for this is `NoisyAs.close` in
[`LogicalNoise.lean`](../../FormalRV/Descent/Passes/Noise/LogicalNoise.lean). Hundreds of instructions run in
parallel, so this counts an idle block once for each of them, and the bound says nothing for a program of
realistic size. Counted by location, an idle block costs one error rate per round, whatever else runs.

## The model

A location is one of these:

- one code block during one round of error correction, idle or inside a merge;
- one logical measurement, or one `|Y+⟩` preparation;
- one consumed magic state.

The assumptions are:

1. The run is the ideal program with a channel inserted at each location. The channels need not be independent
   and need not be stochastic, so coherent noise is covered.
2. The channel at location `ℓ` is within `δ_ℓ` of the identity on every observable. A location that fails with
   probability `ε` has `δ = 2ε`.
3. The ideal steps compose to the compiled program. The Lean proofs of the `.qppm` give this for the logical
   program. For the `.qec` and the `.sysprog` it rests on the checks of the compiler and of the VM.

## The bound

For locations that fail with probability `ε_ℓ`:

```text
Pr[success, noisy]  ≥  Pr[success, ideal] − L,     L = Σ ε_ℓ
```

Sorted by kind, `L = Σ V_k·ε_k + Σ M_r·q_r + Σ Q_s·μ_s`: `V_k` block-rounds of code `k`, `M_r` logical
measurements of `r` rounds, `Q_s` magic states of kind `s`, each with its error rate.

| Theorem in [`LocationNoise.lean`](../../FormalRV/Descent/Passes/Noise/LocationNoise.lean) | Statement |
|---|---|
| `chain_close` | If each step is within `δ_t` of its ideal step, the run is within `Σ δ_t` |
| `located_close` | The same for noise inserted after ideal steps |
| `stochastic_within` | A location that fails with probability `ε` is within `2ε` of the identity |
| `event_close_half` | For runs that preserve the trace, the probability of an event moves by at most half the bound |
| `success_close` | The three together: the probability of an event moves by at most `Σ ε_t` |

Errors add because an ideal step cannot increase the trace of a state. No independence is used.

### Independent faults

The sum is useless once `L` exceeds the ideal success. If each location fails independently of what happened
before, whatever the fault does, the run without any fault is one branch of the noisy run, and

```text
Pr[success, noisy]  ≥  exp(−Λ) · Pr[success, ideal],     Λ ≥ Σ q/(1 − q)
```

This is `fault_event_ge` in
[`LocatedStochastic.lean`](../../FormalRV/Descent/Passes/Noise/LocatedStochastic.lean). It stays positive for
any number of locations, and it does not cover coherent noise, amplitude damping or leakage.

## What the `.qppm` prints

Every `.qppm` states the noise model in its `noise` block and the bound in every row. This is the
specification of the adder in [`cuccaro.qppm`](../../FormalRV/Examples/Cuccaro/cuccaro.qppm), shortened:

```text
noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
        prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
        idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
        N_I = V

ensures {{ … }}  within ||Tr_anc(.)||_1 <= 2 * (pL * NL_ccAdder(n, base) + pT * NT_ccAdder(n, base) + pI * N_I)
```

`N_L` counts measurements and `|Y+⟩` preparations, `N_T` counts magic states, and each gadget has its own
counts. An outcome bound loses the same sum once instead of twice. The synthesis error of rotations is a
separate term `E`. A paper's program also prints the bound for independent faults and the number of runs that
follows from it.

A `.qppm` has no time. The number of idle locations is therefore a free quantity `V` at this stage, and the
schedule supplies it. The compiler prints the counts in `compiler/lib/prog_to_qppm/noise_count.ml`; the Lean
model of the row is in [`LocatedNoise.lean`](../../FormalRV/Descent/Passes/Noise/LocatedNoise.lean). In each
audit whose program row is proved, `artifact_meets_printed_spec` is the theorem and `StochasticSuccess.lean`
holds the version for independent faults.

## What a fault does

`formalrv noise logical FILE.qppm --summary OUT.json` lists the locations of a `.qppm` and follows each Pauli
fault, or wrong outcome, to the end of the run: which later records and corrections go wrong, and which Pauli
operator is left on the qubits. It stops at a branch that the fault flips, and says so, since what follows is
then no Pauli error. The rules are in
[`fault_locations.ml`](../../compiler/lib/prog_to_qppm/fault_locations.ml), and its test compares every
prediction with a simulation of the faulty run. The bounds do not use this report: they allow any fault.

## Counts from the schedule

The resource VM counts locations on the compiled `.sysprog` during the walk that checks time and space. The
report (`--json`) has them under `location`:

| Field | Meaning |
|---|---|
| `block_ns` | live time of the maintained blocks, summed over the blocks |
| `block_rounds` | the same divided by the round of `spec maintenance`; with several codes, one count per code as well |
| `qubit_ns_block_allocations` | live time of allocations of at least `FORMALRV_VM_LOC_BLOCK` qubits (2 unless set) and of the data register |
| `block_rounds_active`, `block_rounds_idle` | rounds at the active and at the slower idle cadence, when the listing declares an `idle_period` ([rule](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)) |
| `opcode_counts` | operations by name: among them measurements, decodes, magic states by kind, and `magic error ppq`, the sum of the error rates in the factory contracts |

The counts compose like the instruction count: sums over calls, the largest of exclusive alternatives, trips
times the body for a loop. They are upper bounds. A maintained block that outlives the gadget that allocated
it is refused (`MAINTENANCE_RETAINED`). `FORMALRV_VM_LOC_COUNT_ONLY=1` counts without checking capacities and
budgets. The verdict is then `LOCATION_COUNT_ONLY`, which is not a validation.

## Rates

The rates are inputs. Each has a source outside the count: a figure that a paper states, or a
[simulation of the compiled round](STIM_LER_EXPORT.md). A report gives the bound at the stated rates. The
volume formula, the run time and the independence assumptions of a paper are not used.

A measurement with fewer rounds than the code distance has its own rate `q_r`. The rate per block-round does
not cover it.

## Limits

- The bound says nothing about the rates themselves.
- The VM does not separate the rounds of a merge, or rounds with a long wait between them, from the other
  rounds of a code.
  [STIM_LER_EXPORT.md](STIM_LER_EXPORT.md#the-papers-own-noise-rule-on-the-compiled-schedule) shows how to
  charge such contexts apart.
- Noise on a block that is no longer used cannot change the outcome. The counts include it, which is correct
  but not tight.
- The counters of the VM are program code, not a Lean proof.
