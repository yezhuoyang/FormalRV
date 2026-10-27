# Logical noise by spacetime location

**Status (2026-10-04): what the artifacts print.** Every `.qppm` row now states the located sum:
`within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)` and outcome bounds relaxed by
`pL * N_L + pT * N_T + pI * N_I` (gadget rows with their own counts `NL_g`, `NT_g`). It is proved
in `FormalRV/Descent/Passes/{LocatedNoise,LocatedIdeal,LocatedAdmit}.lean` and, per paper, in
`Semantic/Compilation/PrintedSpec.lean` (program row) and `Semantic/Compilation/GadgetRows/` (every
gadget row, conditional on its source row); see `PROG_TO_QPPM_PASSES.md`, "Logical errors on every
row". The per-instruction product term of §1 is no longer printed. `N_I` (idle locations) is the
schedule's quantity, as §3 says.

Status: proposal with the mathematics proved (2026-09-29). Owner direction: the bound must be
mathematically correct. It must not rest on a paper's accounting, and it must be non-vacuous at
realistic rates.

## 1. Why the current bound is vacuous

`Descent/Passes/LogicalNoise.lean` (`NoisyAs.close`) charges every PPM instruction a rate `p`.
That rate bounds the error of the whole machine while the instruction runs:
`‖(Φ̃ − Φ)(ρ)‖₁ ≤ p·tr ρ` for every state `ρ` of the machine. The charges then compose as
`(1 + pL)^N_L (1 + pT)^N_T − 1`.

- **Sound but vacuous.** The theorem is correct. But `N_L` is the number of PPM instructions
  (9.8·10¹² for GE2021), and each one is charged for every qubit of the machine. An idle qubit is
  therefore charged once per instruction instead of once per unit of time.
- **Physically, instructions run in parallel.** GE2021's schedule runs about 550 instructions per
  code cycle.
- **At GE2021's own hardware rates** (per patch-cycle error `10⁻¹⁵`, 12,276 patches, `d = 27`),
  one instruction's whole-machine error is about `3·10⁻¹⁰`. That gives `pL·N_L ≈ 3,200` and
  `L = e^3907 − 1`.
- **The `.qppm` layer lowers a Toffoli to 7 `|T⟩` states**, while the schedule consumes one `|CCZ⟩`.
  So the magic-state count and its rate are both at the wrong granularity.
- **The product form is a second, smaller issue.** It was used because an ideal leaf was not known
  to be trace non-increasing. A well-formed program's ideal channel is one (`chan_c_eval`), so the
  errors add.

The PPM layer has no time, so it cannot charge idle qubits once per round. The noise term belongs
to the scheduled layer.

## 2. The model

A **location** is one of:

- one logical carrier (a code block: a surface-code patch, an LP block, a factory block) for one
  QEC round, whether idle or inside a surgery merge;
- one logical measurement (its outcome can be wrong: timelike failure);
- one consumed magic state.

**Assumptions.** These are explicit and are the only ones made.

- **A1 (located noise).** On the logical carriers, the physical run equals the ideal schedule with a
  channel `N_ℓ` inserted at each location `ℓ`. Every `N_ℓ` is a channel. Nothing is assumed about
  independence between locations, and nothing about the noise being stochastic: `N_ℓ` may be
  coherent, and may depend on everything before it.
- **A2 (rates).** `N_ℓ` is within `δ_ℓ` of the identity, in the whole-machine observable norm used
  throughout (`Within δ N id`). A location that fails with probability `ε` (`N = (1−ε)·id + ε·Ψ`) has
  `δ = 2ε` (`stochastic_within`).
- **A3 (ideal schedule).** The ideal steps compose to the compiled program's ideal channel. This is
  the compiler's ideal-scope correctness: the `.qppm` semantics are proved; the `.qec` and `.sysprog`
  steps are the compiler's and the VM's job.

**Theorem** (`FormalRV/Descent/Passes/Noise/LocationNoise.lean`, standard axioms):

- `chain_close`: a run of channels whose step `t` is within `δ_t` of its ideal channel is within
  `Σ δ_t` (the hybrid argument).
- `located_close`: the same with the noise inserted after ideal steps.
- `event_close_half`: for trace-preserving runs, an event's probability moves by at most half the
  bound.

So the per-run success satisfies

`Pr_noisy[success] ≥ Pr_ideal[success] − ½ Σ_ℓ δ_ℓ`, which for stochastic locations is

`Pr_noisy[success] ≥ Pr_ideal[success] − L`, with
`L = Σ_kinds V_k·ε_k + Σ_r M_r·q_r + Σ_s Q_s·μ_s`, where:

- `V_k` counts the carrier-rounds of block kind `k`: the time integral of the live maintained blocks
  of that kind, divided by the round period;
- `M_r` counts the logical measurements made with `r` rounds, and `q_r` is their outcome-error rate;
- `Q_s` counts the consumed magic states of kind `s` (`|CCZ⟩`, `|T⟩`, `|Y+⟩`), each with rate `μ_s`.

`Pr_ideal[success]` is the proved exact part minus `E` (the rotation synthesis). Each idle carrier
is charged once per round and never per instruction.

## 3. What comes from us, and what is a stated hypothesis

- **Counts (ours).** `V_k`, `M_r` and `Q_s` are read off the compiled `.sysprog` by the VM, the same
  walk that validates time and space.
  - The VM already charges every live maintained block (`spec maintenance`, `patch` allocations) and
    refuses a block that outlives its frame (`MAINTENANCE_RETAINED`).
  - The new counters integrate the live blocks over time, count measurement operations by their
    round count, and count `request_magic` by kind. They are carried in the symbolic summaries, as
    time is (v44, `DECLARED_TRIP_CLOCKS.md`).
- **Interim bound.** Until the counters exist, `V ≤ peak blocks × rounds` is sound but loose.
- **Rates (hypotheses, not taken on trust).** `ε_k`, `q_r` and `μ_s` are parameters of the machine
  specification. The result is reported:
  - as a function of the rates;
  - as the break-even rates for a target success;
  - at each paper's asserted rates, for comparison only. GE2021's `0.1·(100p)^((d+1)/2)` per patch
    and cycle is a fit; CainXu's `P_L ≈ 10⁻¹¹` per block and cycle is extrapolated; its CCZ figure is
    `≈ 10⁻¹⁰`.
  - No paper's own accounting (volume formula, runtime, Toffoli count, independence) is used.
- **Timelike failures.** A measurement with fewer rounds than the distance (CainXu's `2d/3`) is
  charged `q_r` separately. The round-based `ε_k` does not cover it.

## 4. Refinements (all sound; none needed for correctness)

- **Causal cone.** Noise on a carrier whose state can no longer reach the measured outcome costs
  nothing. For example, a register after its last use during the final readout: a channel on a
  subsystem that is then discarded does not change the marginal. The count may exclude such rounds
  once the schedule marks last uses.
- **The factor ½.** It applies only when both runs are trace-preserving (`event_close_half`).
  Otherwise use the full bound.

## 5. Integration (done 2026-09-29; owner: "close all open gaps")

- **The composition is one theorem.** `LocationNoise.success_close` (standard axioms) composes the
  located noise (`located_close`), the stochastic rate (`stochastic_within`, `chan_mix`) and the event
  bound (`event_close_half`).
  - A trace-preserving run whose steps are each followed by a location failing with probability `ε_t`
    moves any event's probability by at most `Σ ε_t`.
  - The printed `L` is exactly that sum over the schedule's locations.
- **The scheduled layer prints `L`.** `compiler/_scratch/noise_loc/location_bound.py` reads:
  - the VM's `location` report (counts over the compiled schedule);
  - a noise spec (JSON, each rate with its source; for example `cainxu_paper_rates.json`);
  - the proved exact part and `E`.

  It prints `Pr_noisy[success] ≥ exact − E − L`, each term's break-even rate, and the rates needed
  for `L ≤` a target. The rates are never built in.
- **The `.qppm` row's term `(1+pL)^N_L (1+pT)^N_T − 1` stays.** It is true and proved (another session's
  `NoisyPrinted`), and it is not removed. Reports quote the location bound, never that term, because
  it is vacuous at any realistic rate (§1).

## 5b. Implementation status (2026-09-29)

- **The VM counters are merged into the canonical VM** `ftq_vm/ocaml/resource_vm.ml` (formalrv-d5,
  2026-09-29): all three patches replayed byte-identically. Counting-only runs report status
  `LOCATION_COUNT_ONLY`. The development fork `compiler/_scratch/vm_bigint/v44loc` keeps the patch
  scripts and tests. They report:
  - the time integral of the frame's own allocations, all of them and those of at least
    `FORMALRV_VM_LOC_BLOCK` qubits, plus the data register for the whole run;
  - the maintained-block integral, for `spec maintenance` listings;
  - counts by opcode (`decode_syndrome` is one merge readout);
  - magic states by kind (`|T>`, `|CCZ>`, `|AutoCCZ>`, `|Y+>`), and `magic error ppq`: the sum, over
    the requests, of the serving factory contract's `error_rate` (parts per 10^15).
- **They compose like the instruction count:** sums over calls; maxima over exclusive alternatives;
  trip count × body for loops, plus a conservative term for storage kept across trips.
- **Validation:**
  - 645/645 corpus listings identical to the fork's base apart from the new fields;
  - hand-computed patch, call, loop and overlapping-loop tests all match.
- **`FORMALRV_VM_LOC_COUNT_ONLY=1`** skips capacity and budget refusals, which do not affect the
  counts. This reads listings whose contracts are too tight; the output is marked `count_only`.
- **`compiler/_scratch/noise_loc/location_bound.py`** turns a VM report into `V`, `M`, `Q`, `L` at
  given rates, and the break-even rates. `V` is the qubit-time of block allocations divided by
  (data qubits per block × the listing's round duration): an upper bound on carrier-rounds.
- **First real listing:** the GE2021 readout component at RSA-2048 width
  (`Audit/Resource/PaperInputs/GE2021/ResourceScale`, VM-validated).
  - `V = 2.1·10¹²` carrier-rounds (729 data qubits per block, 353.8 µs rounds in that listing's
    machine) and `M = 1.6·10⁸` measurements.
  - Break-even for `L ≤ 0.01`: `ε ≤ 4.8·10⁻¹⁵` per block-round, `q ≤ 6·10⁻¹¹` per measurement.

- **CainXu modular exponentiation** (kernel `te/sw/g33_b`, one lookup-addition with H4 granted,
  × 506,616; count-only mode because the listing's gadget contracts are too tight, bounds-only):
  - Blocks: 5,278 data qubits, 1,480 logical — exactly the paper's `lpmemlarge` code. Rounds are
    1.01 ms. The data register is 16 blocks.
  - Schedule: 2.34·10¹⁷ ns (about 2,711 days).
  - `V = 1.9·10¹³` carrier-rounds (block allocations of at least 5,278 qubits; all multi-qubit
    allocations give 1.94·10¹³). The data register alone gives `V ≥ 3.7·10¹²`.
  - `M = 8.0·10¹¹` merge readouts; `Q_CCZ = 1.10·10¹⁰`.
  - Break-even for `L ≤ 0.01` per term: `ε ≤ 5.2·10⁻¹⁶` per block-round, `q ≤ 1.3·10⁻¹⁴`,
    `μ_CCZ ≤ 9.1·10⁻¹³`.
  - At the paper's stated rates (`P_L ≈ 10⁻¹¹` per block-cycle for this very code at `p = 0.1%`;
    `p_CCZ ≈ 10⁻¹⁰`): `L ≈ 192 + 1.1`, so no positive success probability can be certified.
  - Even at the paper's own 97-day schedule (8.4·10⁹ cycles), the 16 data blocks at the paper's
    `P_L` give 1.3 expected block failures, and the CCZ states another 1.1. That is before any
    ancilla block, and before our schedule's 27.8× length.

## 6. Interim numbers (2026-09-29)

These use the coarse `V ≤ peak blocks × rounds`.

**GE2021**, latest whole-program VM run: 1.138·10¹⁵ ns and a 24.65M peak, taken before the A.2 and
paper-point switches.

| Quantity | Value |
|---|---|
| Rounds (1 µs period) | 1.14·10¹² |
| Peak blocks (≤ 24.65M / 1,457 qubits per maintained block) | 1.69·10⁴ |
| `V` | ≤ 1.9·10¹⁶ |
| `Q_CCZ` | 2.72·10⁹ |
| Break-even for `L ≤ 0.01` per term | `ε ≤ 5·10⁻¹⁹`, `μ_CCZ ≤ 3.7·10⁻¹²` |
| At the paper's asserted `ε = 10⁻¹⁵` (`d = 27`) | `V·ε ≈ 19` |
| At the paper's own schedule (12,276 × 1.8·10¹⁰ = 2.2·10¹⁴) | `V·ε ≈ 0.22`, consistent with its 17.7% |

So the method is not vacuous. The remaining shortfall comes from the schedule's length: it runs
about 63× the paper's per-run time. That gap belongs to the runtime ledger.

**CainXu:**

- `Q_CCZ ≈ 1.1·10¹⁰` (compiled Toffolis). At the paper's `μ_CCZ ≈ 10⁻¹⁰` this term alone is 1.1.
- `V` waits on the counters. The kernel schedule is 27.8× the paper's time with H4 granted.

**Build (2026-09-29 17:58).** `FormalRV/Descent/Passes/Noise/LocationNoise.lean` was built in the shared cache,
in 03's combined build: 6 accepts, 0 rejects, 0 warnings.
