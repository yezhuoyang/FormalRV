# Cain–Xu: machine-parameter sensitivity (2026-10-14 to 2026-10-22)

One input of the baseline machine was changed at a time, every setting was compiled from the one-zone
`.qec` (md5 `7c6f8b0a`: the installed stage with `cuccaroUMA` as it was before `S-CCX-OPEN`; to rebuild it,
copy the stage folder `CainXu2026.qec/`, replace its member `cuccaroUMA.qec` by
`git show 55b84d33^:FormalRV/Audit/CainXu2026/CainXu2026.qec/cuccaroUMA.qec` and join the folder with
`scripts/program_sources.py join`) with the staged compiler of `7d81cf63` and the 24 options
of the System verdict, and every listing
was judged by the resource VM in full validation (`--validate-resources`) by the program's 18 pieces, as the
System verdict is judged ([`../../System/README.md`](../../System/README.md)). The study covers 15 inputs and
93 settings, four to twelve per input.

**76 settings are full VM resource validations, 16 are compiler refusals and 1 is a VM refusal.** No setting
needed a capacity reserve (`<service>-headroom`). The data file `cx_sensitivity_2026_10_22.json` has the
Gidney 2025 study's format; the scripts are in [`../../Tools/Sensitivity/`](../../Tools/Sensitivity/README.md).

## Baseline

The paper states few machine inputs, so the baseline machine is counterfactual: its capacities lie just above
the demand of the System verdict of 2026-10-15 (listing `04a55745`, compiled from the study's stage), and its
timings are those of that verdict's machine
([`baseline.machine`](baseline.machine), md5 `8ad92c75`; [`baseline.sysspec`](baseline.sysspec), md5 `5cf6b697`,
is the committed system spec, `f92f628c`, with this machine's capacities as its service ceilings and the
runtime limits of `cxModExp` and of the program raised a hundredfold, to 10^22 and 1.01·10^22 ns, so that the
slower settings fit).

| Input | Value | Input | Value |
|---|---:|---|---:|
| qubits | 401,000 | single-qubit gate | 10,000 ns |
| concurrent gates | 148,000 | two-qubit gate | 20,000 ns |
| factories | 1 | measurement | 400,000 ns |
| decoders | 58 | reset | 100,000 ns |
| classical data bandwidth | 173,000 bits/µs | routing latency | 1,000 ns |
| qubit-routing bandwidth | 27,300 qubits/µs | decoder latency | 1,000,000 ns |
| ancilla bandwidth | 172,000 qubits/µs | magic-state latency, Pauli-frame update | 1,000 ns each |

Compiled for this machine (listing md5 `2218f669`, 881 s, 11.1 GB) and judged by pieces, the program is
`RESOURCE_VALIDATED` with the runtime of that verdict, 80,178,156,213,617,264,000 ns (2,541 years), and
400,371 peak qubits. Its reservations leave 163 gates, 593 bits/µs of classical bandwidth, 3 ancilla
qubits/µs and no routing bandwidth or decoder to spare. The paper point is the committed one of 2026-10-14
(md5 `f1a29c56` without carriage returns).

## Findings

- **Primitive timing.** The bound is nearly affine in each duration: 90.3% of it scales with the two-qubit gate
  (0.25×: −67.7%, 10×: +813.3%), 5.1% with measurement (0.25×: −3.8%, 10×: +46.1%), about 1% with reset
  (0.5×: −0.48%, 10×: +8.7%) and 0.16% with the single-qubit gate. One logical operation measures its joint
  operator by one controlled gate after another (a logical CNOT: 1,670 sites in each of 24 rounds). A 25-µs
  reset is refused by the compiler: its ancilla load, 19,127 qubits/µs, exceeds the 19,120 that maintenance
  leaves. Decoder latency, routing latency, the Pauli-frame update and the magic-state latency field move the
  bound by at most 0.025% between 0.8 and 1.25 times.
- **Capacity edges.** The background maintenance of the 40 LP24 data blocks reserves 131,040 gates, 40
  decoders and 152,880 bits/µs (and qubits/µs) of classical and ancilla bandwidth: 3,276 and 3,822 per block.
  The compiler refuses 0.95 times the gate slots (9,829 needed beside maintenance, 9,560 left), 0.95 times the
  ancilla bandwidth (11,468 against 10,520) and 0.985 times the classical bandwidth (19,110 against 17,525);
  each `|Y+>` request holds a maintained patch. At 0.9 times these capacities less than one patch fits beside
  maintenance, and at 0.8 times maintenance alone exceeds them. The data register and the measure qubits of
  the maintained blocks occupy 364,000 qubits before any ancilla, so 0.9 and 0.8 times the qubits are refused.
- **The one VM refusal.** At 0.95 times the qubits (380,950) the compiler emits a schedule (listing `2f302aa3`),
  and the VM bounds the peak of the program's third statement (`hadamards`, three |Y+> trips in flight) at
  381,355 qubits: `CAPACITY_NOT_ADMITTED`. The cause was a compiler fault (finding F84 of
  `docs/design/QEC_TO_SYS_PASSES.md`): the program's live-ancilla budget was evaluated at the `.qec`'s witness
  only, and this stage, compiled at its paper point, has none, so the program was scheduled with no budget.
  With the budget taken at the point, the compiler refuses this machine with the VM's count: "a call of
  `hadamards` holding 17355 ancillas exceeds the live-qubit budget 16950". The data file keeps the study
  compiler's outcome.
- **Slack.** Up to twice the qubits and decoders, 1.5 times the gate slots and the ancilla bandwidth, ten
  times the classical bandwidth and five factories give the baseline bound exactly. The serial schedule holds
  one magic-state request at a time. Routing bandwidth of 0.8 and 0.9 times lengthens the bound by 0.015%,
  46 decoders by 0.0006%.

Every time is an upper bound for one attempt of the printed serial LP24 schedule, not the paper's parallel
backend and not an optimal runtime. Success probability and time to recovery are not recomputed.
