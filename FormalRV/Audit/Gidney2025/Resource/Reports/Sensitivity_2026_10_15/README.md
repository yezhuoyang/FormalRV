# Gidney 2025: machine-parameter sensitivity with the admission-controlled compiler (2026-10-15)

The machine of the listing of record was changed one input at a time, and every setting was recompiled
with the staged compiler at `815f6832` and judged by the resource VM. The study covers 23 inputs and 176
settings, with at least five recorded time bounds per input.

**Every time bound (145) is a full VM resource validation.** The VM run was `--validate-resources
--memory-tails`, with the verdict RESOURCE_VALIDATED. Each validation equals the setting's bounds-only verdict
in time and peak qubits. The other settings are 19 compiler refusals and 12 VM refusals, each with its native
message. The paper's Fig. 3 and SI Sec. D 6 (ResourceVC commit `dba2a9c`) are drawn from
`g25_sensitivity_2026_10_15.json`, the data file in this folder.

The sweep, collector, evidence packer and plotting script are in `../../Tools/Sensitivity/`.

## Baseline

The baseline is the listing of record of `../../Inputs/Counterfactual_q1054k_guard_windows/`:
- cold `.qec` `a6fb7ae5`;
- `local_q1054k.machine` (`1412e8d0`);
- `../../Inputs/Counterfactual_q1051k_ws/gadgets.sysspec` (`cb8b7d5d`);
- the instance `../../Inputs/Instance/rsa2048.inputs` (`93f5c785`);
- the 31 options of the point README.

Recompiled at `815f6832`, it is byte for byte the root `Gidney2025.sysprog`, md5 `fe52f317`. On an Apple M5
(24 GB) the compile takes 136 s and 3.7 GB. The VM, run with `--validate-resources --memory-tails`, takes 286 s
and 5.4 GB and gives:
- RESOURCE_VALIDATED, 574,585,943,241,604 ns = 6.650 d;
- 1,053,667 peak qubits on 1,054,000;
- `record_rewritten_before_read` 0.

The bounds-only verdict gives the same nanoseconds.

**Success at the published rates.** These are the rules of `g25Caps` in
`../../../Semantic/Compilation/StochasticSuccess.lean`. The location counts below are read from the verdict's
`location` block.

| Location | Count | Rate | Λ share |
|---|---:|---:|---:|
| Hot d = 25 block-rounds | 223,760,311,447,076 | 10⁻¹⁵ | 0.2238 |
| Other allocated qubit-time, 625 × 1075 qubit-ns chunks | 3,574,902,666,536 | 10⁻¹⁵ | 0.0036 |
| Cold `[[34969,194,44]]` block-rounds | 1,658,598,599,048 | 194·10⁻¹⁵ | 0.3218 |
| CCZ + AutoCCZ states | 11,999,380 + 797,082,926 | 10⁻¹² | 0.0008 |
| \|T⟩ states | 10,101 | 10⁻⁷ | 0.0010 |
| \|Y+⟩ requests | 776,748,187 | 25·10⁻¹⁵ | 0.00002 |

The other-qubit-time chunk count is ⌈(qubit_ns_all − 625·block_ns@Surface − 34969·block_ns@Yoked) / (625·1075)⌉.
The same rule applied to the 10.60-day `reset_read` verdict reproduces 5,539,302,507,436 chunks and Λ = 0.87639.

The results:
- Λ = 0.5509 ≤ 0.5510.
- Success ≥ e^(−0.5510)·0.1249999 = 0.0720 per useful pair, so at most 13.9 runs per pair.
- For the paper's nine pairs: at most 125 runs, which is 831 d. Against the paper's 4.96 d that is 168×.

These figures, and every setting's `success` in the data file, come from the collector's Python rule at
`815f6832`. That rule is retired: `collect.py` now calls the OCaml evaluator
`compiler/analysis/system_sensitivity/shot_count.ml` (`export_hierarchy.exe --listing-attempts
FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025`, which names the same cold QEC program and inputs).
On the baseline verdict of the same listing (`../../Inputs/Counterfactual_q1054k_guard_windows/
vm_local_q1054k_c814a79d_memory_tails.json`) the evaluator differs from the table above in two rows:
- the cold blocks also have 373,222,007 outer rounds (1,658,971,821,055 in all), Λ +0.00007;
- the listing walks the certified synthesis words, whose π/8 items equal the declared `tSynth[d]`, so it
  requests 2,849 |T⟩ states; the VM's 10,101 bounds each word by its length. Λ −0.00073.

It gives Λ = 0.55029, success ≥ 0.07210 per useful pair, at most 13.87 runs per pair and 830 d for nine pairs.
`../../../Semantic/Compilation/StochasticSuccess.lean` states these counts: `g25_budget` proves Λ ≤ 0.5503 and
`g25_value` proves 72/1000 ≤ exp(−0.5503)·s for s ≥ 0.1249999. The other settings were not re-evaluated,
because their verdicts are in the local evidence bundle below, not in this tree.

## Method

Each setting changes one input of `local_q1054k.machine` and recompiles the fixed cold `.qec` with the 31
options. The environment is `FORMALRV_HEAP_BUDGET_MB=1600 OCAMLRUNPARAM=s=8M,o=60 SYSC_PROFILE=1
SYSC_CLEAN_MEMO=1`. The settings follow two rules:
- **Service ceilings follow the machine.** The six authored service ceilings of `gadgets.sysspec` (`gates`,
  `factories`, `decoders`, `classical_data_bandwidth`, `qubit_routing_bandwidth`, `ancilla_bandwidth`) equal
  the tested machine capacity, as in the 2026-10-13 screen. Program qubit and time budgets stay as authored.
- **Consistent pairs.** The compiler plans decoding with `decoder_latency_model` F(n) (`sysc_machine.ml:95`).
  The VM's maintenance-decode check uses `decoder_latency_ns + ⌈1000·bits/decoder_bandwidth⌉`
  (`resource_vm.ml:4941`). The two agree only while F(n) = latency + 1000·n/bandwidth. Three axes therefore
  move inputs together:
  - per-decoder bandwidth with F's denominator;
  - decoder latency with F's constant;
  - `magic_state_latency_ns` with the `latency` of `spec factory_ccz` and `spec factory_autoccz`.

  The five single-field axes stay as diagnostics. They are refused where the VM's rule is the stricter and
  flat elsewhere. A cross-check confirms that F drives the schedule: F's slope at 1,250 and bandwidth 500 give
  the same bound within 0.006%.

The verdicts follow two rules:
- **Two VM passes.** Every listing is judged bounds-only first, then fully validated if it has a bound. Both
  passes use `OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000
  FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`.
- **Headroom loop.** This follows the workflow of `f4926a7f`. When the VM refuses with `CAPACITY_NOT_ADMITTED`
  on a service that has a `<service>-headroom` option, the excess is held back, and the same machine is
  recompiled, up to three times. Five settings were admitted this way, and each records its headroom and
  first listing:
  - classical bandwidth 830,044 (21,744 held back);
  - classical bandwidth 806,988 (20,354);
  - gate slots 322,795 (6,038);
  - consistent per-decoder bandwidth 500 (24 decoders);
  - F's slope 1,250 (24 decoders).

## Results

Changes are relative to 6.650 d. The ≈0.9× and ≈1.1× columns are the nominal endpoints; integer inputs keep
their rounding. The bounds column includes the baseline.

| Input | Baseline | ≈0.9× | ≈1.1× | Range over tested settings | Bounds | Refused |
|---|---:|---|---|---|---:|---:|
| Physical qubits | 1,054,000 | refused | 1,159,400: −4.64% | −4.7% (1,317,500) to +9.6% (1,043,460) | 9 | 4 |
| Parallel gate slots | 461,136 | 0.00% | 0.00% | 0 to +17.2% (322,795) | 7 | 2 |
| Factories | 6 | 5: +7.76% | 7: 0.00% | −3.9% (12) to +10.3% (2) | 9 | 0 |
| Decoder workers | 1,550 | +0.06% | −0.03% | −0.1% to +7.5% (1,085) | 8 | 1 |
| Classical bandwidth (bits/µs) | 922,272 | +18.21% | −0.38% | −0.54% (≥1.25×) to +31.6% (806,988) | 9 | 1 |
| Routing bandwidth (qubits/µs) | 121,680 | −0.11% | +0.08% | −0.1% to +0.2% | 9 | 0 |
| Ancilla bandwidth (qubits/µs) | 1,844,544 | 0.00% | 0.00% | flat | 6 | 2 |
| One-qubit gate (ns) | 25 | 23: −0.08% | 28: +0.12% | −2.0% (15) to +0.4% (35) | 7 | 0 |
| Two-qubit gate (ns) | 50 | −4.39% | +1.15% | −7.5% (30) to +11.3% (70) | 7 | 0 |
| Measurement (ns) | 550 | refused | +0.76% | −2.7% (525) to +8.0% (750) | 6 | 3 |
| Reset (ns) | 250 | −2.57% | −0.60% | −3.5% (200) to +2.3% (350) | 6 | 1 |
| Routing latency (ns) | 100 | −0.84% | refused | −3.8% (50) to +7.5% (200) | 7 | 1 |
| Frame update (ns) | 40 | +0.11% | −0.08% | −0.3% (60) to +1.3% (20) | 7 | 0 |
| Decoder window (rounds) | 10 | −0.63% | +0.63% | −0.6% (9) to +3.9% (8) | 9 | 0 |
| Per-decoder bandwidth, consistent | 624 | +0.71% | −0.59% | −3.2% (1,248) to +36.8% (500) | 11 | 1 |
| Decoder latency, consistent (ns) | 10,000 | −0.96% | +0.96% | −7.7% (2,000) to +17.2% (20,000) | 9 | 0 |
| CCZ factory latency, consistent (ns) | 150,000 | −1.25% | +1.25% | −5.8% (75,000) to +12.5% (300,000) | 9 | 0 |
| Decoder bandwidth field only | 624 | refused | 0.00% | flat | 5 | 3 |
| Decoder latency scalar only | 10,000 | 0.00% | refused | flat | 6 | 3 |
| F constant only | 10,000 | −0.96% | +0.96% | −1.9% to +11.0% (15,000) | 6 | 1 |
| F slope only | 1,000 | refused | +0.64% | −1.2% (800) to +36.8% (1,250) | 5 | 2 |
| Magic hold window only (ns) | 150,000 | refused | +1.25% | 0 to +12.5% (300,000) | 6 | 3 |
| Classical memory (ref. peak 945,390,764,857,915 bits) | undeclared | refused | 0.00% | refused at ≤0.99×, 0.00% at ≥1.01× | 5 | 3 |

**What the data show.**
- **Classical bandwidth.** −10% gives 7.86 d (+18.2%) and −12.5% gives 8.75 d (+31.6%); −15% is refused.
  Background maintenance (`reserve-maintenance`) holds 747,352 of 922,272 bits/µs. The gate body of
  `cxCascade` is unchanged across settings, but its loop pitch grows from 15,353 ns to 19,740, 46,058 and
  69,087 ns at 0.95×, 0.9× and 0.875×.
- **Coupling with recovery.** At −10% bandwidth the success bound falls to 0.0653 (Python rule, VM |T⟩
  counts). Nine pairs then take 1,084 d against 831 d, so recovery time grows by 30% where the attempt grows
  by 18%.
- **Maintenance floors refuse the low ends.** Maintenance alone reserves:
  - 294,322 gate slots;
  - 1,005 decoders;
  - 1,267,148 ancilla qubits/µs;
  - more than the classical bandwidth at measurement ≤495 ns: 1,066,512 against 922,272 bits/µs at 495 ns,
    and similarly at 450 and 400 ns;
  - more than the ancilla bandwidth at a 150-ns reset: 2,084,131 against 1,844,544.
- **Qubits.** The floor is 504,158 data plus 502,385 measure qubits. One cold maintenance call also holds
  28,767 ancillas, so every capacity up to 1,036,000 is refused.
- **Knees and non-monotone responses.** The bound can jump near a capacity edge rather than degrade smoothly:
  - per-decoder bandwidth 545 → 530 → 500 gives +0.9% → +18.8% → +36.8%;
  - decoder latency 11 → 12 µs gives +1.0% → +7.5%;
  - 1,043,460 qubits is slower than 1,040,000;
  - a decoder window of 9 rounds is faster than 10, and 8 is slower than both;
  - a slower frame update gives a slightly faster run.
- **A compiler weakness.** At routing latency 110 ns, admission control planned four times and still refused
  the setting, because the C6 excess of 14 bits/µs (194,996 against 194,982) did not move. Both 100 and 125 ns
  compile.

## Reproduce

Build from the repository root at `815f6832`:
1. `dune build --release` of `compiler/bin/qec_sys_staged.exe` and `ftq_vm/ocaml/resource_vm.exe`, with
   OCaml 5.3 and Zarith.
2. `lake build nexpr_canon`. The compiler runs `.lake/build/bin/nexpr_canon`, which imports only
   `FormalRV/Core/Symbolic/{NExpr,Poly}`, so a Mathlib-free Lake project of those three files suffices.

Then run the sweep with Python ≥ 3.10:

    T=FormalRV/Audit/Gidney2025/Resource/Tools/Sensitivity
    python $T/sweep.py prepare          # cold .qec into compiler/_scratch/g25-sensitivity (a6fb7ae5)
    python $T/sweep.py baseline         # listing fe52f317, both verdicts
    python $T/sweep.py run --workers 3 --mode bounds
    python $T/sweep.py headroom
    python $T/sweep.py validate --workers 2
    python $T/collect.py data.json      # from the commit whose executables ran the sweep
    python $T/plot_sensitivity.py data.json OUT_DIR   # needs matplotlib

A setting takes about 2–4 minutes to compile (3.7 GB) and 77 s bounds-only (0.5 GB). Full validation takes
about 4–5 minutes (5.8 GB). On a 24 GB machine, run at most three of these at once. Beyond that, macOS
compresses memory, and the compiler's heap-budget collections slow from seconds to many minutes.

`plot_sensitivity.py` with no arguments draws this folder's data into
`compiler/_scratch/g25-sensitivity/figures`. Its two tables are byte-identical to the paper's.

**Not in the tree.** These stay local and are regenerated by the commands above:
- the generated listings (about 26 MB each); every record names its md5;
- the per-setting machine files, logs and verdict JSONs. They are packed in a local evidence bundle by
  `build_evidence.py`: 1,893 files, SHA-256 `86c90fbb6c72ced83c87cc1d18ca378848c4cef5b61498a3eeec59a8f9815825`,
  with the standalone Lean file under `lean/`.

The sweep has not been re-run at commits after `815f6832`. In particular, `5d5a84ae` changes K6.
