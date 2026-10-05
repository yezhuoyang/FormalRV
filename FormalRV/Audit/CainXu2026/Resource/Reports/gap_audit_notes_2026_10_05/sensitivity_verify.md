# Adversarial verification: sensitivity dimension (CainXu2026 full listing), 2026-10-05

Read-only. No compile, VM run or lake. Listing parsed only by streaming (awk/grep line ranges).
Re-runs in `report2/sensitivity_verify_work/` (copies of linform2.py and its extracted inputs).

## What I re-derived

| Check | Result | Evidence |
|---|---|---|
| Program end 5,541,160,853,073,787,024,000 ns = 64,133,806.17 d | reproduced | re-ran `linform2.py` (copy) -> identical `total` and `end` to `sensitivity/linform_fast.json`; `linform.json` (slow route) also identical; `Full/runtime_at_paper_point.txt` |
| literal shares (60.95 / 30.23 / 5.76 / 2.21 %) | reproduced | `sensitivity_verify_work/linform2_rerun.txt` |
| counts: 531,225,378,816 / 506,616 = 2^20 unlookup items; 531,227,405,280 / 506,616 ~ 2^20 leaf items | consistent with W = 2048, w = 10 (2^21 cells/leaf slots per lookup-addition) | inputs W=2048; gadget spans `cxUnlookup`, `maskedPhaseFlips` (gadget_headers.txt) |
| CX unit 1,567,328,000 = 121 reset + 123 g1 + 195 route + 75,200 g2 + 122 meas + 1 dec + 3 frame | arithmetic OK | explain2_out.txt l.30; QCLA unit 7,030,869,000 also sums exactly (l.35) |
| op durations = machine fields | confirmed | `compiler/lib/qec_to_sys/sysc_listing.ml:83-91`, `:1381` |
| `logicalLadderZ` span 30,641,000 = route + 1,532 CZ (l.2142973); `logicalLadderX` 29,721,000 (l.3204501); `surfaceRound` 951,000 (l.2033334) | confirmed | listing lines |
| `copyWindowTo` `for i < w every 1567328000` (l.3903100) | confirmed | listing |
| QROM leaf `for j < W every 1576424000` + inner `for rv_g3 < T[..]bit every 1576424000` (l.3911161-2) | confirmed: 0-bits keep a full slot | listing |
| Unlookup row pitch 3,178,816,000 with two mutually exclusive case arms, each a 0/1-trip loop of pitch 1,589,408,000 starting @0 (l.3919947-3920667; same in the kH>kL branch l.3921385-3922105) | confirmed: half of every row pitch is idle | listing (indentation outline) |
| ladder mean/max Z 710/1532 = 0.46, X 442/1486 = 0.30 | confirmed | vectors.json `ladders` |
| `qclaPRounds` span 7030869000*((lg-1)*(n/2-1)), loop `for 1 <= s < lg every 7030869000*(n/2-1)`; `qclaPLevel` `for 1 <= r < n/2^s every 7030869000` (l.3888375-7, l.3866410) | confirmed; but Σ_{s=1..10}(⌊2086/2^s⌋-1) = **2,071**, not 2,070 (10,420/2,071 = 5.03x) | listing |
| magic slack 30.66 ms at 11 sites, 61.3 ms (synthItemZZ6), 72.5 ms (cuccaroMAJ) | reproduced (re-ran magic_slack.py); first use is the route at @30,761,000 in trip 0 of the Z-ladder loop (l.3866422) | magic_slack.py output |
| no `240000000` literal | confirmed: `grep -c` = 0 | listing |
| `1160` never a loop bound | confirmed: all 7,419 hits are qubit offsets / case labels / `factories: 1160` | grep classification |
| no 240 ms batch option in the compile | confirmed: regen log option list has none; machine `magic_state_latency_ns: 1000`; `factory`/`factory_ccz` latency 1000 ns (listing l.2, l.171-174) | `Full/final_compile_run3.regen.log`, `Full/CainXu2026.machine` |
| `spec program` runtime 4e18 ns (l.167-168); end/4e18 = 1,385x | confirmed | listing |
| paper: 1 ms cycle (main.tex:177, :226), 2d/3 rounds (:211), d=20 (:766), 102,000 qubits at P=1,160 and 20-30 % rates (:230) | confirmed | main.tex |
| sweeps, elasticities, gaps, joint scenarios, P=100 gap | arithmetic reproduces from model.py | model_out.txt |

## Corrections

1. **S1 baseline match is by construction, not a validation.** `model.py put()` rescales each literal's
   explained vector by `k = c / ex` so that every known literal equals itself at the baseline; the 2e-16
   "error" is float rounding of that identity. The independent evidence is explain2's per-literal walks.
   Those include lumped `resid` (unexplained gap) terms: powerProduct's 7,104,968,000 pitch is 46.5 % resid,
   cuccaroMAJ 3.5 %, and the unlookup row pitch is 50 % resid. The "0.005 % unexplained" excludes that
   last one, which the model assigns by assumption (second slot = one more unit); it is **30.5 % of the end**.
   So "only 0.005 % unexplained" should read "0.005 % unexplained plus 30.5 % modeled by one structural
   assumption that the listing's arms confirm (both arms ≤ 1,589,408,000; pitch 2x)".
2. **S3 thresholds are lower-bound-model thresholds.** The analyst states that the linear model is a
   lower bound under max-plus. For decoder and measure latency, off-chain items (other decodes per unit,
   929 decode sites) can join the chain once their slack is used up. No decode slack was measured
   (magic slack was), so "+10 % only at 82 ms" is an upper estimate of the threshold. The true threshold
   may be lower.
3. **S4 "66.6e9 serial CCZ/T units" counts Toffoli-unit slots, not CCZ states.** Because QCLA rounds are
   pitched at the first level's size (S7, 5x), many slots are idle and request no state. As a count of
   magic-latency exposures under the compiler's pitch rule it is fine; as a CCZ count it overstates. On owner:
   the 1 µs factory latency is our machine-file choice (`Full/README.md`: "no paper claim"), which favours
   the paper. OPEN is acceptable, but this side is OURS. The task context's "240 ms batch charged via
   compiler" is **not supported**: the analyst is right that nothing charges it.
4. **S2 wording:** the unlookup cell (`maskedPhaseFlips`, l.3919960, l.3920163, l.3920367) has **two
   Z-ladder** loops plus a 752 µs loop, not a Z and an X ladder. The figures are unaffected.
5. **S7:** 2,071, not 2,070, Toffoli slots. The ~0.5x and ~0.25x factors assume a table-bit density of
   ½. `T` and `Tbar` are `bound[...]` in the inputs, so the density is unmeasured. The bits are classical
   table data, so the saving would need a table-specialised (re-pitched) compile, not a "data-dependent
   run": the listing's own fixed pitch *is* the schedule a VM would follow.
6. **S8:** the paper counts "data qubits and one basis (X or Z) of stabilizers" (main.tex:213, :270).
   The maintenance figure of 3,822 measure qubits per block covers all LP24 checks (5,278 − 1,480 = 3,798
   ≤ 3,822), which is both bases. Under the paper's convention the 40-block figure is about
   40 × (5,278 + ~1,911) ≈ 288k, or 2.8x of 102k, not 3.6-3.9x. The data-only 2.07x and "cannot hold the
   register" stand.

## Missed

- VM refusal is confirmed by code, and it covers more than the program. `ftq_vm/ocaml/resource_vm.ml:3953` checks
  `PROGRAM_BUDGET` (finish against the spec runtime), and `:3481` checks `GADGET_BUDGET` per gadget spec. Gadget
  contracts are 4e18 ns too (69 specs), so `cosetPrepFromZero` (1.00e20, 25x), `cxIQFT` (3.82e20, 96x) and
  `cxModExp` (1,385x) also exceed theirs. The runtime contract is unchecked by C1-C6 (report l.68).
- No measured slack for decodes or measurements off the chain (see correction 2).
- The table-bit density for the 0.5x/0.25x factors is not computed (see correction 5).
- The paper's one-basis qubit convention is not applied (see correction 6).
- The gap/paper\* range quoted in the summary (65,906x to 1.41Mx) comes from the gate2q sweep only. Other sweeps
  stay inside it (minimum 154,871x at reset 5 ms), so it holds as a range over all single-field sweeps.
