# space_gap_verify: adversarial check of the `space_gap` reader

Read-only on the repo. Nothing compiled, built or replayed. Paths relative to `C:\Users\yezhu\Documents\FormalRV`.
Paper = `Library/2603.28627/source/main.tex`. `te/` = `compiler/_scratch/cainxu-sys-20260926/te/`.
I re-ran the reader's `space_gap_check.py` (all printed numbers reproduce) and re-read every cited paper line and
repo file. A skeleton of `qclaInitG.sysprog` that I extracted is in `space_gap_verify_skel.txt`.

## Verdict summary

| id | verdict | one-line reason |
|---|---|---|
| SG-01 | CONFIRMED | all four totals reproduce from main.tex:462-483, 602-622 |
| SG-02 | CORRECTED | fact right, attribution wrong: the paper itself says RSA-2048 needs 11,000-14,000 (main.tex:164) |
| SG-03 | CONFIRMED | arithmetic and quote right; it is a disclosed assumption, the +28 % is a counterfactual |
| SG-04 | CONFIRMED | all four quotes present and in context |
| SG-05 | CORRECTED | 105,408 reproduces; but "operation zone costs zero at gamma<=2" contradicts the paper's own -4k/+28k range |
| SG-06 | CORRECTED | quotes right; the x14.7 is against an older kernel (462.3 s), not the current 186.9 s artifact |
| SG-07 | CORRECTED | identity exact, but the factor 2 on check ancillas is the VM's loop envelope, not a real overlap; the lookup figure is from a depth-4 replay of a different kernel |
| SG-08 | CONFIRMED | 15,834 per CCZ in machine and listing; paper 15,660 for all P (model at r = 30 %) |
| SG-09 | CORRECTED | double booking is real; the 26.6 M is twice the listing's true concurrency (13.3 M); the refusal is not shown for this kernel |
| SG-10 | CORRECTED | count-only confirmed; "validating VM refuses the same loops" is a 09-27 result on other listings; ratios use the envelope |
| SG-11 | CONFIRMED | rounding rule and per-qubit requests verified; the figures also carry the x2 envelope; routing 1.44x depends on the 1 us placeholder |
| SG-12 | CORRECTED | no compiled run at any P other than 1,160 exists (85 of 85 machines have factories 1160); slope uses the envelope; time figure is from a different model |
| SG-13 | CONFIRMED | ctrlWire 18609, 23 blocks; Draper 4,073 re-derived from the source |
| SG-14 | CONFIRMED | machine and listing agree; the paper quote is at line 763, not 762 |
| SG-15 | CONFIRMED | no reaction/decoder budget in the paper (grep); 6,983 and 9.88e9 as in vm.json and README |

## The main correction: 72,582,860 is an envelope, not the listing's concurrency

Evidence (COMPILED text + VM source, no run):

- `CainXu2026Kernel.sysprog/qclaInitG.sysprog` lines 13-14, 658-660: the merge loop is
  `for 0 <= rv_s < 24 every 1090000 ns`; its body requests 91 at +312,000 ns, calls `surfaceRound` and
  `surfaceRoundLogicalAncilla` at +642,000 ns, and releases the 91 at +1,652,000 ns.
- `surfaceRound.sysprog` header: `spans 1010000 ns`. It requests all 3,822 ancillas at 0 and releases them between
  710,000 and 1,010,000 ns. So round k's check ancillas are gone at +1,652,000 ns; round k+1 calls `surfaceRound`
  at +1,732,000 ns. **Check ancillas of consecutive rounds never coexist.** Only the 91 cat qubits overlap
  (from +1,402,000 to +1,652,000 ns), when at most 6,006 of the 7,644 check ancillas are still held.
- VM source `compiler/_scratch/vm_bigint/v45mem/resource_vm.ml:2801-2807, 2816`:
  `overlap = ceil(width/period)` (capped by the trip count), `peak = ... + overlap * child.peak`,
  `services = overlap * child.services`. With width 1.34 ms and period 1.09 ms, overlap = 2, so the VM charges
  2 x (91 + 3,822 + 3,822) per merge. The JSON key is literally `peak_qubits_upper_bound`.

True concurrency of the printed schedule (MODEL on COMPILED text):

| | VM envelope | listing's real maximum |
|---|---|---|
| per merge | 2 x 7,735 = 15,470 | 7,735 |
| per Toffoli | 62,391 | 15,834 + 3 x (7,735 + 49) = 39,186 |
| program, 23 blocks | 72,582,860 | 209,300 + 1,160 x 39,186 = 45,665,060 |
| x 102k | 712 | 448 |
| CCZ outputs | 25.3 % | 40.2 % |
| magic-block rounds | 36.6 % | 29.1 % (13.3 M) |
| per-trip data-block rounds | 36.6 % | 29.1 % (13.3 M) |
| cat/helpers | 1.1 % | 1.1 % |
| data + idle ancillas | 0.29 % | 0.46 % |

The reader printed 45,665,060 as "no round overlap", presented as what a different machine timing would give. It
is the present listing's demand. The reader's sentence "Round period 1.09 ms < 1.34 ms occupancy, so two
consecutive rounds overlap" is true of the loop body's hull only. The same x2 sits in `max_parallel_gates`,
`classical_data_bandwidth` and `ancilla_bandwidth` (the "12 x" in the reader's identities is 3 merges x 2
gadgets x 2 overlap). Decoders (6 per Toffoli) are not doubled.

The identity itself is robust: it also holds for `pbc/vm/diag/w4_pk20_m1234.json`
(17 x 9,100 + 1,160 x 62,391 = 72,528,260) and `pk19_m12` (13 blocks, 72,491,860).

The fix-up phase of the same trip (lines 1976-5989, period 1.52 ms equal to the body width, overlap 1) needs
15,834 + 147 + 147 + 3 x (136 + 3,822) = 28,002 per Toffoli, below the merge phase.

## Other corrections, with evidence

**SG-02.** `main.tex:164`: "For the RSA-2048 factoring problem, constructions using 11,000 to 14,000 qubits yield
runtimes roughly two orders of magnitude longer". The paper states it in the main text; the abstract's "as few
as 10,000" refers to "cryptographically relevant scales" (ECC-256). 1,399 is the "Qubits" column of
`Library/2505.15917/source/assets/gen/logical-cost-table.tex:10` (header checked). Owner should be NONE.

**SG-05.** 105,408 / 105,408 / 122,228 reproduce. The paper's 98k / 102k / 130k imply that gamma = 2 costs about
4k more than gamma = 1, so in the paper's own figures the operation zone is fully absorbed by freed factory atoms
only at gamma = 1. "Costs zero atoms at gamma <= 2" is a property of the reader's reading, not of the paper.
Cross-check I added, same reading at P = 100 (r = 20 %, 50 surface codes): base 57,505 + 3,500 + 3,650 = 64,655
(paper lower bound 64k: agrees), freed 5,050 (paper-implied 5k: agrees), but the paper-implied operation unit is
about 4k per gamma against 6P/r = 3,000. At P = 1,160 it is 28k against 23,200. So in both cases the unit is
1.2-1.35x the stated gamma x 6P/r, which suggests the zone is counted with check ancillas; and only the P = 1,160
base (98k against 105.4k) is unexplained. Still OPEN.

**SG-06.** `te/GAP_LEDGER.md:161`: "per lookup-addition | 462.3 s | 6,792 s (x14.7)". The 462.3 s is `g33_b`, a
pre-PBC kernel (09-27). No H4-withheld compile of the current kernel (`pk20_m1234`, 186.9 s) exists, so x14.7
cannot be quoted against 186.9 s (6,792/186.9 would be 36x, and that mixes two compilers).

**SG-07 (lookup figure).** `pbc/vm/diag/measure19_pk19_m12.json`: `runtime_upper_bound_ns` 19,593,850,276 and
`magic |CCZ>` 20,735. The full `pk19_m12` is 263.4 s and 21,743 CCZ; 21,743 - 20,735 = 1,008 = 2^10 - 2^4. So the
per-gadget table is a depth-4 replay (`diag/w4.inputs`) of the kernel without M3/M4. The reader put its
167,021 beside "162.6 s of 186.9 s", which is the depth-10 M1-M4 kernel. No per-gadget measurement of
`pk20_m1234` exists (`diag/prof_pk20_m1234.txt` is a walk profile only). An earlier M1-M4 build
(`diag/measure_pk18_m1234.txt`) showed the lookup at 1,542,771 qubits with 8 factories. The lookup-phase
footprint of the shipped artifact is UNVERIFIED. That the program peak sits in the adder layer is still
supported by the exact identity.

**SG-09 / SG-10 (refusal).** `te/VM_STATUS.md` is dated 2026-09-27 and reports `LOOP_BORROW_OVERLAP` for
`vmt/cw_*.sysprog` (the `copyWindowTo` gadget alone, compilers cx23-cx25, VM v42). Every JSON under
`compiler/_scratch/pbc/vm` is `LOCATION_COUNT_ONLY` or `ERROR`; there is no validating replay of `pk20_m1234`.
The refusal is expected by design, but it is not an observed result for this artifact.

**SG-12.** All 85 `te/sw/*/cx.machine` files declare `factories: 1160`. The batch width 1,160 is printed into
the listing (`(n + 1159)/1160`). peak(P) is an extrapolation with no compiled or VM point other than P = 1,160.
De-enveloped it is 209,300 + 39,186 P (P = 1: 248,486; P = 100: 4.13 M). The 5.9x at P = 100 comes from
`te/sensitivity_model.out`, a model whose baseline is 47.4 s (2.85x), not the compiled 186.9 s (11.2x); that
same model states its own space demand as "~1.1e+05 atoms".

**Line references.** "uniformly distributed among three factory code blocks" is at main.tex:509 (reader: 505,
which is `\end{figure}`). "8 x 15 n_batch" is at main.tex:763 (reader: 762). Both quotes are correct.

## Confirmed details worth keeping

- SG-03: `surfaceRound` has 1,911 H gates (one basis is 1,911 ancillas; the paper's formula gives 1,899) and
  measures the two halves at 310-450 us and 470-610 us while holding all 3,822 from t = 0. With a 400 us
  measurement the two halves overlap, so one set cannot be reused inside our 1.01 ms round.
- SG-13: Draper `Library/quant-ph.0406142/source/log-adder.tex:652`: in-place (mod 2^n) needs
  2n - 2 - w(n-1) - floor(log(n-1)) = 4,073 at n = 2,048; out-of-place (line 461) needs 2,036. The paper's
  "n - 2 log(n)" = 2,026 matches neither exactly, and the paper quotes the in-place depth "4 log(n)"
  (main.tex:228, 760) beside an out-of-place-sized ancilla count. This strengthens the AUTHOR share.
- SG-14: `request_magic` holds 16,091 per trip (output + 257 workspace) during the 240 ms production wait, then
  releases 257 (line 7). The CCZ output blocks are requested at t = 0, before production.
- SG-15: per merge there are two decode jobs, one on the 183,456-bit syndrome band and one on a 48-bit record
  band; "24 rounds of 7,644 bits" applies to three of the six.

## Missed by the reader

1. The envelope (above): the headline 72.6 M / 712x is a VM upper bound; the listing's own concurrency is
   45.7 M / 448x.
2. `CainXu2026.vm.json` contradicts itself: `scope` says "Checks machine capacities and program upper
   budgets" while `location.mode` says "capacity and budget checks skipped".
3. Time-averaged occupancy: `qubit_ns_all` / runtime = 155,955,684,172,934,172 / 186,888,087,444 = 834,487
   qubits (8.2x of 102k). The peak lasts for the adder's layers only; the spacetime volume is a fairer
   single number than the peak. (The script computes it; the notes do not report it.)
4. The stand-in code. R1 ran with `--code LP24 --distance 24` (`Resource/System/README.md`). The paper's
   time-efficient architecture has no LP24: it uses unpublished 20-30 % codes at d = 20 with no memory zone.
   Every per-block number (5,278, 3,822, 24 rounds) is LP24's. The 10 M3 patch blocks hold one logical each:
   52,780 data atoms for 10 logical qubits.
5. Provenance: the stages come from the scratch fork `compiler/_scratch/pbc/tree`, not the canonical compiler,
   and cover one lookup-addition, not the program (README). No peak exists for the full program, whose audited
   layout is 57,625 wires (39 LP24 blocks) per `te/space_ledger.out`; 18,610 already assumes two layout fixes.
6. No machine-spec sensitivity of space was ever compiled: the only varied dimension with VM data is lookup
   depth (w4, w6, full), which moves the peak by 0.07 %.
