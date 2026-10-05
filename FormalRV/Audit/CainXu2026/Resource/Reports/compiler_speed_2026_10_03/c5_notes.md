# C5 allocation check: performance notes (read-only study, 2026-10-03)

Files: compiler/lib/sysc_keep.ml (C5 = lines 698-969), sysc_prove.ml, sysc_lin.ml, sysc.ml:283-294.
Log: FormalRV/Audit/CainXu2026/Resource/System/Full/staged_compile_f.stderr.log (288 KB).

## What the profile proves
- C5 total 6,946.94 s (log line 270). Runs b/c/e: 4,638 / 5,238 / 5,910 s.
- The log has NO per-unit C5 timing and no prover counters. Everything about which unit or
  which attempt dominates is inference from code. First thing to add: P0 (counters).
- 239 open items in run F: unaryQROMSegCoh 180 (176 are "ending at ... not proved inside the
  declared width", 2 pairs), cxIQFTRead 30 (27 pairs, 2 trips), qclaPLevel 12 pairs,
  powerProduct 3, qclaCLevel 2, six qcla*Rounds trips, cxIQFT 2, powerProductRelease 1.
- No "block of N allocations is not in increasing order" line: every block has <= 600 items.
- Trip items show the extent sizes after a fallback block: powerProduct 411 end candidates,
  powerProductRelease 115, cxIQFTRead 55.

## Structure (code reading)
- Seq block (917-948): chain in program order only if EVERY item is "sure" (presence Lit 1).
  One inner loop or dispatch in the block makes it non-sure -> all n(n-1)/2 pairs, each
  `before a b || before b a`; result extent = join of ALL items (n starts, n ends).
- Allocation statements per .qec member (alloc + extract + magic lines): qclaPLevel/GLevel/CLevel
  308 each, unaryQROMSegCoh 304, powerProduct 196, cuccaroMAJ/UMA 182, qclaInitG 154,
  powerProductRelease 66; all others <= 24. powerProduct shows 411 ends, so n is about 2x the
  .qec count. Pairs per big unit: 45k-180k; total over the program roughly 0.4-1.0 M.
- le (788-842) = 4 attempts: (1) Sysc_lin.geq, Sysc_prove.geq, equal; (2) strong (off in F);
  (3) presence arguments as facts, context rebuilt; (4) presences bounded 1/0.
- Sysc_prove.prove (368-411): depth 8, both cases of each split, each case gets a context with
  an EMPTY memo (extend, line 70), so the goal's polynomials are rebuilt from scratch and every
  Sub node calls ge0 up to twice (242-243), each a Farkas LP (134, sysc_lin.ml:110-167).
- No memo of ge0 or Farkas results in Sysc_prove (Sysc_lin.farkas_memo serves provable_ge only).

## Cost model for a failing goal (inference)
A goal with 3 distinct presences has ~12 undecided monus atoms -> the depth-8 tree is
exhausted: up to 511 nodes x (~40 Sub nodes x 2 LPs) = ~40k exact-rational LPs per attempt,
up to 3 attempts. At 0.2-1 ms per LP: 10-100 s per failing `le`. 133 of the 176 frame items of
unaryQROMSegCoh are of this kind -> 1,300-13,000 s. This is consistent with 6,947 s but not
measured.

## Proposals (see structured output for details)
P0 counters; P1 ge0 negative-monomial prefilter; P2 ge0 memo keyed by interned context chain;
P3 skip the duplicate third attempt; P4 sampling refutation before the search;
P5 chain shortcut for pairs decided by Sysc_lin.geq; P6 dedup/join with precomputed keys;
P7 Farkas tableau without artificial columns and with a kept reduced-cost row;
P8 per-unit persistent C5 result cache; P9 cheap attempt first (order dependence caveat);
P10 transitive chain as a new proof rule (not byte-identical; owner decision).

## Measurements still needed
- per-unit C5 wall time; count of le calls by outcome and by winning attempt; splits; LP count
  and LP time; time in dedup/join. All from P0, on SYSC_C5_UNITS=unaryQROMSegCoh first.
