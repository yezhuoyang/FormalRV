# Review of design ecc (item 3b, ECC-256)

Verdict: NEEDS_CHANGES. T0 is sound. T1 is feasible and obeys the rules, but needs the corrections below.

## Confirmed facts
- `Library/` has no 2603.28846, 1709.06648 or 1805.03662.
- `FormalRV/Audit/Babbush2026` holds only READMEs plus `Semantic/Reports`.
- `PaperClaims.lean`: the Babbush counts are at lines 464-469 (the design says 462-468).
- `main.tex` 686-747 matches the design: 25/15/549/11 τ_s, 72/19, 40/50/10, k_p-1 at l.697 versus k_p-3.
  - Recomputed: 1,005 d and 258 d. The paper reports 1.0e3 d and 264 d, from 19 rounded.
- The CainXu abstract (l.141) says P-256.
- `critic_notes.md:128` already holds the "assumed mix" finding.
- Code registry: `code.ml` has lp20 and lpproc. `code_lp.ml` says bb18 is unregistered. `FormalRV/QEC/Codes/BB18.qec/` is a stage folder.
  - `LP20BasisImport.lean` exists, so an LP20 component mirroring LP24 is feasible at about 0.5 d.
- `MULTICODE_LAYOUT.md:55` reads "automatic placement and transfer insertion remain compiler work".
- `Lookup.prog/unaryQROMCoh` and `MeasAdder.prog/gidneyAddMeasured` exist as stage folders with specs.

## Issues
1. **The language risk is mostly moot.**
   - `unaryQROMCoh` already takes `tOff` (it reads `T[tOff+base+k]`).
   - CainXu already declares `arrays T, Tbar` and relates them in requires (`cxLaAt.spec.prog:15-18`).
   - Use one array with `tOff = j*2^d`, or the existing two-array pattern. Approval item 2 becomes a parse check.
2. **Remainder chunk is missing.** 256 = 36·7+4 and 256 = 2·116+24, so the last chunk has width W_j = min(c, W-c·j).
   - The wrapper and its requires (`Tc < 2^{W_j}`) must handle it.
3. **Frame problem in the wrapper proof.**
   - `unaryQROMCoh`'s spec is not framed: it uses scalar α(k) and names only the addr, word-slice, anc and ctl registers.
   - After chunk 0, the other word slices depend on k. Chunk 1 therefore needs either:
     - a linearity and frame lemma with a k-dependent frame; or
     - a framed callee spec, which is a spec edit to Lookup and needs owner approval (cf. the Gidney framing history).
   - The 1-day estimate is optimistic; 2-4 d is more realistic.
4. **Normalization and units.**
   - τ_lookup must divide the chunked lookup's time by the counted 2^{q_a} Toffolis, not by the 37·2^16 compiled CCZs. Otherwise the result is about 15 instead of 549.
   - Report seconds per counted Toffoli, not "τ_s". Our compiled PPM round (S4: 31.6 ms serial ladder) is not the paper's τ_s of 13.33 cycles.
   - Run after item 1's S4 fix, or report both.
5. **Table contents are unspecified.** The word CNOTs depend on wordPop(T).
   - Declare the table (all-ones worst case, or seeded random) as a stated input, so the rate is reproducible.
6. **Scale.**
   - `unaryQROMSegCoh` recurses on d; it is not a `for` loop. "Symbolic trips via declared loop clocks" may not apply.
   - 37 × 65,535 Toffolis, each with I/O transfers, will likely far exceed "~1 h" per compile.
   - The VM replay may need about 30 GB (the one-at-a-time rule applies).
   - Check first whether R0, R1 and R2 keep recursion symbolic.
   - Do not prune. Report d-scaling only as a MODEL.
7. **The smallest test is mis-targeted.**
   - The multicode oracle checks transfer channels, not the lookup's semantics.
   - A Lean proof does not "refuse" a compiled listing.
   - Add a small-instance semantic check: basis-state simulation of the compiled stages for all 8 addresses against the table (for example the surgery_semantics test). A dropped-chunk mutant must fail it.
   - Add the new `ctrlAdd(4)` with ctrl 0 and 1 to the test.
8. **The oracle's guard is overstated.**
   - The README says 12 split/erase cases and 4 mutants; the 9 are `ftq_vm` methods.
   - It is "executable tests, not a formal proof".
   - `check_actual_codes.py` is fixture-specific and calls `qec_sys.exe`, not the staged R2. It guards new listings only if 3a extends it.
9. **Finding (c) is overstated.** Affine point addition does not depend on the curve coefficient a.
   - What differs is the field prime (secp256k1's special form versus P-256) and the doubling and exceptional cases.
   - Phrase it as: the cost transfer to P-256 is unproved.
10. **T2(b) probably cannot reach the title machine.**
    - Published ECC-256 circuits (Roetteler 2017 at about 2,330 logical qubits, Häner 2020, Litinski 2023) all appear to exceed lp20's 1,224 logical qubits. Verify this once they are in Library.
    - Record it as a finding: no public circuit fits the title-point machine.
11. **Effort.**
    - The controlled adder's spec and Lean proof will take more than 2-3 d. MeasAdder needed about 17 Lean files, and its layout is fixed at q[0,3n) interleaved.
    - Realistic T1: about 9-15 d after 3a.
12. **Reuse.**
    - `.prog` has `use ../X/x.prog`, but every use seen points at legacy single files. Check that `use` works with stage folders.
    - The MeasAdder and Lookup headers declare `code surface d=3`. The new stage folders must declare the small machines in their headers.
