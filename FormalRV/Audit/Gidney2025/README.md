# Audit · gidney-2025 — RSA-2048, <1M qubits, <1 week (arXiv:2505.15917)

**Headline:** RSA-2048 in < 1,000,000 physical qubits, in < 1 week.

The most complete RSA **arithmetic** audit: the CFS residue-arithmetic engine is verified
**axiom-clean**; the paper's own conjectures (Assumption 1/2) are stated, never asserted.
[`Verifier.lean`](Verifier.lean) `#verify_clean`-ACCEPTS the CFS chain + the resource tally.

> **⛔ Headline status (build-gated) — CORRECTED 2026-07-26.** There is **NO end-to-end correctness
> result** for this paper. `gidney25_welded_EH_end_to_end_unconditional` was WITHDRAWN and DELETED on
> 2026-07-25: its hypotheses are jointly unsatisfiable, so it was true of nothing. The contradiction
> is preserved as the gated theorem `CFS.ehWelded_hypotheses_are_inconsistent`.
>
> The withdrawal was INCOMPLETE. The identical bundle (`0 < S`, `2 ≤ N`, a fit hypothesis on
> `ehBIdeal`, and `S·(N/2^t) ≤ W`) is still carried by **seven further `#verify_clean`-gated
> theorems in the default build** — including the A2 endpoint
> `CFS.ehPhiUnit_A2_transfer_unconditional`, whose docstring calls it "THE A2 ADDITIVE ENDPOINT,
> UNCONDITIONAL". Each is proved vacuous, per site, in
> [`../../Shor/CFS/MaskVacuityCertificates.lean`](../../Shor/CFS/MaskVacuityCertificates.lean).
> Root cause: a window of width `W ≥ S·Q` was required to fit inside a state space of dimension
> `Q = N/2^t`. `#verify_clean` checks axioms and cannot see vacuity.
>
> What DOES hold: the efficient oracle FACTORS RSA-2048 while its byte-identical oracle costs the exact Toffoli
> vector, in ONE theorem (`gidney25_coherentOracle_claim2_ledger_unified`,
> [`Recovery/EHEffOracleMarginalCongr.lean`](Recovery/EHEffOracleMarginalCongr.lean)) — both re-gated in
> [`FormalRV/Audit/HEADLINES.lean`](../HEADLINES.lean). Residual assumptions: Assumption 1 (CRT coprime),
> Assumption 2 (masked period, via deviation inputs), the RNS-invertibility side-condition, and
> `EHNoWrap` — all named, none asserted. The one REMAINING structural hole (per
> [`GIDNEY25_FAITHFULNESS_GAP_MAP.md`](GIDNEY25_FAITHFULNESS_GAP_MAP.md), authoritative) is the deferred-measurement
> schedule; the per-|P|-register full Gate-IR assembly is likewise not assembled.

## Per-layer ledger  (✅ verify-clean · ➗ arithmetic · ⬜ GAP/recorded)

| Layer | File | Status |
|---|---|---|
| Hardware | [`Hardware.lean`](Hardware.lean) | recorded (1e-3, 1 µs; hot d=25, cold 430/logical) |
| System zones | [`SystemZones.lean`](SystemZones.lean) | ➗ footprint / Toffoli / window TALLIES reconcile + gap-vs-GE2021; ⬜ GAP — a tally, not a zoned schedule |
| L1 algorithm | [`L1_Algorithm.lean`](L1_Algorithm.lean) | ✅ shared N-parametric success bound |
| L2 arithmetic | [`L2_Arithmetic.lean`](L2_Arithmetic.lean) | ✅ **CFS engine axiom-clean** — exact RNS modexp, exact CRT reconstruction, bounded truncation |
| L3 PPM | [`L3_PPM.lean`](L3_PPM.lean) | ⬜ GAP — surface-code realization of the residue circuit not assembled |
| L4 code | [`L4_Code.lean`](L4_Code.lean) | ⬜ recorded hot surface code d=25 + parametric tuple |
| Verifier | [`Verifier.lean`](Verifier.lean) | ✅ resource tally 897,864 < 10⁶ + ✅ Ekerå–Håstad recovery; ⬜ Assumption 1 |
| Codegen | [`Codegen.lean`](Codegen.lean) | emits the ACTUAL construction at each level via the general emitters (small reps; Gidney-2025 params noted in comments) |

## STILL UNSOLVED
- the QUANTUM half (QPE recovers the discrete log w.h.p.; the masked-state amplitude identity);
- the full Gate-IR assembly of all |P| residue registers;
- Assumption 1 itself (a findable prime set with ∏P ≥ N^m and Δ_N < 2^{-f}).

## ⚠️ EH ORACLE — NON-FAITHFUL STAND-IN (development stopped, 2026-06-27)
The `EkeraHastad*` files here include the Ekerå–Håstad **measurement** model
([`EkeraHastadCircuitMeasurement.lean`](../../Shor/EkeraHastad/EkeraHastadCircuitMeasurement.lean)), which is honest: the
per-run `≥ 1/8` bound is proven on the paper's measurement formula `ehProb`, **modulo the abstracted
post-oracle state `twoRegOracleState` ("carried obligation (i)")**. The `≥ 1/8` and factor-recovery
results are re-exported in `Audit/GidneyEkera2021/EkeraHastad.lean` as `ge2021_ekera_hastad_per_run`.

They ALSO include [`EkeraHastadOracleGate.lean`](../../Shor/EkeraHastad/EkeraHastadOracleGate.lean) / `…OracleCorrect.lean`
(`ehOracleGate`, "Milestone 1"). **This gate is NOT Gidney's oracle and does NOT discharge obligation
(i)** — it computes the plain integer `x − y·d` instead of the paper's modular exponentiation
`gᵉ¹·y⁻ᵉ² mod N`, and it **hardcodes the unknown discrete log `d`** (circular / non-physical). The
basis-action proofs are kernel-clean but about the wrong object; see the full caveat at the top of
`EkeraHastadOracleGate.lean`. The faithful discharge would reuse the base-parametric windowed coset
modexp (`GidneyEkera2021/ShorModExpAt.lean`, `Shor/WindowedComposedAt.lean`) with bases `g`, `y⁻¹`,
plus a two-register eigenbasis reduction — not pursued.
