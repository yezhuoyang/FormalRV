# Shor resource estimates and audit selection

A survey of physical resource estimates for Shor-type attacks on RSA and elliptic curves, up to 17 October 2026. For each
study it records which layers the paper specifies: the algorithm and its logical circuit, the error-correcting code, the
hardware model, the schedule and the success probability. It covers 26 studies: 11 from the comparison figure of Cain and
Xu et al. and 15 others. It is a dated search result, not a proof that nothing is missing, and an entry here is not an audit
result. The [audit index](../../FormalRV/Audit/README.md) lists what has been audited.

## Selection principle

The unit of selection is a **paper, version, benchmark and architecture point**, not an entire paper indiscriminately. One publication can contain both reconstructible cases and cases that require missing information.

Include a point in the cross-layer candidate set when it provides:

1. A specified cryptographic workload at a meaningful scale, including the algorithm variant and the meaning of success.
2. An identifiable logical implementation, either described directly or incorporated through explicit references. A reference to an existing circuit counts; a gate count without a traceable implementation is weaker evidence.
3. A fault-tolerant construction: code family, logical operations and the implementation or supply of non-Clifford operations.
4. Quantitative physical assumptions sufficient to connect logical work to physical resources: timing, errors, connectivity and the relevant space accounting.
5. A derivation of physical footprint and execution time, with failure, repetitions and omitted costs recorded at the level the authors actually claim.

**Do not require a published physical schedule, a demonstrated real-time decoder or a closed physical-noise proof as an entry condition.** Those are audit questions. Missing interfaces should become explicit obligations or conditional assumptions, not invented implementations.

Three judgments are kept apart: whether the paper makes a traceable claim across the layers, whether its implementation
can be reconstructed from what is public, and what has been checked.

A missing implementation is not repaired by substituting a familiar code. A resource-VM result for one schedule is not a lower bound on every possible schedule. An empirical logical-error model can be audited as a stated assumption without being established as a theorem.

Within the eligible set, choose cases to cover differences in **arithmetic, logical execution, QEC/storage, non-Clifford production, connectivity and classical services**. Reusing GE2021 arithmetic on different hardware provides a useful controlled comparison; it does not constitute independent evidence about every algorithm family.

## Papers represented in the Oratomic figure

[Cain and Xu et al., Figure 1b, PDF page 2](https://arxiv.org/pdf/2603.28627v1) is a historical comparison of RSA and ECC estimates. Its caption names references 18, 19 and 31–37; the figure text also labels Babbush et al. (reference 55). The [original figure](https://arxiv.org/html/2603.28627v1/figure_1.png) contains 14 points from 11 paper families: Gheorghiu–Mosca, Webster and Cain–Xu each contribute two. This is not an exhaustive recent-paper census.

Evidence notation below: **D** means directly described; **R** means incorporated through a cited construction; **Σ** means an aggregate model or summary rather than a complete executable realization; **U** means unresolved in this screening. These describe the evidence available, not whether it is correct. A slash means both kinds occur. “Eligible” is conditional on the published assumptions.

| Study and workload | Algorithm and logical implementation | QEC and non-Clifford operations | Hardware model | Scheduling and success evidence | Judgment and notes |
|---|---|---|---|---|---|
| [Jones et al. 2012, Layered architecture for quantum computing](https://arxiv.org/pdf/1010.5022); factoring | D/R; five-layer QuDOS design | D; surface code and distillation | D; quantum-dot control | D/Σ; factory supply scheduling, Fig. 15 and App. B1 | Historical, eligible. Table V works through 1024 bits. |
| [Fowler et al. 2012, Surface codes](https://arxiv.org/pdf/1208.0928); 2000-bit factoring | R/Σ; cited Shor/addition construction | D; code distances and factories | D; physical error and measurement time | D/Σ; sequential Toffoli timing and distillation budget | Historical, eligible. Section XVII/App. M. The instance is 2000 bits, not 2048. |
| [O’Gorman and Campbell 2017, Realistic magic-state factories](https://arxiv.org/pdf/1605.07197); factoring-sized demand | R/Σ; sequential Toffoli workload | D; detailed factories | D; cycle/feedforward and connectivity assumptions | D/Σ; factory schedules and errors | A component, not a full program. Table I counts factory qubits, not the complete machine; excludes syndrome-measurement ancillas and data registers. |
| [Gheorghiu and Mosca 2019](https://arxiv.org/pdf/1902.02332v2), related [2025 journal study](https://doi.org/10.1016/j.future.2024.107480); RSA/ECC in 2019, ECC in 2025 | R; published optimized circuits | D/R; lattice surgery and factories | D; 200 ns cycles, physical-error cases | Σ/R; factory parallelism and physical resource model | Historical, eligible. 2019 Sections II.B, VII.B, VIII.D; 2025 Sections 3.2, 3.4, 8. The six ECC benchmark rows coincide; the journal study adds no new RSA estimate. |
| [Gidney and Ekerå 2019/2021](https://arxiv.org/abs/1905.09749); RSA-2048 | D; windowed/coset arithmetic | D; surface code and factories | D; local grid, timing/errors | D; layout, reaction time, retries | **Audited**: [GE2021](../../FormalRV/Audit/GidneyEkera2021/README.md). |
| [Gidney 2025](https://arxiv.org/abs/2505.15917); RSA-2048 | D/R; approximate-residue arithmetic | D/R; hot/yoked storage and cultivation | D; local-grid hardware assumptions | D/Σ; cost model and success assumptions | **Audited**: [Gidney2025](../../FormalRV/Audit/Gidney2025/README.md). Different arithmetic and storage from GE2021; not an independent hardware platform. |
| [Zhou et al. 2025, Low-overhead transversal architectures](https://arxiv.org/html/2505.15907v1); RSA-2048 | D/R; GE-style lookup/arithmetic units | D; transversal operations and factories | D; atom movement, measurement, decoding | D/Σ; pipelines and heuristic error model | **Audited**: [Zhou2025](../../FormalRV/Audit/Zhou2025/README.md). Tables 1–2 and Sections III–IV. Movement and correlated decoding are assumptions. |
| [Dallaire-Demers et al. 2025/2026, Brace for impact, v2](https://arxiv.org/pdf/2508.14011v2); ECC | R/Σ; compared algorithmic estimates | D/R; surface and cat alternatives | D; scenario parameters | Σ; failure/factory/runtime models | Eligible as a model. V2 Sections 4.1–4.4/App. B: HJNRS counts, author post-processing scenarios and a cited cat estimator. V2 revises the tables. A recosted point is not necessarily the original claim. |
| [Webster et al. 2026, Pinnacle](https://arxiv.org/html/2602.11457v2); RSA-2048 | R/D; parallel generalization of Gidney2025 residue arithmetic | D; generalized-bicycle codes and magic engines | D; bounded nonlocal connectivity, cycle/reaction time | D/Σ; rejection, logical-error fits and expected runtime | **Audited**: [Pinnacle](../../FormalRV/Audit/Pinnacle/README.md). Sections III.4, V.3, VI.2/Table 5. Decoder simulations do not establish real-time decoding within assumed latency. |
| [Babbush et al. 2026](https://arxiv.org/html/2603.28846v2); prime-field ECC | Σ/U publicly; improved circuits withheld | D/R; surface-code estimate | D; quantitative superconducting assumptions | Σ; public cost claims and zero-knowledge artifact | The circuits are withheld, so the full program cannot be reconstructed. App. A defines the proof’s scope. |
| [Cain and Xu et al. 2026](https://arxiv.org/abs/2603.28627); RSA and ECC | D/R; referenced circuits and a parallel variant | D/Σ; high-rate codes and logical operations | D; reconfigurable atoms | D/Σ; several scale/time tradeoffs | **Audited**: [CainXu2026](../../FormalRV/Audit/CainXu2026/README.md). One RSA point; the ECC points are not audited. |

## Additional literature through October 2026

| Study and workload | Algorithm and logical implementation | QEC and non-Clifford operations | Hardware model | Scheduling and success evidence | Judgment and notes |
|---|---|---|---|---|---|---|
| [Gouzien and Sangouard 2021, Factoring with a multimode memory](https://arxiv.org/pdf/2103.06159v2); RSA-2048 | D/R; windowed Ekerå–Håstad/coset circuits, Apps. A–D | D; 3D gauge color codes, code switching | D; processor plus multiplexed memory | D/Σ; slice access, refresh and expected runtime | Eligible. Apps. E–H. The headline 13,436 is processing qubits; memory modes are additional. The 0.75% circuit-level threshold is a working hypothesis. |
| [Webber et al. 2021/2022, Impact of hardware specifications](https://arxiv.org/pdf/2108.12371); ECC plus RSA comparison | R/Σ; cited circuits and counts/depth | D/R; surface code, AutoCCZ/parallel units | D; cycle and reaction assumptions | Σ; distillation/data error budgets and timing tradeoffs | Eligible as a model. Sections 2 and 3.2; estimator described as available on request. Aggregate depth does not establish a feasible gate schedule. |
| [Ha, Lee and Heo 2022, Resource analysis for Shor factoring](https://doi.org/10.1007/s11128-021-03398-1); RSA-2048 | D/R; Beauregard and Pavlidis–Gizopoulos phase-arithmetic circuits | D/R; rotated surface code and T factories | D; logical all-to-all connectivity and 1 μs cycles | Σ; T-depth timing and failure-adjusted trials | Eligible as a model. [Full text](https://d-nb.info/1258078066/34), Sections 3–6, Table 3. Useful algorithm-family contrast to GE-style arithmetic; routing realization remains open. |
| [Beverland et al. 2022, Assessing requirements to scale](https://arxiv.org/pdf/2211.07629); RSA-2048 | D/R; Rust/QIR program based on GE2021 | D; planar ISA, surface/Hastings–Haah and T factories | D; six parameter sets, Table II | D/Σ; PSSPC model, factory balancing and error budgets | **Audited**: [Beverland2022](../../FormalRV/Audit/Beverland2022/README.md). Section III, Apps. A–D, Table III. The original sample, not today’s estimator defaults. |
| [Litinski and Nickerson 2022, Active volume](https://arxiv.org/pdf/2211.15465v1); factoring | R/D; GE arithmetic with active-volume costs | D; surface-code blocks and magic resources | D; nonlocal links, generators/delay lines | D/Σ; reaction limits and block execution | Eligible. Figure 1, Section 3 and App. A. A photonic rate/footprint is not simply a matter-qubit count. |
| [Gouzien et al. 2023, Repetition-cat architecture](https://arxiv.org/pdf/2302.06639v2); ECC and RSA | D/R; arithmetic in App. C | D; biased cat/repetition operations and factories | D; physical gate/noise model | D/Σ; layout, routing, failure and expected runtime | Eligible. Apps. D–F, Tables IV–V. [Author code](https://github.com/ElieGouzien/elliptic_log_cat), [archived release](https://doi.org/10.5281/zenodo.8071018). Separate decoder latency not located. |
| [Litinski 2023, 50 million Toffoli gates](https://arxiv.org/pdf/2306.08585v1); ECC-256 | D; arithmetic and batching | D/R; surface/active-volume implementation | D; matter and photonic configurations | D/Σ; reaction and error assumptions | Eligible. Sections 1–2, Figures 1–2. The amortized cost per key is not the latency of one key. |
| [Ha, Lee and Heo 2024](https://www.nature.com/articles/s41598-024-54434-w); ECC | D/R; Roetteler circuit and two adder modifications | D/R; rotated surface code and distillation | D; logical all-to-all assumption, physical-error parameters | Σ; closed-form footprint/time and failure budget | Eligible as a model. Methods, Table 1, Figure 1. Logical connectivity and schedules are assumed. |
| [Garn and Kan 2025, Binary elliptic-curve resource estimates](https://arxiv.org/html/2503.02984v1); binary-field ECC | D; exact point addition including exceptional cases | D/R; surface and active-volume primitives | D; baseline device and photonic parameters | Σ; physical results/error budget, separate decoder latency U | Eligible. Sections III–IV, App. A, Tables 7–8. Public implementation link not located. Distinct algebra from prime-field ECC. |
| [Jacinto, Gouzien and Sangouard 2025/2026, Network requirements](https://arxiv.org/pdf/2504.08891v2); RSA-2048 | D/R; Ekerå–Håstad subroutines | D; distributed surface surgery and factories | D; Bell-pair rate/fidelity, processors and links | D/Σ; routing, reaction and success-adjusted runtime | **Audited**: [Jacinto2026](../../FormalRV/Audit/Jacinto2026/README.md). Sections V–VI, Apps. I–K; [author code](https://github.com/HugoJ1/shor_multi_chip). Error fits explicitly omit time-like errors. Use v2, 17 August 2026. |
| [Mundada et al. 2026, Q-NEXUS and Q-CHESS](https://arxiv.org/html/2604.06319v2); RSA-2048 | D/R; Gidney2025 subroutines | D/R; heterogeneous memory/interfaces/factories | D; multiple clocks and transfer protocols | D/Σ; scheduling, repeated subroutines and errors | Eligible. Sections III–IV, VI/Table 4, App. E. |
| [Xue and Covey 2026, DShor](https://arxiv.org/html/2605.03951v1); RSA-2048 | D/R; distributed residue arithmetic | D/R; surface processing, GB memory, CCX supply | D; modular atoms and Bell-pair reservoirs | D/Σ; simulated scheduling and machine-code examples | Eligible. Sections II–III, Apps. G–H/K. The overhead of the atom-loss reservoir is excluded explicitly. Public simulator not located. |
| [Yu and Liu 2026, Taming spacetime overhead](https://arxiv.org/html/2608.23159v1); RSA-2048 | R/D; Gidney2025 subroutines | D/R; distributed surface code, yoked memory and factories | D; superconducting chip/link errors and timing | D/Σ; interface protocol, error budget and expected runtime | Eligible. V1, 24 August 2026; Section V/Table 3, Apps. C–E. At (h,w,d)=(3,3,31): 1.82 million allocated physical qubits, 1.50 million actively used, 4.37 days expected runtime. A new architecture with inherited arithmetic. |
| [Häner et al. 2026, Trapped-ion ECC in 26 days](https://arxiv.org/html/2609.05625v1); secp256k1 | D; new arithmetic and success bounds | D; Walking Cat architecture and CCZ factories | D; ions, transport, loss/leakage/reload | D/Σ; compilation, schedules and failure model | **Audited**: [IonQ](../../FormalRV/Audit/IonQ/README.md). Parts II–V, Apps. E–F; [architecture dependency](https://arxiv.org/abs/2604.19481). 25.7 days is one run, with heuristic success about 63%, not expected time to success. |
| [Webster, Peham and Cohen 2026, Frozen Pinnacle](https://arxiv.org/html/2609.21249v1); RSA-2048 | R; Pinnacle factoring compilation | D/R; shifts, revised magic engine/CCZ | D; fixed degree-eight connectivity | D/Σ; circuit-noise model and inherited accounting | Eligible. Sections II–V/App. A. A related architecture variant, not an independent algorithm family. |

Bosonic bias, photonic execution and new qLDPC protocols need a faithful interface to the existing semantics and resource model; parameterizing the VM alone does not provide that interface.

Not every resource paper uses GE2021’s circuit. The corpus includes phase-arithmetic factoring, residue arithmetic and several prime-field and binary-field ECC implementations.

### Related publications outside the survey

| Source | Treatment and reason |
|---|---|
| [Kim et al. 2026, New quantum circuits for ECDLP](https://eprint.iacr.org/2026/106) | **Not among the 26.** First received 23 January; latest of four revisions 26 May 2026. The primary abstract describes new affine/projective circuits and physical-qubit/runtime estimates. The full text was not accessible, so its QEC and hardware details are unresolved. |
| [Nasir and Ahmad 2026, Evaluated uncertainty for resource estimation](https://arxiv.org/pdf/2610.10490v1) | A related model, not among the 26. V1, 7 October; Sections 3.2–3.6 reuse GE2021/Roetteler counts across surface-code cost models; Section 4 reports physical-footprint distributions. This does not establish a new full-program implementation. |
| [Gu et al. 2025, Elliptic-curve resource analysis on a two-dimensional lattice](https://arxiv.org/html/2510.23212v1) | Logical/geometry component. V1, 27 October; Sections II.3–V describe logical counts/depth and connectivity, without a complete physical footprint/runtime derivation located in this screening. |
| [Kawabata 2026, Cryoelectronics integration and resource estimation](https://arxiv.org/html/2601.03922v2) | Control/power component. V2, 3 May; Section IV reuses a Gidney2025 resource point as an integration baseline, not an independently optimized end-to-end Shor implementation. |
| [Chevignard, Fouque and Schrottenloher 2024](https://eprint.iacr.org/2024/222.pdf) | Keep as an algorithm dependency and possible logical audit. Its logical-space/Toffoli tradeoff is not by itself a complete hardware resource point. Gidney2025 supplies one downstream realization. |
| [Regev 2023](https://arxiv.org/abs/2308.06572) | Important alternative factoring algorithm; beyond a strictly Shor-family selection. Its algorithmic result alone is not a fully specified physical implementation. A future broader factoring survey should include concrete Regev implementations. |
| [Campbell et al. 2026, Compilation of key quantum primitives](https://arxiv.org/abs/2604.01376) | Relevant compiler/estimator comparison. The evaluated workloads are simulation and optimization; the simplified Shor illustration should not be promoted to an implemented full-scale Shor audit. |
| [Gheorghiu and Mosca, FGCS 162 (2025), 107480](https://doi.org/10.1016/j.future.2024.107480) | *Quantum resource estimation for large scale quantum algorithms*. Sections 3.2/8 supply a conditional ECC model (R, D/R, D, Σ/R); Section 3.4 excludes a new RSA estimate. All six ECC rows in Table 2 match 2019 v2 Table II. Group with the existing family because the benchmarks are unchanged. |

Small-number demonstrations, analog/QAOA/Schnorr factoring proposals, news summaries and generic qubit forecasts are outside this initial fault-tolerant Shor corpus. Their exclusion is about the selected scientific question, not the quality of the work.

## Search record

The search was performed on 17 October 2026, with **2021–17 October 2026** as the recent interval, plus all historical figure entries. It combined the Oratomic figure/reference list, reference following from major estimates, and targeted searches for RSA/ECC physical resource estimation, including papers appearing after Oratomic. Journal and first-preprint dates were kept separate; architecture follow-ons remain separate publications but related families.

Representative executed queries included:

- `Oratomic Cain Xu 2026 Shor resource estimation factoring figure`
- `Shor resource estimation RSA 2048 2026 2025 2024 Gouzien Sangouard Chamberland Webster`
- `site.arxiv.org quantum factoring 2026 Pinnacle Webster Berent`
- `site.arxiv.org "factoring" "resource estimates" "2024"`
- `site.arxiv.org "Shor" "resource estimation" "2025"`
- `"fault-tolerant" "Shor" "2024" "resource estimates"`

Conclusions rely on primary papers, publisher texts and author-linked artifacts. Author software was located where linked but not executed in this screening. Exact URLs and section/table locators appear with each row. Version-sensitive examples include Pinnacle v2, Jacinto v2 and Babbush v2. The 19 October follow-up resolved Dallaire-Demers v2 and the Gheorghiu–Mosca journal study. [Dallaire-Demers v2](https://arxiv.org/pdf/2508.14011v2) (25 March 2026), Table 5, changes the 256-bit low-width point to w=1, 2,073 logical qubits and 141,721,438,208 T gates; [v1, Appendix B](https://arxiv.org/pdf/2508.14011v1) reported w=20, 2,124 and 7,803,916,040. The 2025 Gheorghiu–Mosca ECC benchmarks numerically overlap the 2019 v2 table and remain in the same study entry.

The 19 October omission check used the official arXiv API query `cat:quant-ph AND (ti:Shor OR abs:"RSA-2048" OR abs:ECDLP OR ti:cryptanalysis) AND submittedDate:[202501010000 TO 202610172359]`, with `start=0`, `max_results=200` and descending submission-date order. The [reproducible query URL](https://export.arxiv.org/api/query?search_query=cat%3Aquant-ph%20AND%20%28ti%3AShor%20OR%20abs%3A%22RSA-2048%22%20OR%20abs%3AECDLP%20OR%20ti%3Acryptanalysis%29%20AND%20submittedDate%3A%5B202501010000%20TO%20202610172359%5D&start=0&max_results=200&sortBy=submittedDate&sortOrder=descending) returned HTTP 200, **50 total results and 50 returned records**, confirmed at 2026-10-19 09:50:29 UTC. No export was saved. Titles were screened and selected primary papers inspected, alongside targeted RSA/ECC searches; this added Yu–Liu and identified the pending/component entries above. The narrower 2025–cutoff query does not change the survey's 2021–cutoff recent interval. Its term/category restrictions miss relevant studies, and a submission-date filter does not freeze later revisions.

This is **not an exhaustive systematic review**: the query does not cover the whole literature, not every returned record was read
in full, and forward citations were not followed to the end.
