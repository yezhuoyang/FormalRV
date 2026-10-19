# Shor resource estimates and audit selection

Research cutoff: 17 October 2026; targeted version and omission follow-up: 19 October 2026. Literature screening and engineering assessment for FormalRV.

The existing three papers are not the only studies that describe an algorithm, error correction and a quantitative hardware model. A defensible selection policy should first identify the eligible literature, then choose complementary cases within an explicit implementation budget. Familiarity is useful for estimating that budget, but should not determine scientific eligibility.

This screening maps **26 study entries: 11 families represented in the Oratomic comparison figure and 15 further studies**. Four figure entries are historical anchors; the remainder appeared or were published from 2021 onward. The table is a dated search result, not a proof that every relevant publication has been found. Several entries need artifact or version checks before a complete reconstruction can be promised. Pending inclusion checks below are outside this count.

**Active additions:** Pinnacle and Beverland2022 test different QEC and compilation requirements using the existing language. Their initial conditional-audit planning range is **45–90 person-days** with substantial reuse. Zhou and Jacinto remain later candidates for transversal execution and network constraints. Complete new semantic proofs and unresolved fault-tolerant protocol research are separate. An ECC case would add algorithmic breadth at additional reconstruction cost.

**Full-stack completion: Pinnacle 37.5% (3/8), Beverland2022 37.5% (3/8), change 0 percentage points as of 19 October 2026.** The [audit validation rubric](../../FormalRV/Audit/Pinnacle/Resource/Reports/Validation.md#completion-percentage) measures implemented milestones, not elapsed effort or literature-screening coverage.

## Selection principle

The unit of selection is a **paper, version, benchmark and architecture point**, not an entire paper indiscriminately. One publication can contain both reconstructible cases and cases that require missing information.

Include a point in the cross-layer candidate set when it provides:

1. A specified cryptographic workload at a meaningful scale, including the algorithm variant and the meaning of success.
2. An identifiable logical implementation, either described directly or incorporated through explicit references. A reference to an existing circuit counts; a gate count without a traceable implementation is weaker evidence.
3. A fault-tolerant construction: code family, logical operations and the implementation or supply of non-Clifford operations.
4. Quantitative physical assumptions sufficient to connect logical work to physical resources: timing, errors, connectivity and the relevant space accounting.
5. A derivation of physical footprint and execution time, with failure, repetitions and omitted costs recorded at the level the authors actually claim.

**Do not require a published physical schedule, a demonstrated real-time decoder or a closed physical-noise proof as an entry condition.** Those are audit questions, and making them mandatory would also exclude aspects of the present three cases. Missing interfaces should become explicit obligations or conditional assumptions, not invented implementations.

Maintain three independent judgments:

| Judgment | Question | Possible outcomes |
|---|---|---|
| Scientific scope | Does the paper make a traceable cross-layer resource claim? | Eligible; component claim; outside this workload scope |
| Reconstruction and support | Can its stated implementation be represented faithfully with available artifacts and FormalRV components? | Substantial reuse; extension required; missing artifact; unresolved construction |
| Audit evidence | What has actually been checked? | Author-model replay; logical proof; encoded-operation checks; resource-VM admission; remaining hypotheses |

A missing implementation is not repaired by substituting a familiar code. A resource-VM result for one schedule is not a lower bound on every possible schedule. An empirical logical-error model can be audited as a stated assumption without being established as a theorem.

Within the eligible set, choose cases to cover differences in **arithmetic, logical execution, QEC/storage, non-Clifford production, connectivity and classical services**. Record the incremental feature and estimated cost for each selected case. Reusing GE2021 arithmetic on different hardware provides a useful controlled comparison; it does not constitute independent evidence about every algorithm family.

## Papers represented in the Oratomic figure

[Cain and Xu et al., Figure 1b, PDF page 2](https://arxiv.org/pdf/2603.28627v1) is a historical comparison of RSA and ECC estimates. Its caption names references 18, 19 and 31–37; the figure text also labels Babbush et al. (reference 55). The [original figure](https://arxiv.org/html/2603.28627v1/figure_1.png) contains 14 points from 11 paper families: Gheorghiu–Mosca, Webster and Cain–Xu each contribute two. This is not an exhaustive recent-paper census.

Evidence notation below: **D** means directly described; **R** means incorporated through a cited construction; **Σ** means an aggregate model or summary rather than a complete executable realization; **U** means unresolved in this screening. These describe the evidence available, not whether it is correct. A slash means both kinds occur. “Eligible” is conditional on the published assumptions and does not assert existing FormalRV support. Effort classes are defined below.

| Study and workload | Algorithm and logical implementation | QEC and non-Clifford operations | Hardware model | Scheduling and success evidence | Selection and implementation judgment |
|---|---|---|---|---|---|
| [Jones et al. 2012, Layered architecture for quantum computing](https://arxiv.org/pdf/1010.5022); factoring | D/R; five-layer QuDOS design | D; surface code and distillation | D; quantum-dot control | D/Σ; factory supply scheduling, Fig. 15 and App. B1 | Historical eligible case. Legacy arithmetic/architecture reconstruction; **N**. Check exact instance: Table V works through 1024 bits. |
| [Fowler et al. 2012, Surface codes](https://arxiv.org/pdf/1208.0928); 2000-bit factoring | R/Σ; cited Shor/addition construction | D; code distances and factories | D; physical error and measurement time | D/Σ; sequential Toffoli timing and distillation budget | Historical eligible case; **N** for faithful full program. Section XVII/App. M. Do not relabel 2000 bits as 2048. |
| [O’Gorman and Campbell 2017, Realistic magic-state factories](https://arxiv.org/pdf/1605.07197); factoring-sized demand | R/Σ; sequential Toffoli workload | D; detailed factories | D; cycle/feedforward and connectivity assumptions | D/Σ; factory schedules and errors | **Component scope, C**. Table I counts factory qubits, not the complete machine; excludes syndrome-measurement ancillas and data registers. |
| [Gheorghiu and Mosca 2019](https://arxiv.org/pdf/1902.02332v2), related [2025 journal study](https://doi.org/10.1016/j.future.2024.107480); RSA/ECC in 2019, ECC in 2025 | R; published optimized circuits | D/R; lattice surgery and factories | D; 200 ns cycles, physical-error cases | Σ/R; factory parallelism and physical resource model | Historical eligible family. **R–N**, depending on exact circuit/encoding; **C** for model replay. 2019 Sections II.B, VII.B, VIII.D; 2025 Sections 3.2, 3.4, 8. The six ECC benchmark rows coincide; the journal study adds no new RSA estimate. |
| [Gidney and Ekerå 2019/2021](https://arxiv.org/abs/1905.09749); RSA-2048 | D; windowed/coset arithmetic | D; surface code and factories | D; local grid, timing/errors | D; layout, reaction time, retries | Existing FormalRV case; current proof and machine obligations remain separate. |
| [Gidney 2025](https://arxiv.org/abs/2505.15917); RSA-2048 | D/R; approximate-residue arithmetic | D/R; hot/yoked storage and cultivation | D; local-grid hardware assumptions | D/Σ; cost model and success assumptions | Existing case. Different arithmetic and storage from GE2021; not an independent hardware platform. |
| [Zhou et al. 2025, Low-overhead transversal architectures](https://arxiv.org/html/2505.15907v1); RSA-2048 | D/R; GE-style lookup/arithmetic units | D; transversal operations and factories | D; atom movement, measurement, decoding | D/Σ; pipelines and heuristic error model | **Recommended, E**. Tables 1–2 and Sections III–IV. Movement and correlated-decoding assumptions require explicit contracts. |
| [Dallaire-Demers et al. 2025/2026, Brace for impact, v2](https://arxiv.org/pdf/2508.14011v2); ECC | R/Σ; compared algorithmic estimates | D/R; surface and cat alternatives | D; scenario parameters | Σ; failure/factory/runtime models | Conditional model audit; **C** initially, **A** for a chosen circuit reconstruction. V2 Sections 4.1–4.4/App. B: HJNRS counts, author post-processing scenarios and a cited cat estimator. Pin the version and optimization objective; v2 revises the tables. A recosted point is not necessarily the original claim. |
| [Webster et al. 2026, Pinnacle](https://arxiv.org/html/2602.11457v2); RSA-2048 | R/D; parallel generalization of Gidney2025 residue arithmetic | D; generalized-bicycle codes and magic engines | D; bounded nonlocal connectivity, cycle/reaction time | D/Σ; rejection, logical-error fits and expected runtime | **Recommended, N**. Sections III.4, V.3, VI.2/Table 5. Decoder simulations do not establish real-time decoding within assumed latency. |
| [Babbush et al. 2026](https://arxiv.org/html/2603.28846v2); prime-field ECC | Σ/U publicly; improved circuits withheld | D/R; surface-code estimate | D; quantitative superconducting assumptions | Σ; public cost claims and zero-knowledge artifact | Public full-program reconstruction **blocked by circuit access**. A conditional lower-layer audit is **C**. This is an access limitation, not absence of layers; App. A defines the proof’s scope. |
| [Cain and Xu et al. 2026](https://arxiv.org/abs/2603.28627); RSA and ECC | D/R; referenced circuits and a parallel variant | D/Σ; high-rate codes and logical operations | D; reconfigurable atoms | D/Σ; several scale/time tradeoffs | Existing RSA case. ECC and all architectural points are not thereby audited. Pin the selected point and code construction. |

The table directly refutes “only our three describe every layer.” Jones is explicitly a layered architecture; Fowler connects a circuit to factories and physical timing; newer studies also qualify. The fair distinction is the scope and reconstructibility of each claim.

## Additional literature through October 2026

| Study and workload | Algorithm and logical implementation | QEC and non-Clifford operations | Hardware model | Scheduling and success evidence | Selection and implementation judgment |
|---|---|---|---|---|---|---|
| [Gouzien and Sangouard 2021, Factoring with a multimode memory](https://arxiv.org/pdf/2103.06159v2); RSA-2048 | D/R; windowed Ekerå–Håstad/coset circuits, Apps. A–D | D; 3D gauge color codes, code switching | D; processor plus multiplexed memory | D/Σ; slice access, refresh and expected runtime | Eligible, **N**. Apps. E–H. The headline 13,436 is processing qubits; memory modes are additional. The 0.75% circuit-level threshold is a working hypothesis. |
| [Webber et al. 2021/2022, Impact of hardware specifications](https://arxiv.org/pdf/2108.12371); ECC plus RSA comparison | R/Σ; cited circuits and counts/depth | D/R; surface code, AutoCCZ/parallel units | D; cycle and reaction assumptions | Σ; distillation/data error budgets and timing tradeoffs | Eligible conditional model; **C** replay, **A** for ECC. Sections 2 and 3.2; estimator described as available on request. Aggregate depth does not establish a feasible gate schedule. |
| [Ha, Lee and Heo 2022, Resource analysis for Shor factoring](https://doi.org/10.1007/s11128-021-03398-1); RSA-2048 | D/R; Beauregard and Pavlidis–Gizopoulos phase-arithmetic circuits | D/R; rotated surface code and T factories | D; logical all-to-all connectivity and 1 μs cycles | Σ; T-depth timing and failure-adjusted trials | Eligible conditional model, **A** for exact circuits. [Full text](https://d-nb.info/1258078066/34), Sections 3–6, Table 3. Useful algorithm-family contrast to GE-style arithmetic; routing realization remains open. |
| [Beverland et al. 2022, Assessing requirements to scale](https://arxiv.org/pdf/2211.07629); RSA-2048 | D/R; Rust/QIR program based on GE2021 | D; planar ISA, surface/Hastings–Haah and T factories | D; six parameter sets, Table II | D/Σ; PSSPC model, factory balancing and error budgets | Eligible; **R** for a surface-code point, **N** for new code support. Section III, Apps. A–D, Table III. Freeze the original sample/version, not today’s estimator defaults. |
| [Litinski and Nickerson 2022, Active volume](https://arxiv.org/pdf/2211.15465v1); factoring | R/D; GE arithmetic with active-volume costs | D; surface-code blocks and magic resources | D; nonlocal links, generators/delay lines | D/Σ; reaction limits and block execution | Eligible, **N**. Figure 1, Section 3 and App. A. A photonic rate/footprint is not simply a matter-qubit count. |
| [Gouzien et al. 2023, Repetition-cat architecture](https://arxiv.org/pdf/2302.06639v2); ECC and RSA | D/R; arithmetic in App. C | D; biased cat/repetition operations and factories | D; physical gate/noise model | D/Σ; layout, routing, failure and expected runtime | Strong eligible alternative, **N** for RSA; **A+N** for ECC. Apps. D–F, Tables IV–V. [Author code](https://github.com/ElieGouzien/elliptic_log_cat), [archived release](https://doi.org/10.5281/zenodo.8071018). Separate decoder latency not located. |
| [Litinski 2023, 50 million Toffoli gates](https://arxiv.org/pdf/2306.08585v1); ECC-256 | D; arithmetic and batching | D/R; surface/active-volume implementation | D; matter and photonic configurations | D/Σ; reaction and error assumptions | Eligible, **A+N**. Sections 1–2, Figures 1–2. Separate amortized cost per key from latency for a single independent key. |
| [Ha, Lee and Heo 2024](https://www.nature.com/articles/s41598-024-54434-w); ECC | D/R; Roetteler circuit and two adder modifications | D/R; rotated surface code and distillation | D; logical all-to-all assumption, physical-error parameters | Σ; closed-form footprint/time and failure budget | Eligible conditional model, **A**. Methods, Table 1, Figure 1. Realizing logical connectivity and actual schedules remains an audit obligation. |
| [Garn and Kan 2025, Binary elliptic-curve resource estimates](https://arxiv.org/html/2503.02984v1); binary-field ECC | D; exact point addition including exceptional cases | D/R; surface and active-volume primitives | D; baseline device and photonic parameters | Σ; physical results/error budget, separate decoder latency U | Eligible, **A** baseline / **A+N** photonic. Sections III–IV, App. A, Tables 7–8. Public implementation link not located. Distinct algebra from prime-field ECC. |
| [Jacinto, Gouzien and Sangouard 2025/2026, Network requirements](https://arxiv.org/pdf/2504.08891v2); RSA-2048 | D/R; Ekerå–Håstad subroutines | D; distributed surface surgery and factories | D; Bell-pair rate/fidelity, processors and links | D/Σ; routing, reaction and success-adjusted runtime | **Recommended, E**. Sections V–VI, Apps. I–K; [author code](https://github.com/HugoJ1/shor_multi_chip). Error fits explicitly omit time-like errors. Use v2, 17 August 2026. |
| [Mundada et al. 2026, Q-NEXUS and Q-CHESS](https://arxiv.org/html/2604.06319v2); RSA-2048 | D/R; Gidney2025 subroutines | D/R; heterogeneous memory/interfaces/factories | D; multiple clocks and transfer protocols | D/Σ; scheduling, repeated subroutines and errors | Eligible, **E–N** for surface memory; additional **N** for qLDPC memory. Sections III–IV, VI/Table 4, App. E. Compiler access still to confirm. |
| [Xue and Covey 2026, DShor](https://arxiv.org/html/2605.03951v1); RSA-2048 | D/R; distributed residue arithmetic | D/R; surface processing, GB memory, CCX supply | D; modular atoms and Bell-pair reservoirs | D/Σ; simulated scheduling and machine-code examples | Eligible, **X**. Sections II–III, Apps. G–H/K. Explicitly excluded atom-loss reservoir overhead must stay visible. Public simulator not located. |
| [Yu and Liu 2026, Taming spacetime overhead](https://arxiv.org/html/2608.23159v1); RSA-2048 | R/D; Gidney2025 subroutines | D/R; distributed surface code, yoked memory and factories | D; superconducting chip/link errors and timing | D/Σ; interface protocol, error budget and expected runtime | Eligible, **E–N** planning judgment (15–60+ person-days under the classes below, not measured). V1, 24 August 2026; Section V/Table 3, Apps. C–E. At (h,w,d)=(3,3,31): 1.82 million allocated physical qubits, 1.50 million actively used, 4.37 days expected runtime. New architecture with inherited arithmetic; full program/artifact reconstruction remains open. |
| [Häner et al. 2026, Trapped-ion ECC in 26 days](https://arxiv.org/html/2609.05625v1); secp256k1 | D; new arithmetic and success bounds | D; Walking Cat architecture and CCZ factories | D; ions, transport, loss/leakage/reload | D/Σ; compilation, schedules and failure model | Strong eligible case, **X**. Parts II–V, Apps. E–F; [architecture dependency](https://arxiv.org/abs/2604.19481). 25.7 days is one run, with heuristic success about 63%, not expected time to success. |
| [Webster, Peham and Cohen 2026, Frozen Pinnacle](https://arxiv.org/html/2609.21249v1); RSA-2048 | R; Pinnacle factoring compilation | D/R; shifts, revised magic engine/CCZ | D; fixed degree-eight connectivity | D/Σ; circuit-noise model and inherited accounting | Eligible related follow-on: **+10–20 days after Pinnacle**. Sections II–V/App. A. Count as a related architecture variant, not an independent algorithm family. |

These are candidate points for a conditional audit, not completed reproduction results. In particular, bosonic bias, photonic execution and new qLDPC protocols need a faithful interface to the existing semantics and resource model; parameterizing the VM alone does not provide that interface.

The broad claim that almost all resource papers use GE2021’s circuit is not a safe selection premise. The corpus includes phase-arithmetic factoring, residue arithmetic and several prime-field and binary-field ECC implementations. Record circuit inheritance per row; use shared circuits to reduce audit effort without treating that reuse as evidence of missing algorithmic content.

### Pending checks, scope exclusions and related publications

| Source | Treatment and reason |
|---|---|
| [Kim et al. 2026, New quantum circuits for ECDLP](https://eprint.iacr.org/2026/106) | **Pending inclusion, outside the 26-entry census.** First received 23 January; latest of four revisions 26 May 2026. The primary abstract describes new affine/projective circuits and physical-qubit/runtime estimates. Full-text access failed during this screening, so QEC/hardware details remain U; do not infer them from secondary summaries or reuse superseded headline numbers. |
| [Nasir and Ahmad 2026, Evaluated uncertainty for resource estimation](https://arxiv.org/pdf/2610.10490v1) | Related conditional model-audit candidate, outside the census pending runtime/artifact inspection. V1, 7 October; Sections 3.2–3.6 reuse GE2021/Roetteler counts across surface-code cost models; Section 4 reports physical-footprint distributions. This does not establish a new full-program implementation. |
| [Gu et al. 2025, Elliptic-curve resource analysis on a two-dimensional lattice](https://arxiv.org/html/2510.23212v1) | Logical/geometry component. V1, 27 October; Sections II.3–V describe logical counts/depth and connectivity, without a complete physical footprint/runtime derivation located in this screening. |
| [Kawabata 2026, Cryoelectronics integration and resource estimation](https://arxiv.org/html/2601.03922v2) | Control/power component. V2, 3 May; Section IV reuses a Gidney2025 resource point as an integration baseline, not an independently optimized end-to-end Shor implementation. |
| [Chevignard, Fouque and Schrottenloher 2024](https://eprint.iacr.org/2024/222.pdf) | Keep as an algorithm dependency and possible logical audit. Its logical-space/Toffoli tradeoff is not by itself a complete hardware resource point. Gidney2025 supplies one downstream realization. |
| [Regev 2023](https://arxiv.org/abs/2308.06572) | Important alternative factoring algorithm; beyond a strictly Shor-family selection. Its algorithmic result alone is not a fully specified physical implementation. A future broader factoring survey should include concrete Regev implementations. |
| [Campbell et al. 2026, Compilation of key quantum primitives](https://arxiv.org/abs/2604.01376) | Relevant compiler/estimator comparison. The evaluated workloads are simulation and optimization; the simplified Shor illustration should not be promoted to an implemented full-scale Shor audit. |
| [Gheorghiu and Mosca, FGCS 162 (2025), 107480](https://doi.org/10.1016/j.future.2024.107480) | Resolved 19 October: *Quantum resource estimation for large scale quantum algorithms*. Sections 3.2/8 supply a conditional ECC model (R, D/R, D, Σ/R); Section 3.4 excludes a new RSA estimate. All six ECC rows in Table 2 match 2019 v2 Table II. Group with the existing family: **C** for model replay, **A** for faithful ECC implementation; unchanged benchmarks are not independent evidence. |

Small-number demonstrations, analog/QAOA/Schnorr factoring proposals, news summaries and generic qubit forecasts are outside this initial fault-tolerant Shor corpus. Their exclusion is about the selected scientific question, not the quality of the work.

## What FormalRV can currently reuse

The [audit guide](../../FormalRV/Audit/README.md), [compiler guide](../../compiler/README.md) and [VM guide](../../ftq_vm/README.md) distinguish source semantics, logical lowering, encoded operations and machine admission. Shared [arithmetic](../../FormalRV/Arithmetic/README.md) includes adders, lookups, modular arithmetic and cleanup obligations. Existing cases provide GE-style arithmetic, residue arithmetic, surface/yoked storage and selected high-rate code constructions.

The VM can account for declared gate, factory and decoder concurrency and classical, routing and preparation bandwidth. A faithful new machine still needs concrete code operations, allocations, causal dependencies and service contracts. Ideal stabilizer/surgery semantics do not prove an empirical decoder fit or physical fault tolerance. The OCaml VM is the executable evaluator of record; it is not itself a complete Lean proof of a quantum device.

The present three cases should also be reported with their actual boundaries:

| Existing case | Boundary material to the selection argument |
|---|---|
| [GE2021](../../FormalRV/Audit/GidneyEkera2021/README.md) | The guide records a VM-admitted schedule, while full-paper proof, noise and machine-alignment obligations remain separate. |
| [Gidney2025 current machine point](../../FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/README.md) | A counterfactual machine point and particular VM mode are used; factory services and physical-error assumptions remain conditional. Do not equate it to an unconditional validation of the title’s hardware budget. |
| [Cain–Xu2026](../../FormalRV/Audit/CainXu2026/README.md) | The current guide explicitly calls LP24 a stand-in for the selected time-efficient point’s rate-based code premise. It does not establish a faithful implementation of every paper architecture or of ECC. Under the current repository rule, no new audit should fill such a gap with a surrogate. |

This is why the claim should be “we expose and check cross-layer obligations across varied cases,” rather than “three cases prove support for every algorithm, QEC architecture and machine.” Current per-point evidence should take precedence over older aggregate status prose.

## Effort and recommended next cases

**Implementation decision, 17 October 2026.** The two selected additions are now [Pinnacle](../../FormalRV/Audit/Pinnacle/README.md) and [Beverland's gate-based surface-code RSA point](../../FormalRV/Audit/Beverland2022/README.md), using existing syntax. Pinnacle has an authored serial source family, generated logical program and checked sparse GB measurement components. Beverland has an authored parametric source, generated logical/ordinary-surface stages and checked Lean source-reuse equalities. Neither is a full-paper VM audit: Pinnacle's complete GB/memory/engine integration and Beverland's PSSPC transformation remain open, along with top-level proofs and complete machine inputs. The public Beverland sample supplies counts, not its original circuit trace; the user selected public evidence with missing inputs explicit. The estimates below remain initial planning ranges, not measured completion times or a claim that this implementation work closes them.

All numbers here are **planning judgments**, not measured productivity or quotations. One person-day means one experienced researcher/engineer working for a day. Assume existing arithmetic can be reused after checking register layout, ancillas, uncomputation and readout. Except for class C, estimates include a faithful conditional resource reconstruction, representative operation validation, a full-size run and a written gap ledger. They exclude new complete algorithm-correctness proofs, proving empirical noise laws, building a real-time decoder and inventing an unspecified fault-tolerant construction.

| Class | Expected effort per selected point | Meaning |
|---|---:|---|
| C | 3–8 person-days | Bounded component or author-model replay; not a complete paper audit |
| R | 10–20 | Substantial algorithm and backend reuse; explicit new inputs and source/model correspondence |
| E | 15–30 | Reused algorithm/code family with new scheduling, transport or service constraints |
| N | 30–60+ | New encoded-operation/architecture machinery; range depends on a successful feasibility prototype |
| A | 30–60+ | New ECC/arithmetic frontend with a familiar backend; semantic closure separately scoped |
| A+N / X | 40–80+ | New algorithm and architecture, or extensive distributed execution; research dependencies can make a fixed finish date indefensible |

Ranges for the recommended cases are decomposed below so they can be revised after the first prototype. Columns are additive; totals are person-days.

| Case | Evidence and exact input point | Program binding | New protocol and machine work | Runs, discrepancy analysis and report | Total |
|---|---:|---:|---:|---:|---:|
| **Zhou2025** | 2–4 | 4–8 | 6–12 | 3–6 | **15–30** |
| **Pinnacle2026** | 3–5 | 4–8 | 18–37 | 5–10 | **30–60** |
| **Jacinto2025/2026** | 2–4 | 3–5 | 7–14 | 3–7 | **15–30** |

**Zhou remains a strong later addition.** It retains familiar factoring arithmetic while testing transversal execution, atom movement and a different relation between gate depth and code cycles. Its O(1)-round transversal execution is not reproduced by the current parity-surgery lowering, so it is not the immediate choice under the user's constraint. A prototype should reproduce one arithmetic unit and its factory/movement demand under Tables 1–2, and establish whether delayed/correlated decoding can be represented faithfully before pricing the whole algorithm. [Sections III–IV](https://arxiv.org/html/2505.15907v1)

**Pinnacle is the active addition for QEC diversity.** Its parallel prime processing, accumulator reduction/uncomputation and input pipelining require new bindings beyond changing Gidney2025 parameters. After the first milestone, implement one processing-unit operation with its bridge, memory access and magic-engine supply. Preserve assumed reconfiguration and decoder timing as assumptions. A memory-code declaration alone is insufficient to establish executable logical operations. [Sections III–VI, especially VI.2.1](https://arxiv.org/html/2602.11457v2)

**Jacinto is the preferred third addition for system constraints.** A two-processor seam plus one factory/lookup pipeline should expose whether Bell-pair generation, routing, buffering and latency are charged consistently. Its author implementation provides a useful reconstruction starting point, while its explicit error-model limitations remain in the verdict. [Sections V–VI and Appendices I–K](https://arxiv.org/pdf/2504.08891v2)

**Beverland is the second active audit.** Appendix F's gate-based surface-code point uses GE2021 arithmetic without carry runways; Appendix D's PSSPC adds external synthesis ancillas, Clifford conjugation/elimination and fast-block packing. Existing primitives can express those operations, but a faithful transformation and physical layout remain work. The initial budget was **15–30 person-days** for a conditional resource reconstruction, excluding new general semantic proofs; this is an engineering estimate. [Current validation receipts](../../FormalRV/Audit/Beverland2022/Resource/Reports/Validation.md) distinguish successful logical/QEC generation and source bindings from PSSPC, missing machine services and VM admission. [Beverland v1, Appendices D–F](https://arxiv.org/pdf/2211.07629v1)

Pinnacle plus Beverland therefore has an initial planning range of **45–90 person-days**. The originally proposed Zhou/Pinnacle/Jacinto sequence was **60–120**. Multiple people can work in parallel, but shared compiler work, owner coordination and integration prevent simply dividing the calendar duration by headcount. No syntax extension is included as automatically authorized work.

For algorithmic breadth, replace the third RSA case with **Garn–Kan’s baseline binary-ECC point** or **Gouzien’s ECC case**. The former changes arithmetic while retaining surface-code machinery; the latter also introduces cat/repetition physics. Budget at least class A or A+N. Gouzien also has an RSA point (App. F, Table V), so it can be staged as hardware first, ECC later. [Garn–Kan](https://arxiv.org/html/2503.02984v1), [Gouzien et al.](https://arxiv.org/pdf/2302.06639)

Before committing to a full implementation, spend **2–5 days per shortlisted paper** on a representative operation and an input/gap ledger, included in the ranges above. The gate is concrete: can the paper’s own logical operation, code family and machine service be represented without a substitute? If not, retain the paper in the coverage table and report the missing construction. This is a feasibility gate, not a reason to erase difficult papers from the eligible set.

### Compute cost

Existing run records separate reconstruction effort from replay cost. The new audits also expose compiler scalability costs before a complete replay is available. These observations are not forecasts for new architectures:

| Existing artifact | Recorded time and memory | Evidence |
|---|---|---|
| GE2021 regeneration | About 25 minutes, 9 GB | [Paper guide, reproduction section](../../FormalRV/Audit/GidneyEkera2021/README.md) |
| Gidney2025 current point | QEC about 2.5 min/0.7 GB; listing 4 min/2 GB; VM 5 min/6 GB | [Point recipe](../../FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/README.md) |
| Cain–Xu large artifact | Compile about 13 min/10 GB; an initial modular-exponentiation VM traversal took 46 min | [Paper guide](../../FormalRV/Audit/CainXu2026/README.md); this traversal is not an entire successful replay |
| Pinnacle banked QEC attempt, 19 October | 6,700.56 s wall / 6,622.36 s sampled CPU; 2.25 GB peak private memory | [Validation receipt](../../FormalRV/Audit/Pinnacle/Resource/Reports/Validation.md). All six required generic Jones bounds pass; preparation is reused on the source-record retry. Natural refusal at a `pnLoop1` selected address, no QEC output or VM result. |
| Beverland expanded PSSPC attempt, 19 October | 3,600.28 s wall; 3.24 GB combined peak working memory | [Validation receipt](../../FormalRV/Audit/Beverland2022/Resource/Reports/Validation.md). Transformation completes; final assembly reaches the one-hour cap, no expanded stage or VM result. |

The two new rows are single bounded attempts, not total compute spent or successful replay prices. They ran concurrently, so these are diagnostic costs rather than controlled speed comparisons. Pinnacle's natural refusal did not reach its three-hour cap; Beverland reached its one-hour cap. Both audits remain **37.5% (3/8 delivery milestones), change 0 percentage points**; these timings do not imply a percentage of effort remaining.

The code map also records roughly 30 GB for some full Cain–Xu replays. Start with one large replay at a time on a 32–64 GB host and measure each new prototype. No compute-dollar estimate is justified without a chosen host/rate and actual run profile. A complete new semantic proof has a different cost profile from a resource replay.

## Supplementary table and figure design

Use the two literature tables as the first supplementary coverage table, with the exact version and benchmark attached to each selected row. Before submission, expand the schedule/success cell into separate fields for placement/routing, factories, decoder/feedforward, error budget and retries, and replace unresolved cells with exact source locators or explicitly retained gaps. Artifact status must distinguish a circuit, an estimator, a simulator, generated schedules and proof artifacts.

For a companion figure, redraw the sourced data rather than treating a timeline of qubit counts as directly comparable. Use separate RSA and ECC panels, explicit key sizes/curves, physical footprint against runtime, and markers for QEC/hardware family and audit status. Preserve these distinctions:

- First-preprint year versus journal year; related papers versus independent implementations.
- Processor qubits versus external memory, optical generators/delay lines, factory-only counts and total machine footprint.
- Single-run latency versus expected success time versus amortized throughput over many keys.
- Original published estimates versus another paper’s recosting of the algorithm.
- Different code-cycle/reaction times, error assumptions and connectivity.

Do not synthesize missing coordinates or use a different code as a stand-in. A point with an unresolved resource denominator belongs in the table until it can be plotted honestly.

Suggested manuscript wording, to use only after the selection and corresponding audits are actually carried out:

> We select case studies from a dated survey of resource estimates for cryptographically relevant Shor-family workloads. Eligibility requires a traceable path, directly or through cited constructions, from a specified logical computation through fault-tolerant operations to quantitative physical resource claims. We record missing interfaces and public-artifact limitations explicitly. Within this set, we select complementary arithmetic, error-correction and hardware organizations under a fixed audit budget. Our conclusions identify which claims are checked and which remain conditional; they do not assert coverage of every architecture.

The present three were initially chosen for familiarity, according to the discussion motivating this survey. Describe the new rule as an explicit refinement of the study design, rather than retrospectively claiming it was the original selection method.

## Search record and completion boundary

The search was performed on 17 October 2026, with **2021–17 October 2026** as the recent interval, plus all historical figure entries. It combined the Oratomic figure/reference list, reference following from major estimates, and targeted searches for RSA/ECC physical resource estimation, including papers appearing after Oratomic. Journal and first-preprint dates were kept separate; architecture follow-ons remain separate publications but related families.

Representative executed queries included:

- `Oratomic Cain Xu 2026 Shor resource estimation factoring figure`
- `Shor resource estimation RSA 2048 2026 2025 2024 Gouzien Sangouard Chamberland Webster`
- `site.arxiv.org quantum factoring 2026 Pinnacle Webster Berent`
- `site.arxiv.org "factoring" "resource estimates" "2024"`
- `site.arxiv.org "Shor" "resource estimation" "2025"`
- `"fault-tolerant" "Shor" "2024" "resource estimates"`

Conclusions rely on primary papers, publisher texts and author-linked artifacts. Author software was located where linked but not executed in this screening. Exact URLs and section/table locators appear with each row. Version-sensitive examples include Pinnacle v2, Jacinto v2 and Babbush v2. The 19 October follow-up resolved Dallaire-Demers v2 and the Gheorghiu–Mosca journal study. [Dallaire-Demers v2](https://arxiv.org/pdf/2508.14011v2) (25 March 2026), Table 5, changes the 256-bit low-width point to w=1, 2,073 logical qubits and 141,721,438,208 T gates; [v1, Appendix B](https://arxiv.org/pdf/2508.14011v1) reported w=20, 2,124 and 7,803,916,040. The 2025 Gheorghiu–Mosca ECC benchmarks numerically overlap the 2019 v2 table and remain in the same study entry. These checks resolve version/scope questions, not program or VM admission.

The 19 October omission check used the official arXiv API query `cat:quant-ph AND (ti:Shor OR abs:"RSA-2048" OR abs:ECDLP OR ti:cryptanalysis) AND submittedDate:[202501010000 TO 202610172359]`, with `start=0`, `max_results=200` and descending submission-date order. The [reproducible query URL](https://export.arxiv.org/api/query?search_query=cat%3Aquant-ph%20AND%20%28ti%3AShor%20OR%20abs%3A%22RSA-2048%22%20OR%20abs%3AECDLP%20OR%20ti%3Acryptanalysis%29%20AND%20submittedDate%3A%5B202501010000%20TO%20202610172359%5D&start=0&max_results=200&sortBy=submittedDate&sortOrder=descending) returned HTTP 200, **50 total results and 50 returned records**, confirmed at 2026-10-19 09:50:29 UTC. No export was saved. Titles were screened and selected primary papers inspected, alongside targeted RSA/ECC searches; this added Yu–Liu and identified the pending/component entries above. The narrower 2025–cutoff query does not change the survey's 2021–cutoff recent interval. Its term/category restrictions miss relevant studies, and a submission-date filter does not freeze later revisions.

This is **not yet an exhaustive systematic review**: complete retrieval for that narrow query is not complete literature coverage or full-text screening of all returned records, and no complete forward-citation closure was performed. Before describing the corpus as “all recent papers,” broaden and archive the bibliographic searches, reconcile versions, and have a second reader check inclusion decisions and claimed omissions. The result rejects an exclusive three-paper criterion and defines a fair screening rule. The subsequent Pinnacle implementation is tracked in its own audit guide; its partial milestone must not be described as a completed new paper audit. The ResourceVC manuscript carries a representative main table and a supplementary coverage table, with related publications grouped explicitly.
