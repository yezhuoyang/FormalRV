# Why schedule-derived noise: the literature behind the `.noise` formalism

[Stim export design](STIM_LER_EXPORT.md) · [Logical noise by location](LOGICAL_NOISE_LOCATIONS.md) ·
[Conventions](../reference/CONVENTIONS.md)

The exporter computes every error probability from a few measurable hardware parameters and the compiled
schedule's real durations (STIM_LER_EXPORT.md, section 3). This page records why that construction is
sound, where the literature qualifies it, and which parameters each platform needs. Numbers carry their
source as `[n]`; values marked **(derived)** are arithmetic on cited inputs, not figures from the papers.
The references were checked against their arXiv, DOI or Crossref records on 2026-11-04.

## 0. Summary

1. The formalism follows the standard construction: Markovian (Lindblad) dynamics, Pauli twirling, then Stim [27]. Google's own error budgets do the same thing per qubit: Kraus channels for T1, Tφ, readout, heating and crosstalk, reduced to Pauli+leakage channels by a generalised PTA [29].
2. The T1/T2 mapping reproduces Ghosh–Fowler–Geller Eq. 10 exactly [5]. For amplitude damping, the PTA is accurate [12, 13] or pessimistic [7, 8].
3. The weak points are non-Markovian dephasing (1/f and quasi-static noise give Gaussian decay [4, 49]), coherent errors (the PTA *underestimates* them at small distance [12, 13]), leakage, correlated crosstalk, and **continuous loss**, which no Pauli rate can express.
4. Idle time during measurement, reset and transport is a large measured contributor on every platform with data (§2.3). This is why idle probabilities must come from the compiled schedule's real time and not from "per layer" constants.
5. One literature-driven correction: "burst rate × runtime" cannot be a failure *probability* for multi-day runs. Google measures about 1 burst per hour [29] (§4.3).

## 1. Justification chain

| # | Step | Precise claim (source) | Does a Pauli model over- or under-estimate? |
|---|---|---|---|
| 1 | Markovian dynamics → Lindblad generator | Generators of completely positive semigroups have Lindblad/GKS form [1, 2]. Assumption: the bath is memoryless on the time scale of a window. | n/a (this is the modelling assumption) |
| 2 | Pauli–Lindblad rates compose exactly | Sparse Pauli–Lindblad (SPL) model: L(ρ)=Σ_k λ_k(P_kρP_k−ρ). The channel is a product of Pauli channels with w_k=(1+e^{−2λ_k})/2, and log f = −2Mλ [3]. Pauli generators commute, so integrated weights add exactly even when the rates vary in time. Our per-qubit X/Y/Z rates are the weight-1 SPL model. [3] fits weight-2 terms on connected pairs for crosstalk. | Exact within the model |
| 3 | T1/T2 → PTA | PTA of amplitude plus phase damping: p_X=p_Y=(1−e^{−t/T1})/4, p_Z=(1−e^{−t/T2})/2−(1−e^{−t/T1})/4, with "t the operation time" [5]. Our rates give Pauli fidelities f_X=f_Y=e^{−t/T2} and f_Z=e^{−t/T1}, which is the same channel at every t **(derived)**. T2≤2T1 follows from 1/T2=1/(2T1)+1/Tφ [4]. | **Accurate or pessimistic.** "Excellent agreement" on a stabilizer circuit [6]. Pessimistic for d=3 surface codes [7]. Overestimates logical error 2–3× on the 5-qubit code [8]. Same threshold as exact amplitude damping (≈39%) in tensor-network surface-code simulations [13]. "Practically equivalent … up to second order" on Steane [12]. |
| 4 | "Honest" approximations | An honest approximation must not overstate how well the channel preserves information [9, 10]. Adding Clifford channels and Pauli measurements improves on plain Pauli for non-unital noise [11]. The PTA is not honest by construction. In [13] the honest Pauli approximation gave a pessimistic threshold (21% vs 39%). | Honest approximations over-estimate by design |
| 5 | Linear-in-time idle accumulation | Holds for white (Markovian) noise. **Fails for 1/f noise**: "the phase decay function is itself a Gaussian", exp[−(t/T_φ,G)²] [4]. Silicon dephasing is 1/f "over seven decades" [49]. The dominant transmon decoherence in [28] was low-frequency flux noise, suppressed with XY-4 DD. Echo/CPMG filters have zero weight at ω=0 [4]. Interval-optimised CPMG/XY4 come close to the best DD sequences [23]. | With T2* fitted at 1/e, a linear model **over**-estimates short idles (t/T > (t/T)² for t<T) **(derived)**. It misses temporal correlation, and correlated or heavy-tailed rotations can defeat QEC [22]. Use T2 under the DD actually run, and charge the DD pulses' own errors. |
| 6 | Coherent errors (over-rotation, ZZ) | Coherent errors cause the gap between average (RB) and worst-case error [16]. The PTA **underestimates** coherent logical error: "very bad approximation" on Steane [12]. About 10¹⁰ too low at θ=0.005π, lattice width W=5 [13]. Mitigations: randomized compiling turns noise into stochastic Pauli noise, and RB then measures its worst case [14]. Demonstrated on hardware [15]. Syndrome measurement "decoheres errors" [17]. At large d the surface-code logical noise is well approximated by Pauli noise [18]. Coherent parts vanish beyond certain distance/concatenation [19]. Becomes increasingly incoherent if strength falls as 1/d [20]. In diamond norm, unitary noise is corrected better than dephasing [21]. | **Under**-estimates without twirling at small d. Acceptable if the target hardware twirls (RC/Pauli frame) or d is large. |
| 7 | Gate error = RB infidelity | RB measures the average infidelity r of the twirled channel [14, 16]. F_avg relates to entanglement fidelity [24], so a depolarizing parameter is p=(d+1)r/d: **1.5r for 1Q and 1.25r for 2Q** **(derived)**. If p=r is plugged into DEPOLARIZE, the model underestimates. | Correct only with the conversion and with twirling |
| 8 | Measurement / reset | SD6/SI1000 use a bit flip before Z measurement (MZ) and after reset (InitZ) [26]. Bermudez et al. set the flip probability to the measured measurement/reset infidelity [33]. Readout photons dephase other qubits: measurement-induced dephasing [25], with residual-photon rate Γ_φ=η·4χ²n̄/κ [4]. | Pauli flips are standard. Spectator dephasing must be added explicitly. |
| 9 | Erasure / loss | Erasure conversion (Yb): "98% of errors" become erasures, and the surface-code threshold goes from 0.937% to 4.15% [43]. Mid-circuit erasure detection [44]. Superconducting erasure qubits [32]. Rydberg leakage and atom loss detected and converted to Pauli ZZ/XX [42]. | Treating a *heralded* erasure as a Pauli error over-estimates (thresholds rise [43]). An *undetected* loss is not i.i.d. Pauli at all **(derived)**. |
| 10 | Correlated bursts | Cosmic-ray quasiparticle bursts cause "chip-wide failure" [30]. In repetition codes up to d=29, correlated events occur "roughly once per hour" (≈3×10⁹ cycles) and decay in ≈400–700 µs [29]. | Not a Pauli process. It is a time-local, chip-wide rate increase. |

## 2. Platforms

### 2.1 Parameters papers quote (current values)

| Platform | Coherence | Gates | Measurement / reset | Movement / route |
|---|---|---|---|---|
| Transmons | T1 68 µs, T2,CPMG 89 µs [29]. Older device: 20/30 µs [28]. | CZ 42 ns [29]. CZ 2.8e-3, 1Q 6.2e-4 (72-qubit) [29]. | Readout 0.8e-2, reset 1.5e-3 [29]. Measurement 500 ns, reset 160 ns, cycle 921 ns [28]. Cycle 1.1 µs [29]. | None (fixed couplers) |
| Trapped ions (QCCD [38]) | T2 2 s (ground-state qubit) [33]. T1 "several minutes" [35]. | 2Q 1.84e-3, 1Q 2.5e-5 [35]. 2Q leakage 3.9e-4 [35]. | SPAM 1.6e-3 [35]. Measurement 400 µs, re-cooling 400 µs, reset 50 µs (then current) [33]. Measurement crosstalk 4.5e-6 [35]. | Transport ≈60% of circuit time [35]. Split/merge 80 µs, segment 5 µs, junction 100–120 µs, heating +0.1 quanta per split/merge and +0.01 per segment [34]. Separation/merge 80 µs, 6 axial phonons [33]. |
| Neutral atoms | T2>1 s, effective 1–2 s with DD [39]. 12.6 s coherence; trap lifetime 23 min [46]. T2* ~4 ms ([42], quoting [45]). | CZ 99.5% on 60 atoms in parallel [40]. CZ 99.3–99.5%, 270 ns. 1Q local 99.912%, global ~99.99% [39]. | Readout ~99.8%, 500 µs imaging [39]. Imaging survival 99.98952% [46]. | ~200 µs per move, transfer ≲0.1% (dephasing + loss) [39]. t=√(6l/a_p), a_p=0.02 µm/µs², trap transfer 50 µs [41]. |
| Silicon spins | T2* 120 µs, T2 28 ms [50]. 20 µs coherence, 1/f noise [49]. | 2Q 99.5%, 1Q 99.8% [48]. 1Q/2Q >99.5% (GST) [47]. | Device-specific (not verified here) | Shuttling spin flip "well below 0.01% per hop" [51] |
| Photonic (FBQC) | Fibre delay 0.2 dB/km (4.5%/km). Light speed 0.2 m/ns [53], so ≈5 µs/km **(derived)**. | Fusion 99.22%, HOM 99.50% [54] | SPAM 99.98% [54] | Loss tolerance 10.4% per fusion [52]. >2% plus fibre loss [53]. Interconnect 99.72% excluding loss [54]. |

### 2.2 Mapping onto the formalism, and what it cannot express

| Platform | Idle rates | Busy, discrete, counters | Spectator / route / burst | **Cannot express yet** |
|---|---|---|---|---|
| Transmons | relax T1,T2(under DD) | Converted RB depolarizing per gate. MZ/InitZ flips. Readout T1 decay as a busy-window rate. | Measurement-induced dephasing on unmeasured qubits [25, 4]. No routes. Burst = chip-wide T1 collapse [30]. | Leakage (5% + 1% of the 1/Λ budget [29]; Λ saturates near 1 without leakage removal [29]). CZ crosstalk (11% [29]; correlated errors ≈17% [29]) needs weight-2 spectator Pauli terms [3]. TLS drift. |
| Ions | r_Z=Γ_d/2 (dephasing) [33], small T1 term | MS-gate depolarizing. Counter n̄ raises gate error [34]. Re-cooling resets n̄. | Measurement/reset crosstalk [35]. Route = transit dephasing over latency, plus heating k per split/merge, plus k·(segments ∝ latency) [34]. | Gate error quadratic in n̄ (1.2n̄²+1.4n̄ term [33]). Leakage [35]. Ion loss/reordering from background gas [35]. Multi-ion MS correlated errors (5-qubit model [33]). |
| Neutral atoms | relax with T2 under DD [39] | Biased CZ channel (ZZ after conversion [42]). Heralded erasure [43]. | Imaging decoherence ≲0.1% per 500 µs on spectators [39]. Route = transfer ≲0.1% + idle over latency [39]. | **Continuous loss** (trap lifetime [46]). DD-pulse error, which dominates logical idling [39], unless DD is compiled as gates. Undetected loss. Rydberg leakage [42]. |
| Spins | Exponential T2 is a poor fit (1/f [49]) | RB gates. Slow readout means a long idle window. | Crosstalk/idle on neighbours [47]. Route = per-hop shuttle error × hops ∝ latency [51]. | Gaussian dephasing (needs rate ∝ time since last echo, a counter) and its temporal correlation [22]. Valley leakage (not verified here). |
| Photonic | None (photons do not dephase in fibre; loss dominates) | Fusion = measurement with erasure + Pauli [52] | Route = delay/switch. Loss 1−(1−p_baseline)(1−p_clock)^N, N = time bins in fibre [53]. | **Loss per unit waiting time** as a first-class rate. Fusion as an operation kind. Resource-state generation. |

### 2.3 Evidence that idle during measurement, reset or transport matters

- **Google 2023:** "CZ error and data qubit decoherence during measurement and reset are dominant contributors" to the d=5 budget. Data qubits run DD while they wait [28].
- **Google 2024 (Table S4):** data-qubit idle error 0.9e-2 per cycle, **20% of the 1/Λ budget**. CZ is 41%, CZ crosstalk 11%, readout 11%, 1Q 9% [29].
- **Quantinuum H2:** transport averages 60% of circuit time. Memory error is "the dominant contribution" to transport-1Q RB (2.2e-4). The effective 2Q error adds twice that term [35].
- **Neutral atoms:** movement has "essentially no fidelity cost (other than time overhead)" [39]. However, logical idling costs ~1% per step, mostly from the DD Raman pulses, and data decoherence is ~4% over the whole circuit [39]. Xu et al. fold rearrangement idle into the gate error, p_g→p_g+3p_i [41].
- **Trapped-ion model:** idle periods explicitly include reconfiguration, spectator gates, and ancilla measurement and re-cooling [33].

## 3. Standard models as special cases

**Conversion rule.** A per-layer Pauli channel (p_X,p_Y,p_Z) for an idle of nominal duration τ becomes rates r_X=(ln f_X−ln f_Y−ln f_Z)/(4τ) (and cyclically), with f_X=1−2(p_Y+p_Z). For DEPOLARIZE1(p) this gives r=−ln(1−4p/3)/(4τ)≈p/(3τ) per Pauli **(derived)**. The pipeline then charges r×(real idle time) from the schedule. A per-layer model hides the layer durations; the conversion exposes them.

| Model | Its rule | As a special case |
|---|---|---|
| Uniform depolarizing / SD6 [26] | 1Q, CX, idle, measurement flip and init flip all at p | Idle rate from τ_layer. Discrete DEPOLARIZE1/2(p), MZ(p), InitZ(p). It implicitly assumes measurement takes one layer. |
| SI1000 [26] | 1Q p/10, CZ p, MZ 5p, InitZ 2p, Idle p/10, ResonatorIdle 2p. Measurement/reset are "an order of magnitude longer than other gates". Cycle ≈1000 ns. | Idle rate r_L from (p/10, τ_L), plus a **spectator rule during measurement/reset** with rate r_M−r_L from (2p, τ_M). The rate ratio is r_M/r_L≈20τ_L/τ_M. With τ_L=42 ns [29] and τ_M=660 ns [28] this is ≈1.3 **(derived)**, so SI1000 is close to a constant idle rate. |
| Google error budget [28, 29] | Per-qubit Kraus channels (T1, Tφ, heating, readout/reset, leakage, crosstalk) → generalised PTA → Pauli+ | Same pipeline, without leakage and crosstalk. Those are the two missing extensions. |
| Bermudez 2017 [33] | Idle phase flip p_d=½(1−e^{−Γ_d t_I}). MS depolarizing (1-, 2- or 5-qubit). Measurement/reset flips at the measured infidelity. Transport phonon kicks feed MS error. | r_Z=Γ_d/2, r_X=r_Y=0 (exact). Counter n̄ incremented by routes and reset by re-cooling. The quadratic n̄ term needs a polynomial counter law. |
| Murali 2020 [34] | F=1−Γτ−A(2n̄+1), A∝N/ln N. Split/merge +0.1 quanta, move +0.01 per segment. No idle decoherence. | Busy rate Γ over the gate duration plus counter term. Idle rate 0. Route heating = per-route constant + slope × latency (only if latency ∝ segments). |
| Trout 2018 [37] | "Physically motivated Pauli error model" with gate imperfections and ion heating | Discrete Pauli channels plus counter |
| Bluvstein 2024 [39] | Stim "Pauli-channel noise model with approximate experimental error rates". T2=2 s in estimates. | Discrete channels plus relax T2. Route = transfer channel. |
| Xu 2024 [41] | p_i(n)=t_rearrange(n)/T_c × p_g/0.005, T_c=10 s, added as p_g+3p_i | Idle rate p_g/(0.005·T_c) over the route latency. They charge it to the gate; we charge it to the idle window. Their scaling with p_g is an assumption ("can improve together with the gate error") and not physics. |
| Cong 2022 [42] | Rydberg decay and leakage detected, then converted to Pauli ZZ. Atom loss detected, then replaced (XX/ZZ). T2 ~1 s with DD. | Biased 2Q Pauli after CZ, heralded erasure, relax. Leakage before conversion is phase 2. |

## 4. What this asks of the formalism

### 4.1 Minimal parameter set per platform

- **Transmons:** T1 and T2 *under the DD used*; RB r_1Q and r_2Q (converted, §1 row 7); readout assignment error and reset error; durations of gates, measurement and reset; measurement-induced spectator dephasing rate; burst rate and burst duration.
- **Ions:** T2 (and T1); r_1Q; p0 and A for the 2Q gate versus n̄; heating per split/merge and per unit transport time; re-cooling time and final n̄; SPAM; measurement/reset crosstalk.
- **Neutral atoms:** T2 under DD; per-DD-pulse error; CZ error with its Z bias and erasure fraction; transfer error per route; imaging spectator dephasing; **trap-loss rate**; readout error and survival.
- **Spins:** T2* *and* T2,echo with the noise exponent; gate errors; readout time and error; shuttle error per hop or per unit time.
- **Photonic:** loss per unit delay time; baseline loss; fusion erasure and Pauli rates.

### 4.2 Extensions worth adding (in priority order)

1. **Continuous loss/erasure rate** r_E per idle or route window, flagged heralded or unheralded. Survival e^{−∫r_E} composes exactly like the Pauli weights. Needed for photonic delays [53], atom trap lifetime [46] and ion loss [35]. Implemented (2026-11-05): `erase p per D heralded|unheralded` in idle, busy and spectator rules; the neutral-atom preset uses it for the trap lifetime.
2. **Weight-2 spectator Pauli terms** (SPL [3]) for CZ crosstalk and ZZ coupling: 11–17% of Google's budget [29].
3. **Burst as a time-local state** (a chip-wide rate multiplier for ≈0.5 ms [29]) in place of a single program-level probability.
4. **Polynomial counter laws**, so gate error can include the n̄² term of [33].
5. **Dephasing tied to time since the last echo** (a counter) for Gaussian dephasing [4, 49]. State the remaining temporal-correlation gap [22] explicitly.
6. Leakage (already planned for phase 2). The evidence that it matters is in [29, 31, 35].

### 4.3 Choices the literature contradicts or qualifies

- **Program-level burst = rate × runtime.** At ≈1 per hour [29], a 5-day run sees ≈120 bursts **(derived)**. A product rate × runtime is then ≫1 and cannot be a failure probability. Model it as the number of bursts times the per-burst logical failure probability, with the latter from a time-local window.
- **"Gate error = RB infidelity"** needs the (d+1)/d factor, and it is conservative only under twirling [14, 16]. Otherwise state a coherent-error caveat at small d [12, 13].
- **T2 choice:** a Ramsey T2* with linear accumulation misrepresents 1/f platforms [4, 49]. Use T2 under the DD actually compiled, and charge the DD pulses [39].
- **No-geometry route rule:** this is consistent with the literature only if the route's declared latency already encodes distance (transport time [34], t=√(6l/a_p) [41]; zone-and-junction compilers such as TISCC [36]). Heating per segment [34] must be expressed as a per-route constant plus a slope in latency.
- **Erasure as Pauli:** this is conservative for heralded erasure [43]. It is *not* conservative for undetected loss.

## 5. References

- [1] G. Lindblad, "On the generators of quantum dynamical semigroups", Commun. Math. Phys. 48, 119 (1976), DOI 10.1007/BF01608499 (Crossref; no arXiv).
- [2] V. Gorini, A. Kossakowski, E.C.G. Sudarshan, "Completely positive dynamical semigroups of N-level systems", J. Math. Phys. 17, 821 (1976), DOI 10.1063/1.522979 (Crossref).
- [3] E. van den Berg, Z. Minev, A. Kandala, K. Temme, "Probabilistic error cancellation with sparse Pauli–Lindblad models on noisy quantum processors", Nat. Phys. (2023), DOI 10.1038/s41567-023-02042-2, arXiv:2201.09866.
- [4] P. Krantz, M. Kjaergaard, F. Yan, T. Orlando, S. Gustavsson, W. Oliver, "A quantum engineer's guide to superconducting qubits", Appl. Phys. Rev. 6, 021318 (2019), arXiv:1904.06560.
- [5] J. Ghosh, A. Fowler, M. Geller, "Surface code with decoherence: an analysis of three superconducting architectures", PRA 86, 062318 (2012), arXiv:1210.5799.
- [6] M. Geller, Z. Zhou, "Efficient error models for fault-tolerant architectures and the Pauli twirling approximation", PRA 88, 012314 (2013), arXiv:1305.2021.
- [7] Y. Tomita, K. Svore, "Low-distance surface codes under realistic quantum noise", PRA 90, 062320 (2014), arXiv:1404.3747.
- [8] A. Katabarwa, M. Geller, "Logical error rate in the Pauli twirling approximation", Sci. Rep. 5, 14670 (2015), DOI 10.1038/srep14670 (Europe PMC record; no arXiv ID found).
- [9] E. Magesan, D. Puzzuoli, C. Granade, D. Cory, "Modeling quantum noise for efficient testing of fault-tolerant circuits", PRA 87, 012324 (2013), arXiv:1206.5407.
- [10] D. Puzzuoli, C. Granade, H. Haas, B. Criger, E. Magesan, D. Cory, "Tractable simulation of error correction with honest approximations to realistic fault models", PRA 89, 022306 (2014), arXiv:1309.4717.
- [11] M. Gutiérrez, L. Svec, A. Vargo, K. Brown, "Approximation of realistic errors by Clifford channels and Pauli measurements", PRA 87, 030302 (2013), arXiv:1207.0046 (arXiv title: "…real error channels…").
- [12] M. Gutiérrez, C. Smith, L. Lulushi, S. Janardan, K. Brown, "Errors and pseudothresholds for incoherent and coherent noise", PRA 94, 042338 (2016), arXiv:1605.03604.
- [13] A. Darmawan, D. Poulin, "Tensor-network simulations of the surface code under realistic noise", PRL 119, 040502 (2017), arXiv:1607.06460.
- [14] J. Wallman, J. Emerson, "Noise tailoring for scalable quantum computation via randomized compiling", PRA 94, 052325 (2016), arXiv:1512.01098.
- [15] A. Hashim et al. (14 authors), "Randomized compiling for scalable quantum computing on a noisy superconducting quantum processor", PRX 11, 041039 (2021), arXiv:2010.00215.
- [16] R. Kueng, D. Long, A. Doherty, S. Flammia, "Comparing experiments to the fault-tolerance threshold", PRL 117, 170502 (2016), arXiv:1510.05653.
- [17] S. Beale, J. Wallman, M. Gutiérrez, K. Brown, R. Laflamme, PRL 121, 190501 (2018), arXiv:1805.08802 (arXiv title "Coherence in quantum error-correcting codes"; journal title not checked).
- [18] S. Bravyi, M. Englbrecht, R. König, N. Peard, "Correcting coherent errors with surface codes", npj Quantum Inf. 4, 55 (2018), arXiv:1710.02270.
- [19] D. Greenbaum, Z. Dutton, "Modeling coherent errors in quantum error correction", Quantum Sci. Technol. 3, 015007 (2018), arXiv:1612.03908.
- [20] J. Iverson, J. Preskill, "Coherence in logical quantum channels", New J. Phys. 22, 073066 (2020), arXiv:1912.04319.
- [21] E. Huang, A. Doherty, S. Flammia, "Performance of quantum error correction with coherent errors", PRA 99, 022313 (2019), arXiv:1805.08227.
- [22] B.D. Clader, C. Trout, J. Barnes, K. Schultz, G. Quiroz, P. Titum, "Impact of correlations and heavy tails on quantum error correction", PRA 103, 052428 (2021), arXiv:2101.11631.
- [23] N. Ezzell, B. Pokharel, L. Tewala, G. Quiroz, D. Lidar, "Dynamical decoupling for superconducting qubits: a performance survey", PR Applied 20, 064027 (2023), arXiv:2207.03670.
- [24] M. Nielsen, "A simple formula for the average gate fidelity of a quantum dynamical operation", Phys. Lett. A 303, 249 (2002), arXiv:quant-ph/0205035.
- [25] J. Gambetta et al. (9 authors), "Qubit-photon interactions in a cavity: measurement-induced dephasing and number splitting", PRA 74, 042318 (2006), arXiv:cond-mat/0602322.
- [26] C. Gidney, M. Newman, A. Fowler, M. Broughton, "A fault-tolerant honeycomb memory", Quantum 5, 605 (2021), arXiv:2108.10457 (noise tables read from the ar5iv HTML).
- [27] C. Gidney, "Stim: a fast stabilizer circuit simulator", Quantum 5, 497 (2021), arXiv:2103.02202.
- [28] R. Acharya et al. (157 authors), "Suppressing quantum errors by scaling a surface code logical qubit", Nature 614 (2023), DOI 10.1038/s41586-022-05434-1, arXiv:2207.06431.
- [29] R. Acharya et al. (249 authors), "Quantum error correction below the surface code threshold", Nature 638, 920 (2025), arXiv:2408.13687 (Table S4 read from the arXiv HTML).
- [30] M. McEwen et al. (53 authors), "Resolving catastrophic error bursts from cosmic rays in large arrays of superconducting qubits", Nat. Phys. 18, 107 (2022), arXiv:2104.05219 (rates in the full text not verified).
- [31] M. McEwen et al. (50 authors), "Removing leakage-induced correlated errors in superconducting quantum error correction", Nat. Commun. 12, 1761 (2021), arXiv:2102.06131.
- [32] A. Kubica, A. Haim, Y. Vaknin, F. Brandão, A. Retzker, "Erasure qubits: overcoming the T1 limit in superconducting circuits", PRX 13, 041022 (2023), arXiv:2208.05461.
- [33] A. Bermudez et al. (15 authors), "Assessing the progress of trapped-ion processors towards fault-tolerant quantum computation", PRX 7, 041061 (2017), arXiv:1705.02771.
- [34] P. Murali, D. Debroy, K. Brown, M. Martonosi, "Architecting noisy intermediate-scale trapped ion quantum computers", ISCA 2020, arXiv:2004.04706.
- [35] S. Moses et al. (96 authors), "A race-track trapped-ion quantum processor", PRX 13, 041052 (2023), arXiv:2305.03828.
- [36] T. LeBlond, J. Lietz, C. Seck, R. Bennink, "TISCC: a surface code compiler and resource estimator for trapped-ion processors", SC-W 2023, arXiv:2311.10687 (its abstract gives no noise model; a compiler precedent only).
- [37] C. Trout, M. Li, M. Gutiérrez, Y. Wu, S.-T. Wang, L. Duan, K. Brown, "Simulating the performance of a distance-3 surface code in a linear ion trap", DOI 10.1088/1367-2630/aab341 (New J. Phys., inferred from the DOI), arXiv:1710.01378.
- [38] J. Pino et al. (12 authors), "Demonstration of the trapped-ion quantum CCD computer architecture", Nature 592, 209 (2021), arXiv:2003.01293.
- [39] D. Bluvstein et al. (21 authors), "Logical quantum processor based on reconfigurable atom arrays", Nature (2024), DOI 10.1038/s41586-023-06927-3, arXiv:2312.03982.
- [40] S. Evered et al. (15 authors), "High-fidelity parallel entangling gates on a neutral-atom quantum computer", Nature 622, 268 (2023), arXiv:2304.05420.
- [41] Q. Xu, J.P. Bonilla Ataides, C. Pattison, N. Raveendran, D. Bluvstein, J. Wurtz, B. Vasić, M. Lukin, L. Jiang, H. Zhou, "Constant-overhead fault-tolerant quantum computation with reconfigurable atom arrays", Nat. Phys. 20, 1084 (2024), arXiv:2308.08648.
- [42] I. Cong, H. Levine, A. Keesling, D. Bluvstein, S.-T. Wang, M. Lukin, "Hardware-efficient, fault-tolerant quantum computation with Rydberg atoms", PRX 12, 021049 (2022), arXiv:2105.13501.
- [43] Y. Wu, S. Kolkowitz, S. Puri, J. Thompson, "Erasure conversion for fault-tolerant quantum computing in alkaline earth Rydberg atom arrays", Nat. Commun. 13, 4657 (2022), arXiv:2201.03540.
- [44] S. Ma et al. (10 authors), "High-fidelity gates with mid-circuit erasure conversion in a metastable neutral atom qubit", Nature 622, 279 (2023), arXiv:2305.05493.
- [45] D. Bluvstein et al. (12 authors), "A quantum processor based on coherent transport of entangled atom arrays", Nature 604, 451 (2022), arXiv:2112.03923.
- [46] H. Manetsch, G. Nomura, E. Bataille, K. Leung, X. Lv, M. Endres, "A tweezer array with 6100 highly coherent atomic qubits", Nature 647, 60 (2025), arXiv:2403.12021.
- [47] X. Xue et al. (7 authors), "Computing with spin qubits at the surface code error threshold" (arXiv title), Nature 601, 343 (2022), arXiv:2107.00628.
- [48] A. Noiri et al. (7 authors), "Fast universal quantum control above the fault-tolerance threshold in silicon", Nature 601, 338 (2022), arXiv:2108.02626.
- [49] J. Yoneda et al. (13 authors), "A >99.9%-fidelity quantum-dot spin qubit with coherence limited by charge noise", Nat. Nanotechnol. 13, 102 (2018), arXiv:1708.01454.
- [50] M. Veldhorst et al. (11 authors), "An addressable quantum dot qubit with fault-tolerant control fidelity", Nat. Nanotechnol. 9, 981 (2014), arXiv:1407.1950.
- [51] A. Zwerver et al. (8 authors), "Shuttling an electron spin through a silicon quantum dot array", PRX Quantum 4, 030303 (2023), arXiv:2209.00920.
- [52] S. Bartolucci et al., "Fusion-based quantum computation", Nat. Commun. 14, 912 (2023), arXiv:2101.09310.
- [53] H. Bombin, I. Kim, D. Litinski, N. Nickerson, M. Pant, F. Pastawski, S. Roberts, T. Rudolph, "Interleaving: modular architectures for fault-tolerant photonic quantum computing", arXiv:2103.08612 (2021; no journal reference on the arXiv page; loss model read from the ar5iv HTML).
- [54] K. Alexander et al. (95 authors, PsiQuantum), "A manufacturable platform for photonic quantum computing", arXiv:2404.17570 (2024; journal version not checked).
