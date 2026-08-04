/-
  FormalRV.Shor.CFS — SEMANTIC foundation of the Chevignard–Fouque–Schrottenloher approximate-
  residue-arithmetic factoring algorithm (the arithmetic engine of Gidney 2025, arXiv:2505.15917).

  ## Why this exists ("semantic proof BEFORE resource proof", John 2026-06-03)

  The Gidney-2025 corpus entry (`FormalRV.Audit.Gidney2025`, tallies in `…SystemZones`) records the paper's resource numbers.
  Those numbers are only meaningful if the underlying algorithm actually computes `g^e mod N`.  This
  directory proves the arithmetic core of that algorithm, bottom-up, each layer `#verify_clean`
  (axiom-clean, no `sorry`).  Formulas are cited against `Gidney1million/main.tex` §"Approximate
  Residue Arithmetic" (lines 195–414):

  | # | file | result | meaning |
  |---|---|---|---|
  | 1 | `CFS.ResidueArith`        | `residue_modexp_exact_of_lt` | residue modexp is EXACT: `(∏ Mₖ^{eₖ}) % L % N = g^e mod N` when `L ≥ N^m` (no wraparound; eq:bound-L). |
  | 2 | `CFS.ResidueNumberSystem` | `rns_faithful`, `modEq_prod_of_forall` | the residue-number-system over the prime set `P` (`∏P = L`) is FAITHFUL (CRT injectivity): the residue vector determines `V mod L`. |
  | 3 | `CFS.Reconstruction`      | `reconstruction`, `residue_modexp_via_crt` | the EXACT CRT reconstruction `(∑ⱼ rⱼ uⱼ) % L = V % L` (paper eq:comp_v, with `uⱼ mod pᵢ = δᵢⱼ`), and the full chain `(∑ⱼ rⱼ uⱼ) % L % N = g^e mod N`. |
  | 3′| `CFS.CRTBasis`           | `crtBasis`, `crtBasis_delta`, `reconstruction_explicit` | CONSTRUCTS `uⱼ = (L/pⱼ)·MultInv_{pⱼ}(L/pⱼ)` and proves `uⱼ mod pᵢ = δᵢⱼ`, so reconstruction holds with NO basis hypothesis (only `pᵢ` prime + pairwise coprime). |
  | 4 | `CFS.TruncationBound`     | `sum_truncBits_error_double` | the APPROXIMATE reconstruction (each of the `|P|·ℓ` terms truncated to `f` bits) deviates by `< |P|·ℓ · 2^{-f}` (real-valued model). |
  | 5 | `CFS.ModularDeviation`    | `modDev_triangle`, `modDev_chain` | the paper's deviation metric `Δ_N` (line 299) is a pseudometric whose value is `0 ↔ ≡ mod N`, and it ACCUMULATES LINEARLY over a chain of operations (line 311). |
  | 4+5| `CFS.TruncatedAccumulation` | `modDev_truncAcc`, `modDev_truncAcc_normalized` | PROXY model (older): `truncShift`s the running sum (`(x≫t)≪t`) with NO modular reduction — deviates by `≤ A·2^t`. This is NOT the paper's loop4 accumulator (see the paper-faithful row below); kept for context. |
  | 4+5′| `CFS.TruncatedDeviation` | `truncStep_dev`, `modDev_apprAccM` | **PAPER-FAITHFUL loop4 deviation**: `apprAccM` accumulates the PRE-TRUNCATED addends `(sₖ mod N)≫t` MODULO `N≫t` (main.tex eq:deviated-sum, App. A `loop4`); `modDev_apprAccM` proves `Δ_N(exactAccN, apprAccM≪t) ≤ A·2^t`. Conjecture-free. This is the deviation model to cite. |
  | 6 | `CFS.ApproxPeriodFinding` | `modexp_periodic`, `approx_periodic` | the exact modexp `g^x mod N` is periodic; with a pointwise deviation `≤ ε`, the approximation is APPROXIMATELY PERIODIC: `Δ_N(f̃(x+yP)−f̃(x)) ≤ 2ε` (paper eq:438) — the classical entry point of period finding. |
  | 7 | `CFS.ResidueCircuit`     | `residueAccumulate_step`, `residueAccumulate_eq` | CLASSICAL SEMANTICS of the controlled residue multiplications: each step IS the verified modmult `r↦M_k·r mod p_j` (or identity), and the `m`-step composition computes `modexpProd % p_j`. |
  | 7′| `CFS.ResidueGate`        | `residueGate_verified` | the SYNTACTIC per-register `Gate`: the verified in-place windowed multiplier (`windowedModNMulInPlaceSeq`) reused at the residue prime `p_j` computes `modexpProd g N m e mod p_j` via `Gate.applyNat` (SEMANTIC, on the actual circuit) AND has the closed-form Toffoli count `m·numWin·(16·w·2^w+16·bits)` (RESOURCE) — one concrete circuit, both faces. |
  | 8 | `CFS.EkeraHastad`        | `ekera_hastad_exponent`, `ekera_hastad_recovery` | CLASSICAL post-processing: `g^{N−1} ≡ g^{p+q−2}` (so `d = p+q−2`), and from `d`,`N` the factors solve `p·(d−p+2)=N` / the quadratic `X²−(d+2)X+N`. |
  | — | `CFS.Assumptions`        | `SmallPrimeRNSModulusExists` | the one genuine CONJECTURE (line 346), stated as a `Prop`, never asserted. |

  Together (ABSTRACT/`Nat` level): carry the modexp product componentwise in the residue domain over
  `P` (layer 2) via the verified per-step modmults (layer 7), reconstruct `V mod L` exactly with the
  constructed CRT basis and reduce mod `N` to get `g^e mod N` (layers 1+3+3′); the paper's efficient
  variant truncates, with the paper-faithful accumulator's deviation `≤ A·2^t` proven in layer 4+5′
  (`TruncatedDeviation.modDev_apprAccM` — NOT the layer-4+5 proxy), feeding approximate periodicity
  (layer 6).  This is the classical chain; on the WELDED CIRCUIT the truncated read-out is now bridged
  to the paper accumulator (`Gidney25DeviationBridge.gidney25TruncModexp_readout_apprAccM`), and the
  FULL `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t` bound (both eq:deviated-sum-2 halves: truncation
  `A·2^t` AND the mod-`L` wraparound `A·Δ_N(L)`) is proved on the actual gate output
  (`gidney25TruncModexp_gexpN_deviation_of_modulus_dev`, `Δ_N(L)` explicit).  What REMAINS open is a
  SMALL `Δ_N(L)` — Gidney's Assumption 1 (`SmallPrimeRNSModulusExists`), carried not asserted — and the
  masked-QPE / `|e⟩` links; see `GIDNEY25_MODEXP_AUDIT.md`.

  ## DIRECT-PLUS EH PERIOD-FINDING (Leg B) — current end-to-end status (see `GIDNEY25_MODEXP_AUDIT.md` banner)

  For the two-register Ekerå–Håstad period-finding layer (`h = g^d`, target `g^{x+d·y} mod N`), the
  route runs through `EHWeldedEndToEndTau.gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2Lclosed`
  (cont-86, τ-good route, L1/L2/Leg-A all closed).

  ⚠ ITS FORMER UNCONDITIONAL ENDPOINT IS WITHDRAWN.  `EHWeldedEndToEndUncond`'s
  `gidney25_welded_EH_end_to_end_unconditional` — which used to discharge the one named
  assumption here — was deleted on 2026-07-25 as VACUOUS: its `hS`/`hN`/`hfa`/`hmask` are jointly
  unsatisfiable (mask proportion `S` typed `Nat` with `0 < S` where the paper has a real in
  `(0,1)`).  The contradiction is now the gated theorem
  `EHWeldedEndToEndUncond.ehWelded_hypotheses_are_inconsistent`.  Anything below that reads as a
  Gidney-2025 end-to-end success claim should be treated as OPEN until `S`/`eps` are retyped as
  `Real` across the mask/deviation spine.  The Ekerå Lemma-1/2 obligations live on the
  IDEAL direct-plus EH distribution `ehCircuitMeasProbPlus`
  (`EHIdealEkeraDecomposition`, `IdealLemma1Plus`/`IdealLemma2Plus` + `idealPlusEkeraSuccess_ge_of_decomposition`),
  and a Gidney-A2 SUCCESS-EVENT transfer (`Gidney25A2SuccessTransferEH`) moves the ideal success to the actual
  welded circuit — concluding `(1−pDeviant)·(ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ) ≤ actual welded
  balanced good-mass ∧ factor recovery`.  ⚠ LEGACY/INTERMEDIATE — do NOT cite as canonical:
  `EHWeldedEndToEndIdeal.gidney25_welded_EH_end_to_end_via_ideal` (cont-77 IDEAL route, superseded by the τ-good
  route above);
  `EHWeldedEndToEnd.gidney25_welded_EH_end_to_end_under_Assumption2` (cont-74, carried actual
  `WeldedLemma1Plus`/`WeldedLemma2Plus` on the TRUNCATED marginal — wrong long-term shape) and the good-pair-floor
  helper `EHWeldedAssumption2.gidney25_welded_EH_semantic_success_under_Assumption2`
  (`1/8 − 2√(2·ε/S) ≤ ehWeldedGoodPairProbPlus …`, still valid as a good-pair-only sub-result).  **Leg B direct-plus
  group Born floor is CLOSED** (`≥ 1/8` on the actual group oracle `ehCfsTarget`, plus no-wrap;
  `EHDirectPlusNoWrapReindex`).  **Leg A is PROVEN in the circuit's native QUOTIENT space**
  (`EHQuotientLegA.ehWeldedLinearDeficit_canonical_quotient`, mask `S·(N/2^t) ≤ W`).  A residual is the
  `transfer` field of `Gidney25WeldedAssumption2EH` — the exact-vs-truncated good-event overlap, which the Step-2
  fork (`GIDNEY25_MODEXP_AUDIT.md`, `gidney25_step2_fork_demo.py`) shows is NOT a masked-window object (so it is
  genuinely assumed, not "no longer empirical").  ⚠ LEGACY: `EHWeldedDirectPlusCapstone.…under_A2` / `_legAWelded`
  and the `WeldedDirectPlusMaskingA2.degradation` field are the SUPERSEDED off-main route (vague `degradation`;
  N-space Leg A).  The legacy MINUS-convention Born-mass route in `EHIdealBornFloorBridge` has been DELETED.  NOT
  unconditional closure; NOT yet end-to-end factor recovery via Ekerå postprocessing (in progress); NO resource
  counting.

  ## HONEST remaining semantic gaps (documented, NOT faked)

  The ABSTRACT (Nat-level) arithmetic chain is closed: verified per-step modmult (7) → residue
  product (1) → faithful RNS (2) → exact CRT reconstruction with constructed basis (3,3′) → bounded
  truncation deviation in `Δ_N` on the paper-faithful accumulator (4+5′, `TruncatedDeviation.modDev_apprAccM`
  — NOT the 4+5 proxy) → approximate periodicity (6).  BUT this is the classical/`Nat`
  chain, NOT a closed welded-circuit-to-success chain.  On the WELDED CIRCUIT
  (`Gidney25Modexp`/`…Exact`/`…Unitary`, see `GIDNEY25_MODEXP_AUDIT.md`) the status is more limited:
    * VERIFIED: fixed-exponent, FULL-WIDTH, EXACT reconstruction (`fixedExpFullWidthExact_correct`/
      `_weld`); the TRUNCATED read-out computes the paper's `Ṽ` for a basis seed
      (`gidney25TruncModexp_readout[_seeded]`) AND equals the paper-faithful accumulator `apprAccM`
      (`gidney25TruncModexp_readout_apprAccM`), yielding a CONJECTURE-FREE truncation deviation
      `Δ_N(exactAccN, Ṽ≪t) ≤ A·2^t` ON THE WELDED OUTPUT (`gidney25TruncModexp_deviation`).  The
      exact-side gap is now ISOLATED and BOUNDED: `exactAccN_paperAddend_wrap` proves it equals the
      mod-`L` wraparound `Δ_N(crtRawSum mod L, crtRawSum)`, `crtRawSum_wrap_le_modulus_dev` bounds that
      by `A·Δ_N(L)`, giving the CAPSTONE `gidney25TruncModexp_gexpN_deviation_of_modulus_dev`:
      `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t` ON THE WELDED OUTPUT — faithful eq:deviated-sum-2, with
      `Δ_N(L)` EXPLICIT.  NORMALIZED and threaded under Assumption 1
      (`Gidney25AssumptionBridge`): given the cleared clause `Δ_N(L)·2^f < N` and `2^t·2^f ≤ N`,
      `gidney25TruncModexp_normalized_bound` gives `Δ_N(g^e mod N, Ṽ≪t)/N ≤ 2·A/2^f`, and the
      witness/`_of_assumption`/`_pointwise_of_witness` variants CLOSE it under a
      `SmallPrimeRNSModulusExists` witness — the normalized bound is VERIFIED on the welded fixed-`e`
      circuits (one prime set fixed once, pointwise over `e`).
    * DONE (coherent `|e⟩` SELECT oracles, BOTH variants, one syntactic `Gate` each):
      (i) EXACT full-width — `CoherentSelect.selectGate` (equality-guard `guardOn` + fold-collapse
      `selectGate_applyNat_eq_branch`) and `CoherentSelectModexp.selectModexp`
      (`selectModexp_value`/`_uc_eval`/`_tcount`, packaged `cfs_coherentSelect_modexp_weld`).
      (ii) TRUNCATED `f`-bit — `CoherentTruncSelectModexp.selectTruncModexp` (branch bodies
      `accBits = f`, `Q = N≫t`, filtered `truncSteps`) with `selectTruncModexp_deviation`
      (`Δ_N(g^{e₀} mod N, output≪t) ≤ A·Δ_N(L)+A·2^t` ON the coherent gate) + `_uc_eval`/`_tcount`,
      packaged `cfs_coherentTruncSelect_modexp_weld`.  MASKED-STATE bridge (fixed decoded `e₀`,
      `CoherentMaskedSelect`): the seed window `[0,W)` maps to the output window `[f̃, f̃+W)`
      (`selectTruncModexp_seed_readout`, `selectTruncModexp_masked_support`), which IS the `winFin`
      support of `maskedApprox` (`selectTruncModexp_support_eq_maskedApprox`); `uc_eval` maps the uniform
      seed superposition to the shifted output window (`selectTruncModexp_masked_uc_eval`).  Both SELECTs
      are `2^m`-branch (resource EXPONENTIAL in `m`), VALUE/deviation oracles not `ModMulImpl`.  OBSERVABLE
      state embedding (`selectTruncModexp_maskedApprox_state_embedding`) + BORN MARGINAL: for the SAME
      `C = selectTruncModexp` (whose `tcount`/deviation are proved), `CoherentMaskedMeasure` builds a
      genuine target-register measurement probability `targetMarginalProb` over `gidney_target_val` (an
      MSB-first bit-decoder `natTargetVal` on the INTERLEAVED target register, bridged to
      `gidney_target_val` via `funbool_to_nat_block_split`), and proves
      `selectTruncModexp_maskedApprox_target_marginal`: measuring the target register of
      `uc_eval (toUCom C) * |1/√W seed superposition⟩` yields exactly `‖maskedApprox(v)‖²` for every
      value `v` (the `0<W` corollary `selectTruncModexp_target_marginal_value` gives the explicit
      `1/W`-on-window / `0`-off form).  A REAL Born-rule marginal, not an embedding.
      Both the fixed-`e₀` marginal AND the ALL-`e` distribution are done.  The PAPER-FAITHFUL all-`e`
      is on the BRANCH-DEPENDENT gate `CoherentAllE.selectTruncModexpOf P ainvssOf …` (branch `e` uses
      its OWN inverse table `ainvssOf e`, so the per-`e` contract `hPOf e` is satisfiable; one FIXED
      table is over-strong / not paper-faithful for intended NONDEGENERATE Shor bases, since the residue
      inverse of `residueConst … e …` varies with `e`): `selectTruncModexpOf_allE_masked_target_marginal`
      — measuring the target register of `uc_eval (toUCom C)` on the superposition over ALL `e < 2^m`
      AND seeds `s < W` yields the MIXTURE `∑_e ‖amp e‖²·‖maskedApprox_{f̃(e)}(v)‖²` (weighted `_weighted`
      marginal lemma + exponent decode `natExpVal`/`selectTruncModexpOf_exp_preserved` + collision-free
      `(e,s)` indices); `selectTruncModexpOf_allE_uniform_target_marginal` = the `1/√(2^m)` average, and
      `selectTruncModexpOf_allE_target_marginal_total` = a genuine PROBABILITY DISTRIBUTION (sums to `1`)
      when `∑_e ‖amp e‖² = 1`, `0 < W`, and the per-`e` window-fit `f̃(e)+W ≤ 2^(accBits+1)`.
      `selectTruncModexp` = the single-table special case `selectTruncModexpOf P (fun _ => ainvss)`.
    * OPEN (conjectural / carried, and the deep quantum step): the EXISTENCE / random-search of the
      `ℓ`-bit prime set (Gidney's Assumption 1, `SmallPrimeRNSModulusExists`, never proved) PLUS the
      (satisfiable, carried) per-`pset` inverse-table contract; masked-QPE SUCCESS (the inverse-QFT peak
      on the masked distribution — connecting the all-`e` mixture to the discrete-log recovery); and the
      efficient `O(m·poly)` coherent oracle + the paper's WINDOWED loop4 / dlog-optimized resource.
  The quantum / number-theoretic items are each their own effort:

  - The **quantum success half** of "deviation → success".  What is proved is classical/combinatorial:
    approximate periodicity `approx_periodic` (global `∀ x`) AND `approx_periodic_on_range` (bounded
    `x < B`) — both thin corollaries of the reusable `approx_periodic_endpoints` — the bounded one
    instantiated on the ACTUAL welded circuit for the fixed-`e` family
    (`Gidney25AssumptionBridge.gidney25_approx_periodic_explicit_modulus_dev`, normalized as
    `gidney25_approx_periodic_normalized_of_witness`: `Δ_N` between two real gate read-outs over
    `e, e+y·r < 2^m`, `≤ 4·A/2^f` normalized); the masked-state fidelity/infidelity bound eq:max-infidelity is
    proved on CONCRETE window VECTORS — `MaskedAmplitude` builds the real `Fin D → ℂ` states
    (`maskedIdeal`/`maskedApprox`) and proves `masked_amplitude_identity` / `masked_infidelity_sq_le`
    with NO overlap hypothesis (the earlier `masked_fidelity`/`unifSuper_inner`/`window_overlap_card`/
    `infidelity_ratio_bound`/`global_fidelity_ge` are the combinatorial core).  These concrete window
    vectors ARE NOW connected to the welded circuit's post-measurement state — the target-register Born
    MARGINAL, at BOTH the fixed decoded-`e₀` level (`selectTruncModexp_maskedApprox_target_marginal`) AND
    the ALL-`e` superposed-output level on the branch-dependent gate
    (`CoherentAllE.selectTruncModexpOf_allE_masked_target_marginal`: measuring the target register yields
    the mixture `∑_e ‖amp e‖²·‖maskedApprox_{f̃(e)}(v)‖²`; a normalized PROBABILITY distribution under
    `∑‖amp‖²=1`, `0<W`).  The all-`e` coherent masked PURE STATE is now done too
    (`CoherentMaskedQPE.selectTruncModexpOf_allE_state_sum`: `uc_eval (toUCom C)` of the exponent+mask
    superposition = the explicit `∑_{e,s}` output basis states with amplitudes intact — NOT a marginal —
    a genuinely NORMALIZED unit vector under `0<W ∧ ∑_e‖amp e‖²=1` via
    `selectTruncModexpOf_allE_state_normalized`), and the SYNTACTIC masked period-finding circuit is built
    on the SAME welded oracle (`maskedPeriodFindingCircuitOf` = `toUCom (selectTruncModexpOf …)` then
    `SQIRPort.IQFT m` shifted onto the exponent register via `map_qubits`; `…_state_eq` = the state at the
    inverse-QFT STAGE, exact).  The EXPLICIT post-IQFT finite-sum expansion is now DONE too: the
    middle-register `IQFT` bridge `MidRegisterIQFT.uc_eval_IQFT_kron_mid` (skip data ; act on middle ;
    identity on scratch — the `bit_reversal_adapter_kron_mid` composition) gives **Theorem C.1**
    `maskedPeriodFindingCircuitOf_postIQFT_state_sum` (`= ∑_{e,s,y} amp e·1/√W·IQFT_matrix m y v_{e,s} · |out,
    exp-window↦y⟩`, `v_{e,s}=bitReverseVal m e` — endianness honest), and **Theorem C.2**
    `maskedPeriodFindingCircuitOf_exp_marginal` = the phase-preserving exponent Born marginal
    (`expMarginalProb` measured in place on the MIDDLE register; the coherent fibre sum
    `∑_i[natExpVal=y0]‖∑_{idx=i} …‖²`, interference retained).  The endianness is now OPERATIONALIZED and
    the distribution normalized (`CoherentMaskedQPESuccess`): `postOracle_window_eq_bitReverse` (register
    value the IQFT reads `= bitReverseVal m e`) + `natExpVal_overwriteWindow_eq_bitReverse` (outcome
    `= bitReverseVal m y`); `expMarginalProb_total_eq_normSq` + `sum_normSq_uc_eval_preserved` (unitarity) ⇒
    `maskedPeriodFindingCircuitOf_exp_marginal_total = 1` (genuine distribution under `0<W ∧ ∑‖amp‖²=1`);
    `pfcBranchCoeff_qpe_form` = `amp e·1/√W·IQFT_matrix m y (bitReverseVal m e)` (qpe-convention shape).
    ★ FINDING: the LEAN-PROVED fact is the IQFT input register value `= bitReverseVal m e` (little-endian
    oracle `decodeExp` vs MSB-first IQFT).  CONSEQUENCE (correct inference, not a formalized theorem): the
    period orbit `{e₀+j·r}` is transformed as the bit-reversed set `{bitReverseVal m (e₀+j·r)}` which
    generically is NOT an AP, so the existing AP peak-law route is BLOCKED for `maskedPeriodFindingCircuitOf`
    as-built (no success claimed, not faked).  FIX = `SQIRPort.bit_reversal_swaps m` before the IQFT (existing
    `QFT.BitReverseAdapter`, `|bitReverseVal m e⟩↦|e⟩`); the INTENDED success route is then
    `Framework.qpe_prob_peak_bound` (`|2^m·θ−y|≤1/2 ⇒ ≥4/π²`) + masked infidelity `≤ε/S`
    (`MaskedAmplitude.masked_infidelity_sq_le`) + the Ekerå–Håstad post-processing (`EkeraHastad`: `d=p+q−2` +
    factor recovery) — NOT yet proved.  ★ The CORRECTED circuit is now BUILT (`CoherentMaskedQPEFixed`):
    `maskedPeriodFindingCircuitOfBR = (toUCom selectTruncModexpOf) ; expBitReverse ; IQFT` (`_wellTyped`,
    `_cnotCount`/`_oneQCount`), and `postBR_state` PROVES the exponent register entering the inverse-QFT
    holds exactly `e` (the post-oracle window value `bitReverseVal m e` is converted to `e` via
    `bit_reversal_adapter_kron_mid` + involutivity; `overwriteWindow_window_value` confirms value `= e`).
    `maskedPeriodFindingCircuitOfBR_postIQFT_state_sum` = the CORRECTED post-IQFT state with the clean
    coefficient `amp e·1/√W·IQFT_matrix m y ⟨e⟩` (register value `e`, `pfcBRBranchCoeff_qpe_form`); output
    endianness resolved via the raw MSB-first decoder `rawExpVal` (`rawExpVal_overwriteWindow_eq`: corrected
    output read RAW `= y` = the peak index, matching `s_closest`; `natExpVal` reads `bitReverseVal m y`).
    The corrected-circuit RAW Born marginal is now DONE (`maskedPeriodFindingCircuitOfBR_rawExp_marginal`:
    `rawExpMarginalProb` of `uc_eval (maskedPeriodFindingCircuitOfBR …) * input` = the phase-preserving fibre
    sum, consuming the state-sum; `..._fibre` exposes `y=y0`).  STILL OPEN (irreducibly QUANTUM): the
    peak/masking success-transfer (M4 keystone: recognise `∑_{e∈orbit} IQFT_matrix m y e` as `qpe_amp` — the
    orbit `{e₀+j·r}` is now a genuine AP since the register value is `e` — then `qpe_prob_peak_bound` +
    `MaskedAmplitude.masked_infidelity_sq_le` + Ekerå–Håstad recovery) — connecting to
    `FormalRV.SQIRPort.probability_of_success`.
  - The **single-register syntactic `Gate`** is now DONE (layer 7′, `CFS.ResidueGate.residueGate_verified`):
    a concrete `Gate` (the verified in-place mod-`p_j` windowed multiplier chain, reused at the residue
    prime) whose `Gate.applyNat` computes `modexpProd g N m e mod p_j` AND whose Toffoli count is the
    closed form `m·numWin·(16·w·2^w+16·bits)`.  Its **UNITARY lift** is also DONE (layer 7″,
    `CFS.ResidueUnitary.residueGate_unitary_computes_residue`): `uc_eval (Gate.toUCom dim residueGate)`
    maps the clean encoded basis state to the residue, via the SAME `uc_eval_toUCom_acts_on_basis`
    bridge the Standard-Shor `MultiplyCircuitProperty` pipeline uses (also `…_wellTyped`).
    The BASE-PARAMETRIC residue gate is now DONE too (layer 7‴, `CFS.ResidueGateAt.residueGateAt_verified`):
    via the general `Arithmetic.GateShift` qubit-relabel transport (`applyNat_shiftGate` + `tcount_shiftGate`),
    `residueGateAt b = shiftGate b residueGate` carries BOTH faces (semantic via `decodeReg_congr`, resource
    count-invariant) to ANY base `b` — reuse-via-transport, no re-derivation of the windowed multiplier.
    The multi-register FOLD is now DONE (`CFS.ResidueFold`, all axiom-clean): `residueFold` (concrete `Gate`
    = `foldl seq (residueGateAt (j·width))`), `globalInput` (concrete integer→bits, `|P|` clean blocks),
    `residueFold_correct` (the residue-VECTOR SEMANTIC — ∀ `j<numP`, register `j` decodes to `modexpProd % (P j)`),
    `residueFold_toffoli` (RESOURCE = `|P|·`per-register, exact).  Disjointness is proven via `shiftGate_frame` +
    `residueGateAt_frame_above` (base-gate WellTyped + `applyNat_oob`); the input-locality enabler is the general
    `Arithmetic.applyNat_congr_lt`.  The only carried hypothesis is the genuine per-prime input contract (valid
    residue prime + invertible multiplier table).

    The CIRCUIT→CRT WIRING is now DONE too (`CFS.ResidueCRT.residueFold_crt_correct`, axiom-clean): the integers
    read out of the concrete circuit's `|P|` accumulators, CRT-reconstructed via the CONSTRUCTED basis
    (`crtBasis`, no assumed units), reduced mod `N`, equal `g^e mod N` — the CFS arithmetic spine end-to-end on
    the real gate (`residueFold_correct` ∘ `residue_modexp_via_crt_explicit`).  REMAINS toward the §2 capstone:
    the CFS QPE wrapper + masked-fidelity, and the dlog-recovery success (carried hypothesis ← Ekerå 2023 Thm 1).
  - **Assumption 1** (main.tex line 346): a prime set `P` with `∏P ≥ N^m` and `Δ_N(∏P) < 2^{-f}`
    exists / is findable in `O(2^f·poly)` time.  Encoded as `CFS.Assumptions.SmallPrimeRNSModulusExists` (a `Prop`),
    NEVER asserted — the paper's own conjecture stays a conjecture.
-/
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Shor.CFS.ResidueNumberSystem
import FormalRV.Shor.CFS.Reconstruction
import FormalRV.Shor.CFS.CRTBasis
import FormalRV.Shor.CFS.TruncationBound
import FormalRV.Shor.CFS.ModularDeviation
import FormalRV.Shor.CFS.TruncatedAccumulation
import FormalRV.Shor.CFS.ApproxPeriodFinding
import FormalRV.Shor.CFS.MaskedAmplitude
import FormalRV.Shor.CFS.QPEPeakLaw
import FormalRV.Shor.CFS.SuccessMinimization
import FormalRV.Shor.CFS.ResidueCircuit
import FormalRV.Shor.CFS.ResidueGate
import FormalRV.Shor.CFS.ResidueGateAt
import FormalRV.Shor.CFS.ResidueFold
import FormalRV.Shor.CFS.ResidueCRT
import FormalRV.Shor.CFS.ResidueUnitary
import FormalRV.Shor.CFS.EkeraHastad
import FormalRV.Shor.CFS.EkeraSuccess
import FormalRV.Shor.CFS.Assumptions
import FormalRV.Shor.CFS.RNSModulusExistence
import FormalRV.Shor.CFS.TrigammaBound
import FormalRV.Shor.CFS.ShortDLPPeakLaw
import FormalRV.Shor.CFS.ShortDLPOrbit
import FormalRV.Shor.CFS.EkeraGoodFactorBound
import FormalRV.Shor.CFS.EkeraLemma7
import FormalRV.Shor.CFS.Capstone
import FormalRV.Shor.CFS.SemanticClosure
import FormalRV.Shor.CFS.Loop4Accumulate
import FormalRV.Shor.CFS.Gidney25Modexp
import FormalRV.Shor.CFS.Gidney25ModexpExact
import FormalRV.Shor.CFS.Gidney25ModexpUnitary
import FormalRV.Shor.CFS.TruncatedDeviation
import FormalRV.Shor.CFS.Gidney25DeviationBridge
import FormalRV.Shor.CFS.Gidney25AssumptionBridge
import FormalRV.Shor.CFS.CoherentControl
import FormalRV.Shor.CFS.CoherentModexp
import FormalRV.Shor.CFS.CoherentSelect
import FormalRV.Shor.CFS.CoherentSelectModexp
import FormalRV.Shor.CFS.CoherentTruncSelectModexp
import FormalRV.Shor.CFS.CoherentMaskedSelect
import FormalRV.Shor.CFS.CoherentMaskedMeasure
import FormalRV.Shor.CFS.CoherentAllE
import FormalRV.Shor.CFS.CoherentMaskedQPE
import FormalRV.Shor.CFS.CoherentMaskedQPESuccess
import FormalRV.Shor.CFS.CoherentMaskedQPEFixed
import FormalRV.Shor.CFS.EHCfsTarget
import FormalRV.Shor.CFS.EHTruncReadout
import FormalRV.Shor.CFS.EHFibreResidue
import FormalRV.Shor.CFS.EHMaskedDeviation
import FormalRV.Shor.CFS.EHMaskedPeriodFinding
import FormalRV.Shor.CFS.SelectTruncEHModexp
import FormalRV.Shor.CFS.EHEfficientModexpOracle
import FormalRV.Shor.CFS.CoherentResidueWellTyped
import FormalRV.Shor.CFS.CoherentResidueStep
import FormalRV.Shor.CFS.CoherentResidueFold
import FormalRV.Shor.CFS.CoherentResidueVec
import FormalRV.Shor.CFS.CoherentResidueVecCorrect
import FormalRV.Shor.CFS.CoherentResidueBridge
import FormalRV.Shor.CFS.CoherentResidueClose
import FormalRV.Shor.CFS.CombineExp
import FormalRV.Shor.CFS.CombineExpWeld
import FormalRV.Shor.CFS.GatherExp
import FormalRV.Shor.CFS.CombineExpBridge
import FormalRV.Shor.CFS.CoherentResidueFullwire
import FormalRV.Shor.CFS.CombineExpBridgeFrames
import FormalRV.Shor.CFS.CombineExpBridgeCapstone
import FormalRV.Shor.CFS.EHPlusConvention
import FormalRV.Shor.CFS.SelectTruncEHModexpSplit
import FormalRV.Shor.CFS.EHTwoRegIQFT
import FormalRV.Shor.CFS.EHPeriodFinding
import FormalRV.Shor.CFS.EHTwoRegBornMarginal
import FormalRV.Shor.CFS.EHTwoRegNormalization
import FormalRV.Shor.CFS.EHWeldedGoodPair
import FormalRV.Shor.CFS.EHWeldedEkeraDecomposition
import FormalRV.Shor.CFS.EHWeldedShortDLPBridge
import FormalRV.Shor.CFS.EHWeldedDeviantSplit
import FormalRV.Shor.CFS.EHWeldedStateOverlap
import FormalRV.Shor.CFS.EHPhysIdealTauState
import FormalRV.Shor.CFS.EHIdealBornFloorBridge
import FormalRV.Shor.CFS.EHDirectPlusBornFloor
import FormalRV.Shor.CFS.EHDirectPlusCircuitBorn
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.Shor.CFS.EHWiringPeakLaw
import FormalRV.Shor.CFS.EHWiringPhiCharSumClose
import FormalRV.Shor.CFS.EHEventStability
import FormalRV.Shor.CFS.EHWeldedDirectPlusCapstone
import FormalRV.Shor.CFS.EHWeldedPerOutcomeA2
import FormalRV.Shor.CFS.EHCommonHilbertBridge
import FormalRV.Shor.CFS.EHGroupFibreTotal
import FormalRV.Shor.CFS.EHEmbeddedIdealPlus
import FormalRV.Shor.CFS.EHQuotientScale
import FormalRV.Shor.CFS.EHQuotientLegA
import FormalRV.Shor.CFS.EHWeldedAssumption2
import FormalRV.Shor.CFS.EHQuotientDeficitConcrete
import FormalRV.Shor.CFS.EHWeldedEndToEnd
import FormalRV.Shor.CFS.EHIdealEkeraDecomposition
import FormalRV.Shor.CFS.EHWeldedEndToEndIdeal
import FormalRV.Shor.CFS.EHIdealEkera2023
import FormalRV.Shor.CFS.EHIdealEkeraLemma1Tail
import FormalRV.Shor.CFS.EHIdealEkeraLemma2Card
import FormalRV.Shor.CFS.EHWeldedEndToEndTau
import FormalRV.Shor.CFS.EHWeldedA2Transfer
import FormalRV.Shor.CFS.EHWeldedEndToEndUncond
import FormalRV.Shor.CFS.DlogValueHeart
import FormalRV.Shor.CFS.DlogWindowed
import FormalRV.Shor.CFS.DlogLoop1
import FormalRV.Shor.CFS.DlogExpReconstruct
import FormalRV.Shor.CFS.CoherentDlogResidue
import FormalRV.Shor.CFS.CoherentDlogResidueClean
import FormalRV.Shor.CFS.CoherentDlogResidueReduced
import FormalRV.Shor.CFS.CoherentDlogResidueVec
import FormalRV.Shor.CFS.EHCoherentDlogModexpOracle
import FormalRV.Shor.CFS.EHOracleRealization
import FormalRV.Shor.CFS.RNSInverseTable
import FormalRV.Shor.CFS.EHDlogOracleWeld
-- Aggregator=folder invariant: these four already build transitively via the modules above;
-- listed explicitly so they cannot silently drop out of the build if a transitive parent moves.
import FormalRV.Shor.CFS.DiscreteLogReduction
import FormalRV.Shor.CFS.EHNoWrapInterval
import FormalRV.Shor.CFS.GroupResidue
import FormalRV.Shor.CFS.MidRegisterIQFT
-- ★ The VACUITY SWEEP, build-enforced.  Seven `#verify_clean`-gated theorems in this folder carry a
-- four-hypothesis bundle that is jointly unsatisfiable, so they are true of nothing; the same defect
-- got `gidney25_welded_EH_end_to_end_unconditional` withdrawn on 2026-07-25, and the withdrawal note
-- wrongly recorded this file's char-sum endpoint as unaffected.  `MaskVacuityCertificates` proves
-- the contradiction per site, and proves the REPAIRED hypothesis shape satisfiable.  Listed here so
-- the certificates compile in CI: an unbuilt vacuity certificate is worth exactly as much as the
-- unbuilt `#verify_clean` gates it is about.
import FormalRV.Shor.CFS.MaskVacuityCertificates
