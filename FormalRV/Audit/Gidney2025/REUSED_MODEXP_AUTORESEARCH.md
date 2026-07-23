# Reused-Layout Modexp -- Autoresearch Progress Tracker

Autonomous loop to close the remaining gaps of the paper-exact, register-REUSED
Gidney2025 (arXiv:2505.15917) modular-exponentiation re-architecture (~1401 qubits).

## Standing discipline (every step)
- **Numerical evidence + Gidney SOURCE consistency FIRST, then prove.** The paper's own
  `facto` simulator (Zenodo 15347487, /tmp/gidney25-zenodo-15347487-audit/src) is ground
  truth; the paper may have bugs -- validate. Source: `.../facto/algorithm/_detailed_example_code.py`.
- **Steady, SMALL progress every step** -- one gap per step, verified first-hand.
- Reuse existing proven objects UNCHANGED; modular/elegant/reusable lemmas.
- Gate: `#verify_clean`; no `sorry`/`native_decide`/new `axiom`/new resource counter;
  fresh-process `#print axioms` subset {propext, Classical.choice, Quot.sound}; ASCII
  comments; no git commit; new files NOT wired into aggregates until verified.

## DONE (foundation -- all kernel-clean, fresh axioms verified)
- Foundation layout, loop1, loop2, loop1 o loop2, loop3 (external eBase), loop1->2->3
  residue chain, loop4 (coset accumulate), unloop2, unloop3.
- F4 DISCHARGED on a disjoint layout (`loop34_unloop3_disjoint`); per-prime middle with
  full REUSE Q_residue->0 (`perPrimeMiddleReuse_disjoint`).
- FULL per-prime body VALUE (`rowPerPrimeBody_disjoint_val`): 8-stage body -> Q_result
  coset accumulation + Q_dlog uncompressed, modulo 4 KNOWN-TRUE carried hyps.

## GAP 1 -- make the per-prime body SELF-CONTAINED (close 4 carried hyps, pure Lean)
- [x] 1a `hylow`: loop3's residue at `srcBase` = window bits of `g_p^S mod p`. DONE
      `RealModexpLoop3ResidueWindow.rowLoop3_hylow` (4 #verify_clean, fresh axioms clean,
      verified first-hand). Reuses rowLoop3_reads_external_exponent + window_testBit; side-
      conds EBaseOK, numWin3*w3=bits3, numWin4*w4<=numWin3*w3, srcBase=loop3YBase. Matches
      target hylow shape (window resolves to RealModexpLoop1ContigFold.window).
- [x] 1c `hLoop1FramesHigh`: DONE `RealModexpLoop1FrameHigh` (2 #verify_clean, fresh axioms
      clean, verified). `rowLoop1Contig_frame_high` (frames q >= ancBase+w, uncond) +
      `_of_dimBody` (hand-off given ancBase+w <= dimBody). ★ HONEST LAYOUT FINDING: loop1's
      footprint top = ancBase+w EXCEEDS dimLoop2 (=addBase+bits+1) -- covers addend/carry but
      NOT addr/anc/exp; so hLoop1FramesHigh needs the EXTRA side-cond `ancBase+w <= dimBody`
      (NOT implied by dimLoop2<=dimBody). Thread this in 1e.
- [x] 1d `hLoop3FramesHigh`: DONE `RealModexpLoop3FrameHigh` (4 #verify_clean, fresh axioms
      clean, verified). `rowLoop3QuantumModPE_frame_high` (arbitrary f, frames q >= dimRev) +
      `_of_dimBody`. Route: structural `EGateHighFramed` predicate (measured-IR analogue of
      Gate.WellTyped) mirroring the twin's rowLoop3Rev_wellTyped fold; reuses the shared base-
      leaf wellTyped lemmas. Side-cond dimRev <= dimBody (omega from hdimLoop2_le_dimRev+
      hdimBody_loop2) + hbits.
- [x] 1e WIRE-IN: DONE `RealModexpPerPrimeDisjointBodyUncond.rowPerPrimeBody_disjoint_val_uncond`
      (#verify_clean, fresh axioms clean, verified first-hand). ALL 4 carried hyps DISCHARGED
      (hLoop1FramesHigh, hLoop3FramesHigh via the frame lemmas; hf0_ctrl from loop3 output
      control conjunct; hylow via rowLoop3_hylow). Remaining hyps = genuine INPUT spec
      (loop123-input hF0/hD/hC/hG/hV + clean-high-band f0) + honest layout side-conds
      (hLoop1Foot ancBase+w<=dimBody, hLoop3Foot bodyDimRev<=dimBody, hcover numWin4*w4<=
      numWin3*w3, hsrc srcBase=loop3YBase) + disjoint-middle spec. Same VAL+DLOG conclusion.

### ===> GAP 1 CLOSED: per-prime body is SELF-CONTAINED (no known-true carried hyps). <===

## GAP 2 -- OVER-PRIMES FOLD across all |P| primes
- [x] 2a NUMERICAL+SOURCE: VALIDATED (reused_model.py classical model on real config N=15,G=2,
      primes=(17,23)). e=3: prime17 acc 0->11 (residue 8), prime23 acc 11->9 (residue 8) --
      Q_result PERSISTS + accumulates. REUSE held 7/7 exponents (Q_residue->0, Q_helper->0,
      Q_dlog->0 at end, Q_exponent untouched). raw = g^e%N + 1 consistently (the rns_deviation,
      confirms +/-1 approx-correctness for GAP 3). Schedule = per-prime body then final
      loop1(i=|P|) zeroes Q_dlog. Matches Gidney source approx_modexp.
  SOURCE STRUCTURE (approx_modexp L23-98, confirmed): Q_dlog+Q_result alloc'd ONCE; for i in
  |P|: loop1(i)[Q_dlog += delta_i] ; loop2[compress mod p_i-1] ; loop3[residue] ; loop4[Q_result
  += coset_i] ; unloop3 ; unloop2. Then final loop1(|P|)[Q_dlog -= total] ; del Q_dlog==0 ; phase
  fix. FOLD INVARIANT: Q_result = mask + sum_{k<=i} coset_k, Q_dlog = sum_{k<=i} delta_k
  (ACCUMULATES, zeroed only at end), Q_residue/helper/scratch clean, Q_exponent untouched.
- [x] 2b-i FOLD-STEP reuse conjunct: DONE `RealModexpOverPrimesFoldStep.rowPerPrimeBody_reuse`
      (#verify_clean, fresh axioms clean, verified). Full 8-stage body leaves HIGH Q_residue
      (qResBase window) -> |0> (reuses perPrimeBodyFront REUSE framed through unloop2 via
      unloop2Contig_wellTyped+applyNat_frame, no new side-cond). OUTPUT-STATE TRACE (in-file
      assessment): Q_result=accumulator (framed by unloop2), Q_dlog=uncompressed ACCUMULATED
      dlog (not 0 mid-fold, faithful), Q_residue->0, loop4-scratch/loop3-block clean modulo
      re-deriving Loop4WindowInv.
- [ ] 2b-i' FOLD-STEP full input re-establishment (the remaining crux): re-establish prime i+1's
      loop123-input (hF0/hD/hC/hG/hV) + clean-high-band on prime i's OUTPUT. Needs: (a) full-k
      hf0_qclean [mechanical, 2nd-cp frame above window]; (b) loop4-scratch clean [re-read
      Loop4WindowInv]; (c) loop123-input on NON-ZERO accumulated Q_dlog [c1 = loop1 accum on
      non-zero start -- rowLoop1Contig_dlog_val ALREADY takes arbitrary dlog0!]; (d) x0'=
      (x0+coset_i)%trunc threaded [VAL]. THEN fold-step body_i out => body_{i+1} in.
- [x] 2b-i' FOLD-STEP loop1-accumulation crux: DONE `RealModexpOverPrimesFoldStep2` (2 #verify_clean,
      fresh axioms clean, verified). `primeInputState_foldStep`: one prime's loop1 maps canonical-in
      (accDlog, accResult) -> canonical-out (accDlog+delta_i, accResult) -- Q_dlog ACCUMULATES,
      ContigWindowInv re-established (scratch re-cleaned, exponent still e), Q_result framed/persistent
      (via rowLoop1Contig_dlog_val [arbitrary dlog0!] + rowLoop1Contig_frame_high). `PrimeInputSpec`
      predicate + `contigFoldInput_ContigWindowInv` non-vacuity. ★ DESIGN: keep Q_result ORTHOGONAL
      to ContigWindowInv (baking it in clashes with hexp's infinite exponent formula).
- [x] 2b-ii FULL-BODY fold-step ACCUMULATOR part: DONE `RealModexpOverPrimesFold.bodyFoldStep`
      (#verify_clean, fresh axioms clean, verified). On canonical ContigWindowInv(accDlog) f0: full
      8-stage body gives (RESULT-ACC) Q_result=(accResult+coset_i)%trunc [body VAL], (DLOG-ACC)
      Q_dlog=(accDlog+delta_i)%2^bits [loop1 accum on non-zero start + body DLOG]. STEP-1 reconciliation
      (in-file): ContigWindowInv IS loop1's clean input; body-input hF0/hD/hC/hG/hV = disjoint |0> bands
      (PrimeBodyInputSpec, extension of PrimeInputSpec). Honest new hyp hw:0<w. HONEST-STOP on full
      clean-STATE predicate re-establishment (R2/R3).
- [~] 2b-ii' CLEAN-STATE re-establishment + fold: PARTIAL (verified first-hand, 3 #verify_clean,
      fresh axioms clean). `RealModexpOverPrimesFoldFull`: (R3) `body_restores_loop1_below_dimLoop2`
      DONE (full body agrees with loop1 output on wires < dimLoop2, via perPrimeBodyFront CLEAN +
      unloop2Contig_restores reverse-cancel); `bodyFoldStep_full` DONE = per-prime step concluding
      accumulator (Q_result+=coset, Q_dlog+=delta) + REUSE (Q_residue->0) + BELOW-dimLoop2 clean
      (ctrl/addend/carry/Q_dlog). ★ HONEST: `perPrimesFold_result_value` is the ABSTRACT
      accumulating_fold_bridge (generic re-export, NOT instantiated on the concrete body). CONCRETE
      fold value NOT yet closed -- bodyFoldStep_full re-establishes only BELOW-dimLoop2; needs 3 ABOVE-
      dimLoop2 frame conjuncts to complete the canonical-in=canonical-out (so hstep discharges concretely).
- [x] 2b-ii'' FULL canonical ContigWindowInv step: DONE `RealModexpOverPrimesFoldConcrete` (5
      #verify_clean, fresh axioms clean, verified). `body_restores_loop1_below_bodyDimRev` (R3 WIDENED
      to <bodyDimRev via new gate_frame_high + loop2/unloop2 WellTyped frames); `bodyFoldStep_canonical`
      re-establishes ALL 8 ContigWindowInv conjuncts (ancilla/address via widened-R3 + loop1 INV-OUT,
      GENUINELY proven; exponent conjunct via carried hExpFrame) + RESULT-ACC; `onePrimeFold_result_value`
      = CONCRETE |P|=1 fold (hstep fully discharged, real perPrimeBodyEGate, no abstract hyp). ★ HONEST
      carried: `hExpFrame` (body-wide exponent read-only frame -- TRUE/satisfiable, only conjunct 8;
      loop1/loop3 frames done, loop2/loop4/cp/unloop3/unloop2 pending) + 2 omega layout side-conds.
- [x] 2b-ii''' hExpFrame DISCHARGED: DONE `RealModexpBodyExpFrame` (2 #verify_clean, fresh axioms
      clean, verified). `body_preserves_exponent` (full body = identity on exp band [dimBody,flagPos4),
      composing 7 per-stage frames UNCHANGED) + `bodyFoldStep_canonical_uncond` (per-prime canonical
      step, hExpFrame replaced by omega layout side-cond hExpBand: exp in [dimBody,flagPos4)). ★ HONEST:
      hExpBand upper bound <flagPos4 FORCED by loop4 having only a low-frame (no rowLoop4Contig_frame_high
      in repo) -- widening needs the mechanical loop4 high-frame (standard seqAll fold, mirrors _frame_low).
- [x] 2b-fold GENERAL |P|-fold VALUE: DONE `RealModexpOverPrimesFoldValue.overPrimesFold_result_value`
      (3 #verify_clean, fresh axioms clean, verified). CONCRETE on real seqAll((range P).map body):
      from FoldInv mask, Q_result decode = (mask + sum_{i<P} coset_i)%trunc. `foldInv_step` (body maps
      FoldInv accResult -> FoldInv (accResult+coset_i)%trunc) with accumulator law (INV+RES) + R4 window
      DISCHARGED via bodyFoldStep_canonical_uncond + rowPerPrimeBody_reuse; folded via accumulating_fold_
      bridge UNCHANGED. ★ HONEST carried: `hcleanhi=CleanHiReestablished` (loop4-scratch/loop3-block/
      outside-band Q_residue clean -- state-only clean-band predicate, TRUE/satisfiable, mechanical R2/R4
      residual) + hExpBand layout. The ACCUMULATOR law (Q_result value) is FULLY proven.
      >>> GAP 2b fold VALUE effectively CLOSED (modulo clean-band bookkeeping residual). <<<
- [ ] 2b-iii final loop1(|P|) zeroes Q_dlog (rowLoop1Contig with i=|P| table, sum_i delta_i -> 0) + the
      whole approx_modexp object. [OPTIONAL bookkeeping; the fold VALUE stands without it]
- [ ] 2b-iii final loop1(|P|) zeroes Q_dlog + the whole approx_modexp object.
  NOTE: per-prime residue correctness (g_p^S mod p = M mod p, S=accum_dlog mod p-1) is
  NUMBER-THEORY (dlog), deferred to GAP 3 CRT; the fold is CIRCUIT-level Q_result accumulation.

## GAP 3 -- CRT reconstruction + truncation/deviation -> approximate g^e mod N
- [x] 3a NUMERICAL+SOURCE: VALIDATED on the ACTUAL approx_modexp (facto). Decode formula
      CONFIRMED: `raw % trunc = (g^e mod N)>>dropped_bits + mask_sample + rns_deviation (mod
      trunc)`; mask_sample varies by seed in [0,2^mask_bits); residual DEVIATION bounded
      **|dev| <= 1** across all e/seeds and mask_bits in {1,2} (N=15,G=2,primes=(17,23),
      dropped=0). Lean CAPSTONE target = `Q_result ≡ (g^e mod N)>>dropped + mask + dev (mod
      trunc)` with |dev| bounded (paper §3 formula at scale; |dev|<=1 in these small configs).
      Config precond: prime-product deviation dev(L,N) < N>>min_wraparound_gap (loop2 no-wrap).
  SOURCE (loop4 L232-247 + precompute L845): `table4[i,j,k] = ((U[i] << (j*w4)) * k % T % N) >>
  dropped_bits`, U[i] = CRT/Garner coset weight for prime i (= (L/p_i)*((L/p_i)^-1 mod p_i)). loop4
  SUBTRACTS table4[i,j,residue_window] into Q_result mod trunc. Sum over (i,j): Q_result = mask +
  sum coset ≡ (g^e mod N)>>dropped + mask + deviation (mod trunc). Deviation ~2*2^-len_acc +
  2^-min_wraparound_gap per addition (config L183), bounded. REUSE candidates (repo, per M2 memory):
  ResidueCRT.residueFold_crt_correct (per-PRIME-block, CRT MATH reusable but structure orthogonal),
  TruncatedAccumulation.lean / Gidney25ModexpExact.lean (generic truncation modDev_truncAcc).
- [x] 3b CRT reconstruction: DONE `RealModexpCRTReconstruction` (9 #verify_clean, fresh axioms clean,
      numeric witness axiom-free, verified first-hand). NUMERICS 12/12 x 3 configs first. `crt_garner_
      reconstruction`: residue_i=M%p_i + one-hot U (U i%p_i=1, U i%p_j=0) + coprime primes ⇒
      (sum_i residue_i*U_i)%L = M%L. `garner_coeff_one_hot` proves CONCRETE crtBasis U=(L/p_i)*inv is
      one-hot (non-vacuous); `_explicit` (one-hot discharged); `_modN` corollary ((sum)%L%N=M%N). REUSED
      existing repo `FormalRV.CFS.reconstruction`/`crtBasis`/`crtBasis_delta` (CRT was already in repo).
      Witness primes ![17,23] U ![69,323] M=8. GAP 3b CLOSED.
- [x] 3c truncation/deviation bound: DONE `RealModexpApproxCapstone` (part of 13 #verify_clean, fresh
      axioms clean, verified). `foldTruncDev_bound[_normalized]` = aggregate deviation P*numWin4*2^t
      (normalized 2^-f), via reused `FormalRV.CFS.modDev_truncAcc` engine (modDev_truncAcc UNCHANGED) +
      single_trunc_dev per-add + sum_compl_eq. DEVIATION BOUND PROVEN (not assumed).
- [x] 3d CAPSTONE: DONE `RealModexpApproxCapstone.approx_modexp_correct[_via_engine]` (verified). Conclusion
      `modDev trunc Q_result ((mask + (K*trunc - Texact))%trunc) <= DEVBOUND` = Q_result WITHIN bounded
      dev of `mask - (g^e mod N)>>dropped` (mod trunc) = the APPROXIMATE-CORRECTNESS. Metric reduction
      (modDev_reflect/translation/complement) all PROVEN; `_via_engine` DISCHARGES the deviation bound
      (DEVBOUND=P*numWin4*2^t load-bearing). Non-vacuity `approx_modexp_witness` (ACTUAL theorem instance,
      dev=1 matching source). ★ HONEST carried (documented): 2 DEFINITIONAL circuit-accumulate welds
      hVredId (loop4=apprAcc order) + hTexId (Texact=exactAcc=(g^e mod N)>>dropped via 3b CRT) + deferred
      residue number theory y_i=M%p_i (PAPER ALSO DEFERS) + fold value (2b) + size bounds.
      >>> GAP 3 CLOSED: approximate-correctness STRUCTURE proven end-to-end (fold ∘ CRT ∘ deviation);
          analytic core (deviation+CRT+metric) UNCONDITIONAL; remaining = definitional welds + deferred NT. <<<

## GAP 4 -- WRAP toward FULL end-to-end Shor (user-chosen 2026-07-21; transport into EXISTING repo EH theorem)
KEY FINDING (scoping workflow wf_b7980d60): the FULL end-to-end Gidney25 Shor theorem ALREADY EXISTS in-repo,
#verify_clean: TARGET-2 `FormalRV.CFS.gidney25_welded_EH_end_to_end_unconditional` (EHWeldedEndToEndUncond.lean:112)
consumes a DEVIATION-bound oracle INTERFACE-B `hdist: Nat.dist(ehBIdeal=g^(x+d*y)%N, ehBAct=truncCleanReadout) <= W`
-- the SHAPE our approx capstone produces. Deviation-tolerance is BUILT IN (mask absorbs dev -> pDeviant/shots
overhead, never breaks period-finding); good-pair floor>=1/8, s-run separating mass (eh_multiSeparating_fraction_
holds_uncond c=1/2), E(shots), factor recovery (p*(d-p+2)=N) ALL already proven inside. TARGET-1 (exact-oracle
INTERFACE-A, EHEffOracleMarginalCongr.lean:700) NOT usable (our modexp is approx). Aim TARGET-2.
THE SINGLE NEW LEMMA = the METRIC BRIDGE: our `modDev trunc Qdec (...) <= DEVBOUND` (circular, mask-offset decoded)
-> INTERFACE-B `Nat.dist(g^(x+dy)%N>>dropped, truncCleanReadout) <= W` (linear). Two conversions: (i) mask-strip +
complement-unfold (truncCleanReadout == Vred, mask marginalizes at interface boundary); (ii) modDev->Nat.dist under
no-wrap (hnwTrunc: both operands +W <= N/2^t collapses circular->linear) + DEVBOUND <= W.
- [x] W0 NUMERICAL FIRST: VALIDATED (/tmp/w0_tworeg.py). Two-register grid e=x+3*y (8 branches, N=15,G=2,
      primes=(17,23)): Nat.dist(g^(x+dy)%N>>dropped, reused-layout readout) = 1 ALL branches <= DEVBOUND=
      P*numWin4*2^dropped=10 (actual dev=1, comfortable); W=max(DEVBOUND,hmask=60)=60 covers. INTERFACE-B
      deviation contract Nat.dist(ehBIdeal,ehBAct)<=W CONFIRMED two-register-wide. Metric bridge de-risked.
- [ ] W1 two-register lift e:=x+d*y (reuse SelectTruncEHModexp.combinedExp, ehCfsTarget_eq_gpow_direct).
- [~] W2 METRIC BRIDGE: PART 1 DONE `RealModexpMetricBridge` (8 #verify_clean, fresh axioms clean, verified).
      `modDev_le_imp_natDist_le_of_noWrap` (a+D<trunc ∧ b+D<trunc ∧ modDev trunc a b<=D ⇒ Nat.dist a b<=D) +
      `modDev_eq_min_dist`/`natDist_eq_modDev_of_noWrap`. ★★ SOUNDNESS CATCH (agent, verified): naive
      DEVBOUND<=W is FALSE (trunc=100,W=10,a=90,b=0: modDev=10 but Nat.dist=90 -- circular wraps at
      2*Nat.dist>=trunc); CORRECT = strict window a+D<trunc ∧ b+D<trunc (2*Nat.dist<trunc), interface needs
      **DEVBOUND < W STRICT** (not <=) + operands+DEVBOUND<trunc [= EH hnwTrunc at scale]. `metric_bridge`
      DELIVERED = interface Nat.dist(bIdeal,bAct)<=W from capstone modDev(Vred,Texact)<=DEVBOUND + no-wrap +
      DEVBOUND<W + 2 VALUE WELDS hV:Vred=bAct, hT:Texact=bIdeal (carried). Witness Nat.dist 7 8<=6 (W0).
      PART 2 object-match honest-stopped: truncCleanReadout = maskedDotVal(...testBit...)(N/2^t)(truncSteps),
      ehBIdeal=(g^x h^y)%N; the value welds are the deep maskedDotVal-vs-foldSum structural weld + residue NT.
- [~] W3 EH oracle = GENERIC (verified: ehBAct/ehBIdeal consumed ONLY via hdist/hfa/hfb, absent from the
      downstream core gidney25_welded_EH_end_to_end_via_ideal_tau). `RealModexpEHTransport` (4 #verify_clean,
      fresh axioms clean, build 8688). BUT ★★★ HONEST OVERCLAIM CAUGHT (my adversarial read):
      `reusedLayout_modexp_factors_via_EH` DOES NOT go through our object. Vred/Texact are ABSTRACT
      `Nat->Nat->Nat` PARAMETERS pinned to ehBAct/ehBIdeal by hV/hT; hcap (modDev bound) is ASSUMED not
      discharged; approx_modexp_correct / overPrimesFold_result_value are NOT referenced. It is the EXISTING
      EH theorem with hdist restated in modDev form (via the real metric bridge) on the EH's OWN readout.
      hV:Vred=ehBAct is trivially sat BECAUSE Vred is abstract = MEANINGLESS as an our-object connection.
- [~] W3' REAL wiring: SUBSTANTIVE FIX over the shell (verified first-hand). `RealModexpEHTransportReal`
      (5 #verify_clean, fresh axioms clean, build 8766). EH oracle = PATH A (proof uses readout only via
      hdist/hfa/hfb, absent downstream). `reusedLayout_modexp_factors_via_EH_REAL`: FULL EH success through our
      ENGINE -- Vred:=reusedVred=apprAcc(foldSummand), Texact:=reusedTexact=exactAcc (OUR capstone accumulators,
      NOT abstract params); hcap PROVEN (a have via foldTruncDev_bound/reusedLayout_hcap, NOT assumed); hdist
      derived by metric_bridge. Non-vacuity witness (apprAcc=truncShift 5=4, exactAcc=5, modDev=1<=2). ★ HONEST
      REMAINING (2): (1) yOf/TfOf residue-window DATA are FREE PARAMS, not fixed to the concrete perPrimeBodyEGate
      -- so "our engine on SOME data" not yet "on THE circuit's data"; (2) hV/hT CARRIED welds = V1 reusedVred=
      truncCleanReadout (GENUINE TRACTABLE proof -- our truncShift(>>t<<t) vs their %(N/2^t) coincide under the
      EH's own hnwTrunc no-wrap) + V2 reusedTexact=(g^x h^y)%N (CRT crt_garner + residue NT the PAPER DEFERS).
- [x] W3'' V1 = PROVEN FALSE (verified first-hand). `RealModexpEHTransportConcrete` (8 #verify_clean, fresh
      axioms clean, build 8767). ★★★ NUMERICAL/DEFINITIONAL CHECK CAUGHT A SCALE MISMATCH: our `apprAcc`
      truncates by truncShift=>>t<<t (KEEPS 2^t scale); EH `truncCleanReadout` rebands by %(N/2^t) with constants
      truncConst=(raw/2^t)%(N/2^t) (2^t DIVIDED OUT). Evals: our readout=4, EH raw=5, EH-trunc=2; PROVEN
      `reusedVred = 2^t * truncCleanReadout` (apprAcc_eq_scaled + reusedVred_dvd_pow + truncCleanReadout_scale_
      witness). So hV:reusedVred=truncCleanReadout is IMPOSSIBLE generically. ★ MY EARLIER "V1 tractable ~1-lemma"
      was WRONG -- V1 is FALSE (2^t scale). The prior RealModexpEHTransportReal "coincide under no-wrap" note
      CORRECTED (they coincide only up to 2^t). No-wrap removes the %(N/2^t) wraparound, does NOTHING for the
      2^t scale-drop. Replacement object `scaledReadout` (>>t-scaled) defined + `reusedVred_eq_pow_mul_scaled`.
- [x] ★★★★ NUMERICAL BRIDGE DETERMINED (user directive, /tmp/bridge_study2.py, paper-consistent). THE PROPER
      BRIDGE IS IDENTITY (NOT 2^t scale): our loop4 COSET readout `Sigma_{i,jw} ((U_i*2^(jw*w4)*window %L %N)
      >>t) accumulated mod Q=N>>t` == EH `truncCleanReadout` = `maskedDotVal(bit)(N>>t)(truncConst)` EXACTLY,
      12/12 across 7 configs (N=15/21/35/143, 2-4 primes, t=0/1, w4=1/5), under LOSSLESS windowing (bits=
      numWin4*w4 so window-decomp = bit-decomp) + T=L, dropped=t, trunc=N>>t. Both = paper truncConst (main.tex
      eq:approx-residue) + SAME bounded deviation. ★★★ V1 IS TRUE (not false) under the CORRECT representation.
      The W3'' 2^t-scale-mismatch was an ARTIFACT of modeling loop4 as `apprAcc` (truncShift=2^t*floor keeps
      scale) instead of the COSET-SUM/maskedDotVal (>>dropped table divides scale out + mod-trunc accum, = EH).
- [x] ★★★★★ DECISIVE NUMERICAL FINDING (/tmp/bridge_crux.py, 40 exps): our ACTUAL loop4 PER-WINDOW readout
      (trunc(U_i*2^(jw*w4)*windowval), Gidney uses w4=5) != EH PER-BIT readout (Sigma trunc(U_i*2^k)*bit) FOR
      w4>1 -- agree N=15 (small) but DIVERGE N=35 (our=2 eh=8) + N=143 (our=9 eh=2) at w4=5. Truncation of
      product (per window) != sum of per-bit truncs. So the TWO circuits compute GENUINELY DIFFERENT approximate
      readouts. ⇒ V1 (our=EH VALUE weld) is FALSE for real w4>1 params (NOT the 2^t artifact -- a real
      per-window-vs-per-bit truncation-grouping difference). The prior `ourCosetReadout` used EH's OWN truncConst
      (per-bit re-grouped), NOT our table4 -> a within-EH re-association, NOT our circuit. study2's 12/12 only hit
      N=15 (coincides) / w4=1.
- [x] ★★★★★ W-REPARAM = DEFINITIVE VERDICT: BLOCKED (verified). `RealModexpEHOracleReparam` (7 #verify_clean).
      RE-PARAM IS IMPOSSIBLE at the CONCLUSION: the EH theorem's conclusion `ehWeldedTauSuccessMass` is the Born
      mass of a CONCRETE physical state uc_eval(ehPeriodFindingCircuitBR) whose oracle `selectTruncEHModexpOf`
      LITERALLY reads out `s + truncCleanReadout` (selectTruncEHModexpOf_seed_readout, verified). So truncCleanReadout
      is BAKED INTO THE CIRCUIT of the conclusion -- NO bAct parameter to swap. The deviation ARITHMETIC (deficit
      lemma) is readout-generic, but the CONCLUSION is not. GENUINELY CLOSED: `ourReadout_deviation_discharged`
      (Nat.dist(ourExact,ourReadout)<=W from our engine+metric bridge, NO assumption -- our modexp IS a valid
      approx modexp with proven deviation). BLOCKED: the EH hdist is on truncCleanReadout NOT ourReadout; our
      per-window readout != truncCleanReadout for w4>1 (numerically proven N=35/143). No sound oracle swap.

★★★★★ FINAL VERDICT (full-Shor-through-our-object): NO for the paper's real config (w4=5). The repo's full EH
Shor theorem is proven for the EH THREAD'S OWN modexp circuit (computing truncCleanReadout, per-bit CRT). Our
reused-layout modexp computes a GENUINELY DIFFERENT approximate readout (per-window truncShift, w4=5) -- numerically
proven to diverge (N=35/143). They coincide ONLY at w4=1 (degenerate per-bit loop4) where a genuine transport
exists (scaledReadout). The EH conclusion PINS truncCleanReadout (baked into the physical Born-mass circuit), so
there is NO sound oracle re-parameterization. To wire OUR object into full Shor for w4=5 would require RE-PROVING
the entire EH period-finding/QFT/Born-mass/factoring chain (the whole CFS/EH thread) on OUR circuit -- a large
separate effort, NOT a weld. WHAT WE HAVE (all verified): a paper-faithful register-reused ~1401-qubit APPROX
MODEXP with proven deviation bound (the whole autoresearch GAP1-3); the metric bridge; our modexp's deviation
from ideal PROVEN; the full EH Shor theorem (for the EH's circuit); w4=1 transport through ours. The two are
DIFFERENT circuit REPRESENTATIONS; the full-Shor theorem does not transfer (except w4=1). ★ The numerical-bridge
study (user directive) was DECISIVE: it proved the two objects genuinely differ (not a scale artifact), killing
3 false value-weld attempts + revealing the conclusion-pin blocker.

- [SUPERSEDED] W-REPARAM (attempted path): full Shor does NOT need our=EH. The EH theorem is GENERIC in the
      oracle (readout only via hdist/hfa/hfb, absent downstream -- W3 verified). RE-PARAMETERIZE
      gidney25_welded_EH_end_to_end_unconditional to take an ARBITRARY oracle bAct (abstract truncCleanReadout in
      its hyps; proof must use readout ONLY via hdist), then bAct := OUR per-window readout (from overPrimesFold/
      capstone), discharge hdist = Nat.dist(g^(x+dy)%N, our readout) <= W from OUR capstone (modDev<=DEVBOUND +
      metric_bridge + DEVBOUND<W). NO value weld our=EH needed -- our readout is a VALID approximate oracle (within
      deviation of g^e%N), just a DIFFERENT one than the EH's. This genuinely wires our concrete circuit as the
      Shor oracle. Remaining: re-param feasibility (EH proof abstract-oracle-clean?) + our-readout->g^e%N deviation
      (capstone gives it) + Assumptions1+2 + deferred NT.
- [~] W3''' scaledReadout: DELIVERED but w4=1-RESTRICTED (verified: build green, `reusedLayout_modexp_factors_via
      _EH_SCALED` FIXES w4=1/numWin4=bits, window-vs-bit reconciled via `window_one`=testBit). GENUINE full-EH-Shor
      transport through our modexp ENGINE AT w4=1 (V1 discharged since our per-BIT readout = EH per-bit; hcap proven
      scaled). ★ CAVEAT: w4=1 is a PER-BIT loop4, NOT the paper's w4=5 (efficient windowed). Consistent w/ numerics
      (our=EH at w4=1). Corrects W3'' BLOCKED for w4=1 ONLY. For real w4=5 (our!=EH) -> need W-REPARAM deviation
      contract. Also engine-vs-concrete-Q_result (overPrimesFold) connection likely still via carried fold weld.
      deviation engine (DEVBOUND=P*numWin4, no 2^t) + numerical-check scaledReadout ?= truncCleanReadout on
      matched data (reduces to loop4 tables Tf=table4=((U_i<<jw4)*k %T %N)>>dropped ?= EH truncConst=(crtBasis_j
      *2^k %L %N)>>t -- both Garner-CRT-truncated, MAY coincide if params align OR reveal further mask/modulus
      mismatch) -> data-fix weld. THEN transport through concrete circuit. HONEST-STOP each mismatch.

VERDICT (full-Shor-through-our-object): NOT closed; V1 FALSE (2^t scale). Connecting our reused-layout modexp to
the EH CFS oracle readout is a CHAIN of representational reconciliations (metric-soundness DONE, shell-overclaim
CAUGHT, V1 scale-mismatch CAUGHT+corrected). Next = scale-corrected scaledReadout + data-fix weld (loop4 tables
= EH truncConst); may close OR reveal further mask/modulus mismatch. The two objects were built INDEPENDENTLY;
whether they fully weld is genuinely uncertain. Full EH theorem + our capstone + metric bridge all real; the
OBJECT-IDENTIFICATION is the open frontier.
- [ ] W3 discharge 2 welds (hVredId loop4=apprAcc, hTexId via crt_garner) + hfoldval (overPrimesFold) + residueConst NT.
- [ ] W4 TRANSPORT into gidney25_welded_EH_end_to_end_unconditional (feed hdist/hdistN/hmask/hfa/hfb/hnwTrunc/hP)
      -> FULL end-to-end Shor through our reused-layout object, modulo Assumption1(no-wrap)+Assumption2(per-outcome
      deficit) -- SAME conditional terminus as the existing ledger. HONEST: BLOCKED from fully-uncond on A2 (our
      capstone bounds pDeviant but does NOT discharge the per-(j,k) multiplicative degradation; repo flags A2 not
      derivable from additive deficit). No numerical full-success pipeline exists in Gidney code (approx_modexp is a
      LEAF; success sim is a decoupled numpy FFT surrogate) -> wrap MUST transport analytically.

## GAP 5 -- REBUILD full EH Shor end-to-end on OUR reused-layout modexp (user directive: no excuse + PARAMETERIZE)
NUMERICAL VERDICT (SOUND, workflow wf_e4f22285 + /tmp/oracle_derisk*.py): full Shor FACTORS with our readout --
mask absorbs deviation<=W; w4=5 (our!=EH) shows SAME success as w4=1 (paper masked_success_stats.csv identical
at mask_prop 0 vs 0.01; deficit ->7.6e-6 at 2^2048). ORACLE DE-RISK PASS (N=15/21/33/65, w4 1/2/5): seed-shift
target=s+ourReadout(e) + readout/scratch SEED-INDEPENDENT + scratch-clean. KEY: Q_result (seed+coset accumulator)
is a SEPARATE register from the modexp scratch (Q_dlog/Q_residue/Q_helper, e-derived, returned clean) -> our
modexp IS a valid QPE oracle. REUSE BOUNDARY: GENERIC/REUSE UNCHANGED (readout enters only via deviation hyps) =
ehGlobalLinearDeficit_le, masked_fidelity_ge, ehFullOverlap_re_eq_legA/seed_agreement_count, mul_transfer_of_
additive_floor, Gidney25A2SuccessTransferEHtau_of_additive, ekera_twoFactor_lower_bound, idealTauPlusEkera*,
ekera_hastad_recovery(factoring p*(d-p+2)=N), eh_multirun_recovery_unique, expectedShots_law. REBUILD on our oracle
(baked to truncCleanReadout) = ourSelectEHModexpOf+seed_readout(=s+ourReadout), ourPeriodFindingCircuitBR,
ourWeldedUniformState, ourBody_residue_seed_indep, ourRealFullOverlap_eq_fullSeedOverlap (THE PIN, hardest ~400
lines), ourWeldedLinearDeficit_le, ourEH_end_to_end. ★ ANTI-SHELL: NEVER invoke the false V1 weld our=EH; soundness
= re-pin STEP-4 at ehBAct:=ourReadout. PARAMETERIZED throughout (general w4/numWin4/primes/N/t/W/ell/m/d; w4=1 FORBIDDEN sole case).
- [x] STEP 0 numerical regression gate + oracle de-risk: DONE (seed-shift + seed-indep + scratch-clean, w4>1).
- [x] STEP 1 DONE `OurSelectEHModexp` (5 #verify_clean, fresh axioms clean, verified). `ourReadout` (seed-indep
      coset-sum), `ourModexpBranchEGate`=seqAll(perPrimeBodyEGate), `ourSelectEHModexpOf` (EGate select over exponent),
      `ourSelectEHModexpOf_seed_readout` (decodeReg = s + ourReadout, BRANCH HALF fully discharged via
      overPrimesFold_result_value at mask:=s + ourReadout_seed_shift under no-wrap). PARAMETERIZED w4 general.
      ★★★ STRUCTURAL FINDING (hcollapse residual): our perPrimeBodyEGate is a MEASURED EGate (mz in loop1/loop3/
      loop4 Toffoli-saving adders); QPE select must COHERENTLY CONTROL it on the exponent, but you CANNOT coherently
      control a measurement. FIX = use the REVERSIBLE TWIN (mz->reversible re-read, VALUE-IDENTICAL, the rowLoop3Rev/
      ModExpAtUnmul Bennett pattern) as the oracle branch: same data transform (ourReadout transfers) + controllable
      (pure Gate) -> selectGate (Gate-only) folds it. Measured version = resource count; reversible twin = coherent
      QPE correctness (standard M2-value/resource separation, FAITHFUL: measured adders are ancilla-reversible in data).
      Also: EH gidney_target_val reads Cuccaro-STRIDED accum (3i+1); OUR Q_result is CONTIGUOUS -> decodeReg contig
      (not forced onto EH stride).
- [~] STEP 1.5 REVERSIBLE TWIN PARTIAL: DONE `OurPerPrimeBodyRev` (5 #verify_clean, fresh axioms clean, verified).
      `rowLoop1ContigRev`+`_agrees` (loop1 QROM-Bennett twin, value=measured on ContigWindowInv, reuses ModExpAtUnmul
      unaryQROMAtRev + relocated_addendRestored), `contigLookupSubStepAddRev`+`_agrees` (loop4 SUBTRACT half twin),
      loop3 twin `rowLoop3Rev` REUSED. loop2/cp/unloop2/unloop3 already Gate. Ancilla-reversibility CONFIRMED clean
      for loop1 (mz clears QROM-anc + addend, re-read restores). ★ FLAGGED OBSTACLE: loop4's REDUCE ends `mz flagPos`
      (borrow=x1.testBit n); the gated add-back CLEARS bit n (result<trunc) DESTROYING the borrow -> NOT a Bennett
      re-read; reversible reduce must RE-DERIVE borrow (comparison gadget) OR carry Bennett garbage (ancilla ledger).
- [x] STEP 1.5b DONE `OurPerPrimeBodyRev2` (9 #verify_clean, fresh axioms clean, verified). loop4 REVERSIBLE
      REDUCE via BENNETT-GARBAGE (re-derive genuinely hard on CONTIGUOUS Q_result layout -- repo's only comparator
      regCompareXor is Cuccaro STRIDE-2, wrong layout; borrow not a fn of surviving state; NOT fundamentally
      irreversible, just missing a gadget). `contigReduceGateRev_agrees` (same Q_result/addend/carry/flag clean,
      differs ONLY on fresh garbage gPos) + `rowLoop4ContigRev_val` (full loop4 twin, same coset accum). ★ ANCILLA
      LEDGER FLAGGED: +1 garbage/reduce = +numWin4/prime (uncomputed at modexp end); the reversible twin trades
      MEASUREMENT for GARBAGE ANCILLAS (standard tradeoff; measured version = resource-optimal COUNT, twin = coherent
      correctness). ★★ NO FUNDAMENTAL IRREVERSIBILITY -- every stage (loop1/loop3/loop4 twin + loop2/cp/unloop2/3
      Gate) has a pure-Gate reversible twin. Our modexp CAN be a coherent QPE oracle.
- [x] STEP 1.5c DONE `OurPerPrimeBodyRevCompose` (5 #verify_clean, fresh axioms clean, verified). `perPrimeBodyRev`
      (pure Gate compose, `_isGate`), `perPrimeBodyRev_agrees` (register-level Q_result decode = measured, genuine
      value-equality via loop1Rev/loop3Rev pointwise + rowLoop4ContigRev_val + trailing cp/unloop frames; NO frame-
      composition obstacle; garbage gFam disjoint), `ourReadoutRev_eq` (Q_result = s + ourReadout under no-wrap),
      `ourSelectEHModexpRevOf_seed_readout` (SINGLE-branch collapse GENUINELY discharged, no hcollapse hyp).
      ★ THE ORACLE IS A PURE GATE computing s+ourReadout -> COHERENTLY CONTROLLABLE. Residuals: hL4inv (loop4 clean-
      input on shared state, disjoint-band restore) + general multi-branch selectGate collapse (now DIRECT EH-selectGate
      reuse since branch is a Gate).
- [x] STEP 1.5d ORACLE COMPLETE `OurSelectEHModexpRev` (5 #verify_clean, fresh axioms clean, verified). `g4inRev_
      Loop4WindowInvRev` (hL4inv DISCHARGED externally = measured Loop4WindowInv via copyResidueUp_reconstructs_
      windowInv + framed garbage-clean, no new fact). `ourSelectEHModexpRevOf` = real CoherentSelect.selectGate over
      (ell+m) exponent with OUR pure-Gate branch perPrimeBodyRev (`_isGate`). `ourSelectEHModexpRevOf_seed_readout_
      general`: decodeReg accBase = accResult + ourReadout e, collapse GENUINELY discharged (selectGate_applyNat_eq
      _branch on the Gate branch, NO hcollapse). `_wellTyped` + `_exp_preserved` (exponent read-only). Carried named
      plumbing (reducible): branch WellTyped/Avoids packaging (hbwt/hbe/hbs) + loop3-output clean (hL3*, from
      perPrimeBodyFront_disjoint). ★★★ ORACLE LAYER DONE: our modexp IS a coherently-controllable QPE oracle.
### ===> ORACLE LAYER COMPLETE (STEP 0-1.5d): our reused-layout approx modexp = coherent QPE oracle, s+ourReadout. <===
- [x] STEP 2 DONE `OurPeriodFinding` (5 #verify_clean, fresh axioms clean, verified). `ourPeriodFindingCircuitBR`
      = toUCom(oracle);bitReverseX;bitReverseY;twoRegIQFT (4-stage QPE, stages 2-4 REUSED UNCHANGED) + `_wellTyped`;
      `ourWeldedUniformState` (seed-swept two-reg uniform) + `_normSq_one` (via generic sum_normSq_uc_eval_preserved).
      ★ LAYOUT OBSTACLE RESOLVED: post-oracle stages act ONLY on the exponent window, NEVER the output register ->
      our contiguous Q_result vs EH strided is IRRELEVANT. Carried: hnorm (input normalization, EH EHTwoRegNormalization
      deferred) + oracle bundle + fit. General nx/ny/eBase (w4=1 not fixed).
- [x] STEP 3 DONE `OurResidueSeedIndep` (5 #verify_clean, fresh axioms clean, verified). `ourLoop4_output_seed_
      decomp` (loop4 output agrees on ALL non-Q_result wires across seeds -> ONLY Q_result seed-dependent; NO
      Q_result->scratch feedback, confirmed structurally via ContigLayout accBase<residBase, NO seed leak),
      `ourResidueBit_seed_indep`+`ourScratchWire_seed_indep` (residue/scratch=f(e) only), `ourResidueFactor_eq_one`
      (double-seed overlap residue factor=1). ★ THE DE-RISK CONFIRMED: our modexp cleanly serves as coherent oracle.
      Honest: proven for loop4 stage (the only one touching Q_result); prefix lift is a frame chain. General w4.
- [x] STEP 4 THE PIN DONE (soundness content) `OurRealFullOverlap` (11 #verify_clean, fresh axioms clean, verified).
      Pin GENUINELY at `ourReadout` (adversarial-confirmed: ALL truncCleanReadout occurrences are COMMENTS documenting
      what's AVOIDED; ourBAct uses ourReadout; false weld NEVER invoked). `ourPhiBodyOut` (mirror-phi, contiguous
      accum band via writeRegVal), `ourQResultSeedAgreement_count` (Q_result seed-agreement = W-dist(ourBIdeal,
      ourBAct) at ourReadout -- THE PIN, PROVEN via generic seed_agreement_count), `ourFullSeedOverlap_re_eq_legA`/
      `_hov_deficit` (abstract endpoint deficit at OUR bases, via reused ehFullOverlap_re_eq_legA/ehGlobalLinearDeficit
      _le), `ourRealOverlap_re_of_pin`/`_hov_deficit_of_pin` (physical overlap forms). Factorization: exponent-orth x
      residue-factor-1 (STEP-3 ourResidueFactor_eq_one, feeds via ourPhiBodyOut_agrees_off_qresult) x Q_result-seed-
      agreement. Honest remaining = `OurRealFullOverlapPin` (the ~400-line f_to_vec/exponent-orthonormality physical
      marginalization threading, carried named Prop, EH-analogue proven, NOT faked, NOT the false weld). SOUNDNESS
      ESTABLISHED: our modexp re-pins to the abstract overlap at ourReadout. General w4.
- [x] STEP 5-7 DONE `OurEHEndToEnd` (5 #verify_clean, fresh axioms clean, verified + adversarially read). ★★★★★
      HEADLINE `ourEH_end_to_end`: `(1 - 2*sqrt(2*(eps/S))/idealFloor)*(ekeraGoodFactor tau * ekeraBalancedFactor
      Delta tE tau) <= ourWeldedTauSuccessMass ... (ourWeldedUniformState ...) ... AND p*(d-p+2)=N AND p*p+N=(d+2)*p`
      -- FULL EH-welded Shor SUCCESS FLOOR + FACTORING through OUR reused-layout modexp (conclusion on OUR
      ourWeldedTauSuccessMass at OUR STEP-2 state, CONFIRMED not ehWeldedTauSuccessMass; pin at ourReadout).
      Proof GENUINELY composes ourA2_transfer_of_additive (from OUR additive endpoint) + ekera_hastad_recovery
      (factoring) + idealTauPlusEkeraSuccess (ideal mass, reused) + le_trans (mirrors the EH assembly). STEP 7
      `ourExpectedShots` (expectedShots_law, P_deviant:=dist/W). Generic upper chain (mul_transfer, ideal mass,
      ekera_hastad, expectedShots) REUSED UNCHANGED. General w4.

### ===> REBUILD MAIN ARC COMPLETE: full end-to-end Shor factors through OUR paper-faithful register-reused approx
###      modexp (ourEH_end_to_end), PARAMETERIZED general w4. Honest terminus below. <===
HONEST TERMINUS (carried, reducible/paper-deferred): (1) `hendpoint` reduces to STEP-4 deficit via
`ourWeldedAdditiveEndpoint_of_deficit`, which carries `OurRealFullOverlapPin` (the ~400-line f_to_vec/exponent-orth
physical marginalization -- EH-ANALOGUE PROVEN, known-provable plumbing) + `OurTauEventPhi/Psi` (Born-event
equalities, plumbing); (2) oracle plumbing hyps (branch WellTyped packaging, hL3*); (3) Assumption 1 (CRT coprime)
+ Assumption 2 (per-outcome deficit/hdistN) + RNS-invertibility + EHNoWrap -- SAME as the existing EH ledger; (4)
deferred residue NT (ourBIdeal=g^(x+dy)%N -- PAPER DEFERS); (5) ideal-mass floor + ideal-lattice side conditions
(paper eps-regime) + factoring data. This is the SAME conditional terminus as gidney25_welded_EH_end_to_end
_unconditional (for the EH's OWN circuit) PLUS our f_to_vec/event plumbing (the analogues the EH thread proved).
- [ ] STEP 5 `ourWeldedLinearDeficit_le` (instantiate generic ehGlobalLinearDeficit_le at our readouts; hdist from
      ourReadout_deviation_discharged; hfa/hfb/hmask regime).
- [ ] STEP 6 `ourEH_end_to_end` (reuse the whole upper chain: transfer -> ideal mass -> ekera -> factoring).
- [ ] STEP 7 expected shots (wire P_deviant := our dist/W).

## GAP 5 FULL-CLOSE (discharge the carried obligations -> only paper-deferrals remain)
- [x] `OurRealFullOverlapPin` DISCHARGED `OurRealFullOverlapDischarge.our_realFullOverlap_pin_holds` (5 #verify_clean,
      fresh axioms clean, verified). Pin at ourReadout CONFIRMED (truncCleanReadout only in "NEVER" comments). Mirrors
      EH ehRealFullOverlap_eq_fullSeedOverlap (generic f_to_vec/orthonormality reused) + OUR STEP-3 residue factor +
      STEP-4 Q_result agreement. Residual = ONE premise `OurPsiSeedSwapOffQBand` (full-oracle seed-swap off Q_result
      band -- STEP-3 proves it for the loop4 STAGE; frame-lift through prefix loop1/2/3/cp + select is the flagged piece).
- [ ] ★★★ P-GENERALITY GAP (analogous to w4=1 -- MUST parameterize, user directive): the reversible oracle is at
      numP=1 (`ourReadout 1` throughout STEP 1.5c/d) = a SINGLE-prime modexp (valid but DEGENERATE: one huge prime>N,
      defeats the ~1401-qubit small-primes design). Need the REVERSIBLE OVER-PRIMES FOLD at general |P|:
      `perPrimeBodyRevFold P := seqAll((range P).map perPrimeBodyRev)` + `_readout` (Q_result = s + ourReadout P e,
      mirror overPrimesFold_result_value for the reversible twin) -> lift oracle/STEP3/STEP4/pin/end-to-end to general P.
- [~] general-P upper chain + OurPsiSeedSwapOffQBand: `OurGeneralPUpperChain` (15 #verify_clean, fresh axioms clean,
      verified). STEP A fold WellTyped + STEP B general-P STEP 2 (ourPeriodFindingCircuitBR_fold + state + normSq) +
      STEP D pin at general P (`our_realFullOverlap_pin_holds_generalP`) DONE. STEP C: seed-swap frame engine +
      SwapOffQBand combinators PROVEN; prefix stages NO Q_result read (clean); BUT ★★★★★ CRITICAL FINDING (PROVEN
      `contigReduceGateRev_garbage_carries_borrow`): the Bennett-GARBAGE loop4 reduce copies the borrow (=top bit of
      SEED-loaded Q_result) into persistent garbage gFam, NEVER cleared -> GARBAGE CARRIES THE SEED -> OurPsiSeed
      SwapOffQBand is FALSE on the garbage wires for the raw garbage twin. The Bennett-garbage twin is NOT QPE-suitable
      (seed leaks). FIX = the FULLY-REVERSIBLE reduce (uncompute the borrow via a comparator, Gidney's actual reduce,
      NO garbage) -- repo lacks the CONTIGUOUS comparator (regCompareXor is Cuccaro stride-2).
- [x] ★★★★★ FULLY-REVERSIBLE loop4 reduce DONE `OurContigReduceFullRev` (13 #verify_clean, fresh axioms clean,
      verified). THE DEEPEST OBSTACLE CLOSED. `contigReduceGateFullRev` (pure Gate, NO mz, NO garbage) +
      `contigReduceGateFullRev_agrees` (value=measured contigReduceGate, flag GENUINELY clean=false, t-reg + comparator
      scratch restored) + non-vacuity witness (theorem, n=2 trunc=3 borrow case). ★★★ KEY PROVEN FINDING
      `borrow_rederive`: the borrow b0 is NOT re-derivable from the surviving result y + trunc alone (impossible: both
      b0 values span y in [0,trunc)); it IS re-derivable IFF the table value t is kept LIVE: `b0 = (y+t+(2^(n+1)-
      trunc)).testBit(n+1)`. So the reduce keeps a LIVE t-register + re-derives via relocatedAdderCircuit as a
      REVERSIBLE COMPARATOR (add y, add t, add 2^(n+1)-trunc into clean scratch -> bit n+1 = borrow -> CX-clear flag ->
      reverse comparator). This is EXACTLY Gidney's real design (keep the operand live to re-derive the borrow); the
      measured mz is a resource optimization on a re-derivable wire. General n/trunc, w4-INDEPENDENT (structurally avoids w4=1 trap).
- [x] loop4 full-rev twin DONE `OurLoop4FullRev` (11 #verify_clean, fresh axioms clean, verified). `contigLookupSub
      StepFullRev` (t-LIVE subtract-half: tRead loads t from PERSISTENT residue window [not uncomputed scratch -> Bennett
      un-load sound] ; complement-subtract ; contigReduceGateFullRev ; tRead un-load) + `_val` (=measured); `rowLoop4
      ContigFullRev` + `_val` (=measured coset accum, FULLY clean invariant Loop4WindowInvFullRev: flag + BOTH t-regs
      clean) + `_isGate`; ★ `rowLoop4ContigFullRev_seed_indep` (ONLY Q_result seed-dependent, NO garbage wire -- the
      seed-leak REMOVED at loop4). t-unload obstacle RESOLVED (read t from live residue window). General w4.
- [x] perPrimeBodyFullRev DONE `OurPerPrimeBodyFullRev` (5 #verify_clean, fresh axioms clean, verified). Pure Gate
      (clean loop4, extra scratch loaded/unloaded WITHIN loop4 so output unaffected) + `_agrees` (value=measured, via
      rowLoop4ContigFullRev_val) + ★ `perPrimeBodyFullRev_swapOffQBand` (GARBAGE-FREE seed-swap, GENUINELY discharged
      from rowLoop4ContigFullRev_seed_indep -- NO garbage premise, contrast the garbage twin's FAILING hbody). Seed-leak
      REMOVED at body level. Honest: full loop4 SwapOffQBand over comparator scratch cmp/cad = mechanical frame plumb.
- [x] ★★★★★ CLEAN upper-chain + UNCONDITIONAL PIN DONE `OurCleanUpperChain` (12 #verify_clean, fresh axioms clean,
      verified). `perPrimeBodyFullRevFold` (|P|-fold clean body) + `_readout` (=s+ourReadout P e) + `_swapOffQBand`
      (GARBAGE-FREE, genuine theorem no premise), `ourSelectEHModexpFullRevFoldOf` (clean oracle) + `_seed_readout`,
      `ourCleanP_psiSeedSwap_offQBand` (OurPsiSeedSwapOffQBand DISCHARGED), ★★ `our_realFullOverlap_pin_holds_clean`
      = the PIN UNCONDITIONAL (NO seed-swap hyp, pinned at ourReadout, general w4+P). SEED-LEAK FULLY RESOLVED.
      Residuals = comparator-scratch frame plumb (mechanical) + hstepClean (same as measured fold) + select glue.
- [x] ★★★★★ FINAL clean end-to-end DONE (4 files, all fresh axioms {propext,Classical.choice,Quot.sound}, verified
      first-hand). `OurCleanPeriodFinding.lean` = STEP 2 on the clean oracle (ourWeldedUniformState_clean + normSq).
      `OurCleanEHEndToEnd.lean` = `ourTauEventPsi_clean_holds` (psi-event DISCHARGED, EH marginal mirror) +
      `ourEH_end_to_end_clean` (headline on the clean state, at ourReadout, general w4/P, + factoring).
      `OurCleanHovReconcile.lean` = `ourClean_hov_reconciliation_holds` PROVES the hov reconciliation (mirror of
      EH-PROVEN ehPhiUnit_welded_overlap_eq; WAS carried) -> `ourEH_end_to_end_clean_reconciled` drops hrec.
      `OurCleanEndToEndViaPin.lean` = `ourEH_end_to_end_clean_via_pin` BUILDS the UNCONDITIONAL pin
      (our_realFullOverlap_pin_holds_clean) + CONSUMES it (ourRealOverlap_hov_deficit_of_pin), hswap DISCHARGED.
      Residual = paper deferrals (Assumption1/2 via deviation bounds, EHNoWrap, residue NT, lattice) + EH's own
      carried peak law hev_phi(=hid) + input Parseval hnorm + readout obligation hQpsi.
- [ ] Optional (match EH exactly): discharge hphi (ourPhiUnitFn_normSq_one -- needs concrete ourSeedInput + injectivity
      Parseval, currently kept GENERAL) + hQpsi (bit read-off via seed_readout + hstepClean decode->testBit bridge).
- [x] oracle plumbing DONE `OurOraclePlumbing` (11 #verify_clean, fresh axioms clean, verified). `perPrimeBodyRev
      _wellTyped` (all 8 stages' WellTyped GENUINELY composed bottom-up: copyWindowTo/unaryQROMAtRev/relocated/
      prepMasked WellTyped + loop2/3/unloop reused via wellTyped_le), `perPrimeBodyRev_avoids_exponent`/`_scratch`
      (via wellTyped_avoids, exponent external above footprint), `ourSelectEHModexpRevOf_seed_readout_general_pkg`
      (5 select-plumbing hyps -> 1 body WellTyped + 3 placement inequalities). Remaining hL3* = input-STATE facts
      (correctly forwarded, not plumbing). General w4.
- [ ] `OurTauEventPhi/Psi` + `hphi` (ideal state normSq; hpsi=STEP2 done): marginal-to-event bridge (EH analogue).

## Log (newest first)
- GAP 4 (full-Shor wrap) scoped: transport into existing EH theorem via the metric bridge. W0 numerics next.
- GAP 1 CLOSED; GAP 2b fold VALUE + GAP 3 CRT+deviation+capstone STRUCTURALLY CLOSED (~16 verified steps).
- (starting) Step 1a launched.
