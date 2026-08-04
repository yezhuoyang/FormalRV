/-
================================================================================
  AUDIT — gidney-2025, RSA-2048 <1M qubits <1 week (arXiv:2505.15917)
================================================================================
  Per-paper audit folder, uniform structure (Hardware · SystemZones · L1_Algorithm ·
  L2_Arithmetic · L3_PPM · L4_Code · Verifier · Codegen).  Every file lives in ONE
  flat namespace `FormalRV.Audit.Gidney2025`.  Strength: the CFS residue-arithmetic
  engine (L2) is axiom-clean.  See `Gidney2025/README.md`.

  Verify:  `lake build FormalRV.Audit.Gidney2025`
-/
import FormalRV.Audit.Gidney2025.Hardware
import FormalRV.Audit.Gidney2025.SystemZones
import FormalRV.Audit.Gidney2025.L1_Algorithm
import FormalRV.Audit.Gidney2025.L2_Arithmetic
import FormalRV.Audit.Gidney2025.L3_PPM
import FormalRV.Audit.Gidney2025.L4_Code
import FormalRV.Audit.Gidney2025.Verifier
import FormalRV.Audit.Gidney2025.Codegen
import FormalRV.Shor.CFS
import FormalRV.Shor.EkeraHastad.EkeraHastad
import FormalRV.Shor.EkeraHastad.EkeraCombinatorics
import FormalRV.Shor.EkeraHastad.EkeraEndToEnd
import FormalRV.Shor.EkeraHastad.EkeraHastadCircuit
import FormalRV.Shor.EkeraHastad.EkeraHastadCircuitMeasurement
import FormalRV.Shor.EkeraHastad.EkeraHastadOracleGate
import FormalRV.Shor.EkeraHastad.EkeraHastadOracleCorrect
-- THEOREM A (classical lattice post-processing, DETERMINISTIC core): the Ekerå–Håstad measurement
-- `(j,k)` UNIQUELY determines the short discrete log `d` on any good, separating outcome — a genuine
-- recovery FUNCTION `ehRecover` that PROVABLY equals `d`, replacing the idealized `hrecover := fun _ => d`.
import FormalRV.Shor.EkeraHastad.EHRecovery
-- THEOREM A follow-on (PROBABILISTIC remainder): the good-AND-separating fraction bridge (Ekerå
-- Lemma 2). The non-separating bad-set characterization is PROVEN; the retained per-run success ≥ c/8
-- with TOTAL recovery (via the real `ehRecover_eq_d`) is PROVEN from the named fraction obligation
-- `EHSeparatingFractionBound` (the elementary union bound is insufficient for ℓ ≤ m — honest gap-map).
import FormalRV.Shor.EkeraHastad.EHSeparatingFraction
-- THE CORRECT (MULTI-RUN) recovery: the single-run EHSeparating is VACUOUS at GE2021 params (Dirichlet;
-- ℓ=m−20 ⇒ no separating j). The s-run separating predicate + `eh_multirun_recovery_unique` /
-- `ehMultiRecover_eq_d` PROVE unique/total recovery from `s` good pairs jointly (non-vacuous for m<s·ℓ);
-- the separating FRACTION is the named Ekerå-Lemma-2 obligation (1702.00249 lemma:lattice).
import FormalRV.Shor.EkeraHastad.EHMultiRunSeparating
-- The cost-optimal canonical windowed multiplier `gcMul` imported into this audit: Shor success ∧
-- per-window count PROVEN EQUAL to the loop-body cost model `lookupCost + addCost` (gadget-for-gadget,
-- no over-count) ∧ canonical in-register output `(a·x) mod N < N` (no coset rep / no adaptOut).
import FormalRV.Audit.Gidney2025.GidneyCheapModMulConnection
-- L5a computable recovery + L6 expected-shots law + the PAPER-FAITHFUL E(shots) end-to-end headline:
-- the WELDED-PLUS E(shots) "factors RSA-2048" capstone (per-outcome Assumption 2, subsuming the aggregate;
-- the s-run recovery floor on the ACTUAL welded independent-shots mass `weldedSepGoodMass`; the tracked
-- `P_deviant = ehWeldedCanonicalDeficit`; and the RSA factor recovery).
import FormalRV.Shor.EkeraHastad.EHRecoveryComputable
import FormalRV.Shor.EkeraHastad.EHExpectedShots
import FormalRV.Audit.Gidney2025.Recovery.EHWeldedExpectedShotsEndToEnd
-- CLAIM 2 (resource layer): a FULL resource vector (T/Toffoli/CNOT/meas/depth/qubit) carried by the
-- SAME object as the semantic success -- the value-bridged EFFICIENT coherent oracle
-- `ehCoherentModexpOracle2` (welded to the SELECT via `ehCoherentModexpOracle2_seed_bridge`). The
-- `comRVec` vector is exact in the object's own counters; T/Toffoli close to a single named
-- multiply-fold term (`gidney25ResidueToffoliObligation`), the only sub-gadget without an exact count.
import FormalRV.Audit.Gidney2025.Resource.EHCoherentOracleResourceVector
-- CLAIM 2 GAP 2 (transport the success capstone onto the efficient oracle): the SG2 marginal-congruence
-- CRUX, PROVEN from the certified seed bridge (`ehEffOracle_welded_state_congr` / `_marginal_congr`,
-- forall-e side conditions DISCHARGED), + honest stop at the oracle-dimension-mismatch residual that
-- blocks the full weld (eff oracle needs dim' > selectModexpDim; see file header R1/R2/R3).
import FormalRV.Audit.Gidney2025.Recovery.EHEffOracleMarginalCongr
-- MILESTONE 1 (paper-realization rebuild): ONE composed real-gadget modexp circuit
-- `gidney2025RealModexp` (Babbush unaryQROMAt + measured adders + Berry phaseupSkeleton,
-- sequenced over the 8-row schedule with per-window RNS tables) whose OWN `EGate.toffoli`
-- = 736656750 (per-shot) and reaches the ToffoliReproduction headline 6777242100 via the
-- paper's E(shots)=9.2 -- count on the object itself, NO proxy, NO value-bridge for the count.
-- NOT yet proven to factor (M2) nor transported to the EH chain (M3).
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpCircuit
-- The COMPOSITION of M1's eight rows into one object, plus its per-shot count.  Landed
-- 2026-07-25: `gidney2025RealModexp` had been named in eight docstrings (including as an
-- object whose count was "PROVEN at 736656750") while having no `def` anywhere.  It now
-- exists, and `toffoli_gidney2025RealModexp = 736656750` is a theorem about that term.
-- Separate module because `RealModexpCircuit` elaborates near the 8 GB per-process cap.
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpComposed
-- MILESTONE 1.5 (connected topology): `gidney2025RealModexpConnected` reuses M1's real
-- gadget bodies but on the paper's CONNECTED layout -- a SHARED accumulator (qDlogAcc /
-- qAccAcc) threaded across windows with per-window exponent addresses. The count CARRIES
-- unchanged (EGate.toffoli = 736656750; placement-generic anchors, no routing added), and
-- the connectivity witnesses prove consecutive windows share the accumulator index (vs M1's
-- disjoint). Sets up M2 (value) as well-posed; value NOT yet proven.
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpConnected
-- MILESTONE 2 (partial): VALUE-correct loop1 on the connected object. The M1 body was
-- value-MISALIGNED (lookup wrote {2,4,6,...}, the measured adder reads read_idx {0,3,6,...},
-- no addend uncompute -> computed nothing). Fixed by reusing the value-verified n-cost
-- `gidneyLookupAddStep` (acc += T[v] proven), whose EGate.toffoli EQUALS loop1BodyPlain's,
-- so the count CARRIES unchanged (736656750). `rowLoop1V_body_value` proves the per-body
-- value on the SAME object that carries the count. Full modexp value (fold/RNS/eps-bound)
-- NOT proven -- see header honest-stops.
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValue
-- MILESTONE 2 piece-1 (fold): the reusable per-window FOLD BRIDGE
-- `accumulating_fold_bridge` (accumulator-invariant induction over seqAll, generic in the
-- step gadget -- loops 2-4 reuse it) + `rowLoop1V_accumulates` (loop1 row accumulates
-- Sum_k Tfam_k[v] on its OWN applyNat, given the per-step returns-clean hypothesis). HONEST
-- STOP: gidneyLookupAddStep is FIXED-address so this is a single-address sum, NOT the windowed
-- dlog sum (needs per-window addressing = cuccaro multiplyAddAt_fold, which changes the count).
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFold
-- MILESTONE 2 piece-1 (S1 CLOSED): the FULL returns-clean of the measured lookup-add step
-- (`LoopStepInv_step`) -- target=sum, read/carry/ancilla clean, address/control preserved --
-- discharges the fold's per-step hypothesis, so `rowLoop1V_accumulates_uncond` is UNCONDITIONAL:
-- rowLoop1V accumulates Sum_k Tfam_k[v] on its OWN applyNat, count still 736656750. HONEST: this
-- is a FIXED-address sum (S2 unresolved -- gidneyLookupAddStep is fixed-address; the windowed dlog
-- sum needs per-window addressing = the Gate-only Adder machinery extended to measured EGate).
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1
-- MILESTONE 2 piece-1 (S2 resolved at step level, "b3"): per-window addressing at n-cost.
-- CORRECTS the earlier "trilemma is fundamental" stop: `copyWindowTo` is Toffoli-FREE, so
-- `mWindowStep = copy(window j -> gLookAddr) ; gidneyLookupAddStep ; uncopy` has EGate.toffoli
-- (2^w-1)+(n+2) [n-cost, `toffoli_mWindowStep`] AND per-window value [`mWindowStep_value`: address
-- loaded per-window from yBase+j*w, acc advances by T[window_j]]. Per-window addressing + value +
-- n-cost on ONE measured object -- the b2 ModExpAtUnmul agreement (cuccaro 2n, state-only) was NOT
-- needed. Remaining: fold over windows -> dlog sum -> loop1 residue (next round).
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpPerWindow
-- MILESTONE 2 piece-1 COMPLETE for loop1: fold the per-window measured step into the loop1
-- WINDOWED DLOG SUM on the object's own applyNat + connect to the residue. `rowLoop1Fold`
-- accumulates Sum_k Tfam_k[windowVal w e k] (PER-WINDOW addresses, `rowLoop1Fold_accumulates`),
-- count `toffoli_rowLoop1Fold = numWin*((2^w-1)+(n+2))` (n-cost carried -- copies Toffoli-free),
-- and `rowLoop1Fold_residue` (with Tfam=windowDlog D w): the object's register decodes to the true
-- windowed dlog sum AND that sum reconstructs modexpProd%pj via dlog_value_heart_windowed (modulo
-- no-overflow hnw + table contract hD). The object COMPUTES loop1, not just counts. M2 rows 2-4 +
-- piece 2 (RNS reconstruction, eps-bound) remain.
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1Fold
-- MILESTONE 2 loop2 CLOSED (mod-(pj-1) reduction, by REUSING the integrated mod-N reduce):
-- `loop2ReduceFold_value` = the object's applyNat register holds the REDUCED windowed dlog sum
-- (loops 1+2 combined, per-window reduce); `loop2_residue` reconstructs modexpProd%pj via
-- dlog_value_heart_windowed UNCONDITIONALLY (drops loop1's hnw no-overflow -- the len(p) win).
-- The general-table generalization of modNStepInv_step was CLEAN; the ModReduceContract
-- abstraction (separate redGate) was correctly BYPASSED (addend-liveness blocked it). Count
-- HONESTLY GROWS (cuccaro reduce, not force-carried to 736656750; different track from b3 loop1).
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2
-- MILESTONE 2 loop2 on the MEASURED/EGate track (track-unification with loop1): `rowLoop2Measured`
-- is a measured EGate object (measWindowedModNMulT, measModNLookupAddStep = mz-uncompute swap of
-- the cuccaro step). `rowLoop2Measured_eq_cuccaro` welds its EGate.applyNat to loop2ReduceFold's,
-- so `rowLoop2Measured_value` (reduced dlog sum) + `rowLoop2Measured_residue` (modexpProd%pj,
-- UNCONDITIONAL) transport verbatim; `toffoli_rowLoop2Measured = numWin*(4*w*2^w+8*bits)` is the
-- measured n-track cost (saves 4*w*2^w/window vs cuccaro; honestly grows, NOT force-carried).
-- loops 1-2 measured value now on ONE track (both EGate: rowLoop1Fold + rowLoop2Measured).
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Measured
-- MILESTONE 2 loop3 measured -- PARTIAL. Control-over-EGate is SOLVED (case c): the mask-based
-- controlled MEASURED multiply `cGcMulEncodeGateControlledLocal` exists (measure-under-control
-- handled by the ctrlMaskRead data-gate). `rowLoop3Measured` folds it (measured n-track object +
-- exact count `toffoli_rowLoop3Measured`, 92 at the witness). VALUE closed = the fixed-control
-- PRODUCT (∏_k a_k)·x mod N / identity (`rowLoop3Measured_value`). HONEST-STOP: the per-bit
-- EXPONENTIATION g^E = ∏_k a_k^{E.testBit k} is NOT reached -- cGc controls on its INTERNAL ancilla,
-- not an EXTERNAL exponent bit; needs a measured controlGate-on-exponent-wire variant (mask E.testBit k
-- into cGcLocalCtrl, restore clean). So loops-1-2-3 residue is NOT yet physically computed measured.
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3Measured
-- MILESTONE 2 loop3 EXPONENTIATION -- the per-bit obstacle is now CLOSED. `rowLoop3Exp` folds the
-- verified routed stage `GidneyRoutedStage.routedStageAt` (two T-free CNOTs mask the EXTERNAL exponent
-- bit `eBase+k` into cGc's local control, run the shifted controlled multiply, restore clean). VALUE:
-- `rowLoop3Exp_value` lands g^E = ∏_k (a k)^{E.testBit k} mod N (`expFold`) on the object's OWN
-- EGate.applyNat -- GENUINE per-bit selection (witness E=2=0b10 -> expFold=2, not the R-measured
-- product 1). COUNT reconciliation (HONEST): this is the UN-windowed, PER-BIT-CONTROLLED technique,
-- which the paper EXPLICITLY optimizes away (main.tex:931-941 "windowing ... two multiplications are
-- saved by initializing the accumulator using a lookup"). The count-model loop3 (`loop3BodyPlain` =
-- lookup + 2 UNCONTROLLED `gidneyAdderMeasured`) is FAITHFUL to the paper's windowed-lookup exp -- the
-- exponent WINDOW addresses the lookup, so the multiplies stay uncontrolled (plain adds). So 736656750
-- does NOT carry through this per-bit object, and that is NOT a paper undercount: per-bit control
-- doubles the adds (`gidneyAdderMeasuredControlled_doubles`: 2n vs n) AND drops the w3 exponent
-- windowing -- both are penalties of MY technique choice, not the paper's. A paper-count-matching loop3
-- needs windowed-LOOKUP exp (exponent-window lookup selects the multiplicand), a separate larger build.
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3Exp
-- MILESTONE 2 loop3 WINDOWED (technique B, the paper's actual loop3) -- DE-RISK SPIKE.
-- `RealModexpLoop3WindowedStep`: the load-bearing primitive CLOSED -- a MEASURED window-VALUE-selected
-- modular multiply mod p (multiplier chosen at RUNTIME by an exponent-register window, not a classical
-- constant, not a per-bit control). `measSelMul_value` (accumulator = (mFam vExp * sMul) % p) + transport
-- `measSelMul_eq` (measured = reversible, reusing the loop2 mz-clear crux mzClear_eq_lookupRead_on_loaded
-- VERBATIM). Witness uses a NON-constant family + proves the result is neither identity nor add (a genuine
-- multiply). This is the primitive every prior loop3 lacked (constant multiply / single-bit control).
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3WindowedStep
-- `RealModexpLoop3Windowed`: the value CORE assembled -- hsel physically DISCHARGED (concatExpWord double-
-- copy, exponent value into every mul-window's high address bits); multiplicative fold `expProdFold` +
-- DIGIT COLLAPSE `expProdFold_collapse` = g_p^S mod p; per-step quantum realization `rowLoop3Windowed_value`.
-- TWO HONEST-STOPS: (A) the single M-step quantum object threading g_p^S IN PLACE needs the measured
-- swap-back / state-restoration of windowedModNMulInPlace (not built; the value is per-step + classical
-- collapse). (B) COUNT does NOT match the count-model's 49/window (`measured_step_count_neq_countModel`,
-- 1872 != 49) -- because a value-faithful loop3 body reads a 2*w3 CONCATENATED lookup address (verified
-- first-hand: paper reference code detailed_example_code.py:193 `(Q_l1 << window3b) | Q_l0`), while the
-- count-model + paper TALLY (main.tex:1059) + cost model (gidney2025_cost.py:47) charge only w3. So the
-- count-model's w3 body lookup is NARROWER than the reference code's actual 2*w3; matching value (2*w3)
-- and matching the count-model (w3) are in genuine tension. Whether w3 is a defensible AMORTIZATION (the
-- exp-window iteration is constant across the inner acc-window loop, so a nested-unary QROM could share it)
-- or an undercount turns on the paper's UNSHIPPED scatter_script -- flagged, not asserted either way.
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3Windowed
-- MILESTONE 2 loop3 LOOKUP-COST AUDIT -- the 2*w3-vs-w3 fork, DUE-DILIGENCED to EXPLAINED (no undercount).
-- The value-faithful loop3-body lookup is genuinely 2*w3: the proposed "share the exponent-window unary
-- iteration" amortization is REFUTED within the repo's VERIFIED cost law (`toffoli_unaryQROMAt = 2^d - 1` is
-- WIDTH-ONLY; `bodyLookup_cost_is_width_only` proves same-width reads cost the SAME regardless of table, so a
-- 2*w3 read is 2^(2*w3)-1, Cartesian AND-tree, no sharing primitive). ★ VERDICT via OBTAINING + RUNNING
-- Gidney's shipped counting script (Zenodo DOI 10.5281/zenodo.15347487, `facto` pkg): his cost estimator
-- `_estimate_cost_loop3` charges the body lookup at N = 1<<(window3a+window3b) = 2^(2*w3) (NOT w3), and
-- running it at the RSA-2048 optimum yields per-factoring 6,497,351,306 = 6.5e9 with loop3/unloop3
-- `qrom[N=64]` (64 = 2^(2*3)). So Gidney's headline ALREADY charges 2*w3 -- NO undercount. The paper tally
-- CELL (main.tex:1059, "w3") is a display simplification; the repo's OWN grid_search reimplementation
-- followed that cell and undercounts -- Gidney's script does not. The `..._w3_undercount_vs_valueFaithful`
-- / `..._w3_reimplementation_gap_estimate` theorems quantify the repo-reimplementation's ~23% error, NOT a
-- Gidney-headline gap. All shipped artifacts (reference code, tally startup row, Gidney's windowed-exp cost,
-- and now the run cost script) agree on 2*w3.
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3LookupAudit
-- MILESTONE 2 loop3 IN-PLACE (technique B) -- the MEASURED, IN-PLACE windowed exponentiation, hrun DISCHARGED.
-- `RealModexpLoop3InPlaceStep`: the ONE-window measured in-place selected multiply `selMulInPlace` with FULL
-- state restoration on the MEASURED object's own EGate.applyNat (`selMulInPlace_value`): a `ModNMulReady`
-- state y<p maps to `ModNMulReady` with y-value (mSel*y)%p, the running product threaded IN PLACE by the
-- acc<->y swap-back (measured=reversible transport `selMulInPlace_eq`, both passes via the general-start
-- `measWindowedModNMulT_eq_acc`). The multiplier mSel is BAKED into the Tselc table (the layout that admits a
-- swap-back; the in-word concatExpWord split does NOT -- honest finding in the step-file header).
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3InPlaceStep
-- `RealModexpLoop3InPlace` (BRACKET A: mod-p, CLASSICAL exponent): the FOLD -- `rowLoop3InPlace` is the M-fold
-- of `selMulInPlace` over the exponent windows. `rowLoop3InPlace_value` reaches g_p^S MOD P from y=1, DISCHARGING
-- `hrun` MECHANICALLY (the swap-back threads the running product by induction, `rowLoop3InPlace_correct` -- not an
-- assumed digit-recompose). COUNT at Gidney's actual w=2*w3 lookup (`toffoli_rowLoop3InPlace_gidney2w3`, per-pass
-- 4*(2*w3)*2^(2*w3)+8*bits = his real 2^(2*w3)-addressed cost). Witness g_2^3 mod 5 = 3. ★ HONEST CAVEAT: `S` is a
-- CLASSICAL Nat PARAMETER of the gate def (the multiplier per window is baked classically), NOT read from a quantum
-- register -- so this is the mod-p in-place exponentiation for a KNOWN exponent, NOT loop3's quantum-superposition S.
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3InPlace
-- `RealModexpLoop3InPlaceQuantumExp` (BRACKET B: genuine QUANTUM separate-register, but mod 2^bits COSET): the
-- FIXED measured gate `measWindowedExpInPlaceQ` (NO exponent parameter) whose `_correct` proves, for ANY e held in a
-- SEPARATE register, y <- g^e*y MOD 2^bits with the EXPONENT REGISTER PRESERVED (transported from the proven coherent
-- `windowedExpInPlaceQ`). DECISIVE non-degeneracy `measWindowedExpInPlaceQ_fixed_gate_witness`: the SAME gate on
-- inputs differing ONLY in the exponent register gives 3^1 mod 8 = 3 vs 3^2 mod 8 = 1 -- genuine quantum selection,
-- not a bake. COUNT at 2^(wE+wM)=2^(2*w3) concatenated address. ★ HONEST CAVEAT: mod 2^bits (coset/runway), NOT mod p.
-- ★★ NET (loop3 in-place status): the two HARD properties -- (mod-p reduction) and (quantum separate-register
-- selection) -- are each proven IN-PLACE at Gidney's 2*w3, but on SEPARATE objects (A has mod-p+classical-exp; B has
-- quantum-register+mod-2^bits). loop3 computing g_p^S MOD P from a QUANTUM exponent on ONE object is NOT yet closed;
-- the RESIDUAL is the measured mod-p concatenated step reading the exponent from a separate register (measModNLookupAddStep
-- over a mod-p expTable + its per-step value/frame proof, ~500 lines mirroring expStepInv_step at mod-p).
import FormalRV.Audit.Gidney2025.Modexp.Loop3Exp.RealModexpLoop3InPlaceQuantumExp
-- `RealModexpLoop3ModP` (FUSION -- the residual named above, FULLY CLOSED): the MEASURED, IN-PLACE, EXACT-mod-p windowed
-- exponentiation with the multiplier RUNTIME-SELECTED by the SEPARATE quantum exponent register (Bracket B's copyWindowAt
-- concatenated addressing) + Bracket A's swap-back, but with the inverse pass cancelling via the MULTIPLICATIVE inverse
-- (`modP_unit_clear`) -- resolving the earlier honest-stop that the additive-inverse cancellation breaks under mod-p.
-- `measWindowedExpModP_value` = the FULL fold over ALL numExpWin exponent windows: on a clean ExpModNStepInv input the
-- FIXED gate (exponent-parameter-FREE) computes y <- (g_p^e * y) % p EXACT, exp register PRESERVED, `hrun` a CONCLUSION,
-- for ANY register-borne e. The whole-gate LOCALITY frame is also DISCHARGED as a theorem (`measWindowedExpModP_boundedBy_holds`
-- via WellTypedAt->boundedBy) so the gate is ready to COMPOSE in the assembly. Count at Gidney's 2*w3.
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP
-- ★★★ MILESTONE: loop3's per-prime residue g_p^S mod p on ONE measured object from a QUANTUM exponent, at Gidney's 2*w3.
-- `RealModexpLoop3QuantumModP` PACKAGES the fusion at y=1, wE=wM=w3: `rowLoop3QuantumModP` is the FIXED gate (NO exponent
-- parameter), `rowLoop3QuantumModP_value` lands the y-register at g_p^S % p (EXACT mod p, exponent register PRESERVED),
-- UNCONDITIONALLY on a clean ExpModNStepInv input (standard side-conditions only: prime, invertibility, lossless windowing).
-- COUNT `toffoli_rowLoop3QuantumModP = numExpWin*(2*(numWin*(4*(2*w3)*2^(2*w3)+8*bits)))` on the object's OWN EGate.toffoli
-- at Gidney's 2^(2*w3) concatenated lookup. FIXED-GATE non-degeneracy witness (verified first-hand): the SAME gate on the
-- LITERAL clean input gives S=2 -> 2^2%5=4 and S=3 -> 2^3%5=3 (genuine register-borne quantum selection) with 2^3%5=3 != 8=2^3%2^4
-- (mod-p EXACT, not mod-2^bits). This is loops 1-2-3 now each a single measured object at the paper's real cost; loop3 CLOSED.
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3QuantumModP
