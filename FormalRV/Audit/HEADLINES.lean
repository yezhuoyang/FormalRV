/-
  # FormalRV.Audit.HEADLINES — the single build-gated headline ledger

  THE one file a reviewer opens to see what this repo claims, and the one place the
  build enforces it.  Each paper's headline capstone theorem is (a) imported DIRECTLY
  from its defining module — not via umbrella shims — and (b) re-gated here with
  `#verify_clean` (hard build error unless the proof is complete and uses only
  `{propext, Classical.choice, Quot.sound}`; see `FormalRV/Verifier/ProofGate.lean`).

  Why direct imports matter: previously each capstone reached the default build only
  through long single-importer umbrella chains — deleting ONE import line silently
  dropped a capstone *and its definition-site gates* from `lake build` while the build
  stayed green (the "detached root" failure recorded in the GE2021 gap map).  With this
  file in the `FormalRV.Audit` closure, renaming, moving, breaking, or detaching any
  headline fails the build loudly.

  The theorem STATEMENTS (and their honest hypothesis ledgers — Assumption 1/2,
  EHNoWrap, regime side-conditions, …) live with their proofs; this file adds no
  mathematical content and never restates them.  Per-paper routing: the README next to
  each imported module.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021FromZeroEndToEnd
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettMeasuredDensity
import FormalRV.Audit.GidneyEkera2021.Oracle.MeasuredPC.EHMeasuredUnaryPCSCFused
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitPhys
import FormalRV.Shor.CFS.EHWeldedEndToEndUncond
import FormalRV.Shor.CFS.MaskVacuityCertificates
import FormalRV.Audit.Gidney2025.Recovery.EHEffOracleMarginalCongr
import FormalRV.Audit.CainXu2026.PhysCoreFieldLedger

/-! ## Gidney–Ekerå 2021 (“How to factor 2048 bit RSA integers in 8 hours…”) -/

-- From-|0…0⟩ end-to-end: literal circuit, quantum success + s-run + E(shots) + recovery + factoring.
#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021FromZeroEndToEnd.ge2021_from_zero_end_to_end

-- Measured-DENSITY success on the literal measured Bennett pipeline at the count-optimal oracle.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.ehMul_from_zero_measured_density_success_BennettRev

-- Fused semi-classical measured-unary oracle: factoring AT the paper's Toffoli count.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.ge2021_measuredUnaryPCSC_fused_factors_at_paper_count

-- Physical from-|0…0⟩ RESOURCE circuit: multi-run separating success, end to end.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys.ge2021_realCircuit_multiRun_separating_end_to_end_phys

/-! ## Gidney 2025 (“How to factor…​ with less than a million noisy qubits”) -/

-- WITHDRAWN 2026-07-25. `gidney25_welded_EH_end_to_end_unconditional` was listed here as the
-- Gidney-2025 headline ("whole Ekerå–Håstad arc welded end-to-end, A2 additive endpoint
-- discharged").  It was axiom-clean and VACUOUS — four of its own hypotheses (`hS`, `hN`, `hfa`,
-- `hmask`) are jointly unsatisfiable, because the paper's mask proportion `S ∈ (0,1)` was typed
-- `Nat` with `0 < S`.  `#verify_clean` checks axioms only and cannot see vacuity, which is why a
-- green gate here meant nothing.  The theorem is deleted; the demonstrated contradiction is now
-- itself a gated theorem.  See `FormalRV/Shor/CFS/EHWeldedEndToEndUncond.lean`.
--
-- Gidney 2025 therefore has NO end-to-end success headline at present.  What it does have is the
-- unified Claim-2 ledger below (sound, but conditional on Assumption 2).
#verify_clean FormalRV.CFS.ehWelded_hypotheses_are_inconsistent

-- ⛔ THE WITHDRAWAL WAS INCOMPLETE (found 2026-07-26).  The identical four-hypothesis bundle is
-- still carried by SEVEN further `#verify_clean`-gated theorems that CI compiles today, including
-- `CFS.ehPhiUnit_A2_transfer_unconditional` — the theorem whose own docstring calls it "THE A2
-- ADDITIVE ENDPOINT, UNCONDITIONAL … the A2 TERMINAL", and which `claims.yaml` and the project
-- notes recorded as the Gidney-2025 A2 achievement.  The 2026-07-25 note asserting that "the
-- char-sum machinery in EHWiringPhiCharSumClose.lean SURVIVES this withdrawal, and is unaffected"
-- is false for that file's headline endpoint.
--
-- ROOT CAUSE — a modelling error, not a typo.  `ehGlobalOverlapGen (D M) base actual W` sums over
-- `Fin M × Fin D`, so `D` IS the state space's dimension, and the fit hypothesis is load-bearing
-- (it computes a window-intersection cardinality).  Leg A instantiates BOTH the ambient dimension
-- and the mask scale base at `Q = N/2^t`, so a masked window of width `W ≥ S·Q` is required to fit
-- inside a space of dimension `Q`.  The wrapper is satisfiable alone (base = 0); it collapses only
-- once the base is `ehBIdeal`, which is ≥ 1 — which is why every local check passed.
--
-- These gates are the sweep: each proves ONE site's hypotheses contradictory, `no_parameters_…`
-- proves no parameter choice anywhere satisfies the bundle, and the last two prove the REPAIRED
-- shape satisfiable — so the repair target is itself machine-checked rather than hoped for.
#verify_clean FormalRV.CFS.MaskVacuity.no_parameters_satisfy_maskBundle
#verify_clean FormalRV.CFS.MaskVacuity.site1_A2_transfer_unconditional_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site2_A2_transfer_of_phiGaussSum_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site3_A2_transfer_of_phiCharSum_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site4_realFullOverlap_hov_deficit_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site5_A2_transfer_modulo_hid_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site6_A2_transfer_modulo_hid_bare_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.site7_A2_transfer_prime_vacuous
#verify_clean FormalRV.CFS.MaskVacuity.maskBundleFixed_satisfiable
#verify_clean FormalRV.CFS.MaskVacuity.maskBundleFixed_of_ambient

-- ONE theorem, ONE object: the efficient circuit factors RSA-2048 AND its byte-identical
-- oracle costs the exact Toffoli vector (Claim-2 ledger, unified).
#verify_clean FormalRV.Audit.Gidney2025.MarginalCongr.gidney25_coherentOracle_claim2_ledger_unified

/-! ## Cain–Xu 2026 -/

-- Compiled physical Shor from |0…0⟩ factors N, well-typed, full resource vector — unconditional.
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_unconditional_ledger
