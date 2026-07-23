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

-- Whole Ekerå–Håstad arc welded end-to-end, A2 additive endpoint discharged.
#verify_clean FormalRV.CFS.gidney25_welded_EH_end_to_end_unconditional

-- ONE theorem, ONE object: the efficient circuit factors RSA-2048 AND its byte-identical
-- oracle costs the exact Toffoli vector (Claim-2 ledger, unified).
#verify_clean FormalRV.Audit.Gidney2025.MarginalCongr.gidney25_coherentOracle_claim2_ledger_unified

/-! ## Cain–Xu 2026 -/

-- Compiled physical Shor from |0…0⟩ factors N, well-typed, full resource vector — unconditional.
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_unconditional_ledger
