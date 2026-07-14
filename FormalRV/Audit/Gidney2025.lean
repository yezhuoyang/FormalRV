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
import FormalRV.Audit.Gidney2025.EkeraHastad
import FormalRV.Audit.Gidney2025.EkeraCombinatorics
import FormalRV.Audit.Gidney2025.EkeraEndToEnd
import FormalRV.Audit.Gidney2025.EkeraHastadCircuit
import FormalRV.Audit.Gidney2025.EkeraHastadCircuitMeasurement
import FormalRV.Audit.Gidney2025.EkeraHastadOracleGate
import FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect
-- THEOREM A (classical lattice post-processing, DETERMINISTIC core): the Ekerå–Håstad measurement
-- `(j,k)` UNIQUELY determines the short discrete log `d` on any good, separating outcome — a genuine
-- recovery FUNCTION `ehRecover` that PROVABLY equals `d`, replacing the idealized `hrecover := fun _ => d`.
import FormalRV.Audit.Gidney2025.EHRecovery
-- THEOREM A follow-on (PROBABILISTIC remainder): the good-AND-separating fraction bridge (Ekerå
-- Lemma 2). The non-separating bad-set characterization is PROVEN; the retained per-run success ≥ c/8
-- with TOTAL recovery (via the real `ehRecover_eq_d`) is PROVEN from the named fraction obligation
-- `EHSeparatingFractionBound` (the elementary union bound is insufficient for ℓ ≤ m — honest gap-map).
import FormalRV.Audit.Gidney2025.EHSeparatingFraction
-- THE CORRECT (MULTI-RUN) recovery: the single-run EHSeparating is VACUOUS at GE2021 params (Dirichlet;
-- ℓ=m−20 ⇒ no separating j). The s-run separating predicate + `eh_multirun_recovery_unique` /
-- `ehMultiRecover_eq_d` PROVE unique/total recovery from `s` good pairs jointly (non-vacuous for m<s·ℓ);
-- the separating FRACTION is the named Ekerå-Lemma-2 obligation (1702.00249 lemma:lattice).
import FormalRV.Audit.Gidney2025.EHMultiRunSeparating
-- The cost-optimal canonical windowed multiplier `gcMul` imported into this audit: Shor success ∧
-- per-window count PROVEN EQUAL to the loop-body cost model `lookupCost + addCost` (gadget-for-gadget,
-- no over-count) ∧ canonical in-register output `(a·x) mod N < N` (no coset rep / no adaptOut).
import FormalRV.Audit.Gidney2025.GidneyCheapModMulConnection
