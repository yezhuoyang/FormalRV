/-
  FormalRV.Audit.Gidney2025Core
  ==============================================================================
  THE FAST CORE BUILD TARGET for the Gidney 2025 (arXiv:2505.15917) audit.

  Build this (NOT the whole `FormalRV` library) for the day-to-day fast path:

      lake build FormalRV.Audit.Gidney2025Core -j 6

  Measured clean rebuild ~18 min (Mathlib/Shor cached, `-M 8000` per-process cap,
  `-j 6` peaks ~48 GB < 64 GB — safe).  This is the transitive closure of the
  HEADLINE deliverables only:

    * the system/PPM aggregate (`Gidney2025`) — L1..L4 + verifier + codegen;
    * the paper-faithful correctness capstone (`CleanEndToEndFinal`);
    * the coherent-oracle resource ledger (`EHEffOracleMarginalCongr`);
    * the live correctness-closure effort (char-sum machinery + RNS residue folds).

  Everything ELSE under `Audit/Gidney2025/` (detailed Gray/Babbush resource count,
  value-correctness, density weld, EH-transport variants, and the future PPM/QEC
  lowering candidates) lives in `Gidney2025Extensions` and is built ON DEMAND —
  it is kept independent of, and consistent with, this core (it imports core
  objects; it is NOT a stale fork).  See `Gidney2025Extensions.lean`.
-/
import FormalRV.Audit.Gidney2025
import FormalRV.Audit.Gidney2025.Capstone.CleanEndToEndFinal
import FormalRV.Audit.Gidney2025.Recovery.EHEffOracleMarginalCongr
import FormalRV.Audit.Gidney2025.Capstone.CleanWiringCharSum
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RnsResidueFold
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RnsResidueFoldLive
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RnsResidueFoldDisjoint
