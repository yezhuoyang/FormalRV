/-
  FormalRV.Audit — one reader-facing audit file per paper.

  Each `FormalRV/Audit/<Paper>/` holds ONLY that paper's specific implementation +
  scheduling, and imports ONLY general/reusable code from the framework folders
  (`Shor`, `LatticeSurgery`, `QEC`, `System`, `PPM`, `Framework`, `Verifier`, …) —
  never another paper.  Its layer files expose the relevant theorems with `#check` /
  `#verify_clean`, framed by a docstring that states the paper's headline claim, the
  SETTINGS a reader should check against the paper, OUR APPROACH, the GAP we
  determined, and what is STILL UNSOLVED.

  A reader verifies any single paper with, e.g.,
      lake build FormalRV.Audit.Gidney2025
  Compilation confirms every cited theorem type-checks; the `#print axioms` lines
  reveal the exact trust base.  See FormalRV/Audit/README.md for the index table.
-/
import FormalRV.Audit.HEADLINES         -- build-gated headline ledger (direct imports — detachment-proof)
import FormalRV.Audit.Peng2022          -- the cross-cutting order-finding success bound
import FormalRV.Audit.Gidney2025
import FormalRV.Audit.GidneyEkera2021
import FormalRV.Audit.CainXu2026
import FormalRV.Audit.Pinnacle
import FormalRV.Audit.Babbush2026
import FormalRV.Audit.Xu2024
import FormalRV.Audit.CainXu2026.ShorLP315Admission
import FormalRV.Audit.CainXu2026.OracleGateCensus
import FormalRV.Audit.CainXu2026.ModMultCXCount
import FormalRV.Audit.CainXu2026.ShorResourceHeadline
import FormalRV.Audit.CainXu2026.ToffoliBracket
import FormalRV.Audit.CainXu2026.ShorCompiledHeadline
import FormalRV.Audit.CainXu2026.FaithfulSchedule
