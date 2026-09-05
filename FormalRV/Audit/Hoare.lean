import FormalRV.Audit.HoareRules
import FormalRV.Audit.GidneyEkera2021.HoareProgram
import FormalRV.Audit.TableLayout
import FormalRV.Audit.CainXu2026.HoareQcla
import FormalRV.Audit.CainXu2026.HoareNotB
import FormalRV.Audit.CainXu2026.HoareLayout
import FormalRV.Audit.CainXu2026.HoareIQFT
import FormalRV.Audit.CainXu2026.HoareLeaves
import FormalRV.Audit.CainXu2026.HoareProgram
import FormalRV.Audit.Gidney2025.HoareAudit
import FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
import FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources
import FormalRV.Audit.GidneyEkera2021.HoareLeaves
import FormalRV.Audit.GidneyEkera2021.HoareGeometry

/-!
# Source-specific Hoare migration

This target checks the shared calculus and the concrete migrated chains. It does not assert
that the three complete Shor programs meet their final outcome or resource specifications.
Current proof boundaries are recorded in `DesignReview_2026_09_04/SemanticClosure.md`.
-/
