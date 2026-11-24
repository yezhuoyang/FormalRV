import FormalRV
import FormalRV.Targets.Examples
import FormalRV.Targets.Gidney2025
import FormalRV.Targets.GidneyEkera2021
import FormalRV.Targets.CainXu2026
import FormalRV.Targets.Textbook
import FormalRV.Targets.AuditShared
import FormalRV.Targets.HoareContracts
import FormalRV.Targets.Beverland2022
import FormalRV.Targets.Pinnacle
import FormalRV.Targets.Zhou2025
import FormalRV.Targets.Jacinto2026
import FormalRV.Targets.GidneyEkera2021Fixed
import FormalRV.Targets.Gidney2025Fixed
import FormalRV.Targets.CainXuFixedSmallerCode
import FormalRV.Targets.CainXuFixedFixCode
import FormalRV.Targets.AliceBob
import FormalRV.Targets.IonQ
import FormalRV.Targets.IonQFixed

/-!
# Build target `FormalRV.Targets.All`

Everything: the default target (language stack, compiler proofs, Shor, Arithmetic, QEC), the examples and every paper audit.
Use it for the shared full build and for CI: `lake build FormalRV.Targets.All`.
-/
