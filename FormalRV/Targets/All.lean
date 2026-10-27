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

/-!
# Build target `FormalRV.Targets.All`

Everything: the default target (language stack, compiler proofs, Shor, Arithmetic, QEC), the examples and every paper audit.
This is what `lake build` built before the target split of 2026-10-02. Use it for the shared full build and for CI:
`lake build FormalRV.Targets.All`.
-/
