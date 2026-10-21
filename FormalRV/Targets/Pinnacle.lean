import FormalRV.Shor.JonesToffoli
import FormalRV.Audit.Pinnacle.Semantic.Bindings.Source

/-!
# Build target `FormalRV.Targets.Pinnacle`

Parsed source and exact shared-body reuse bindings for the serial, compact-workspace
Pinnacle implementation. This target does not certify the new orchestration, source map
normalization, factoring success, QEC scheduling, decoder performance, or physical resources.

Build with `lake build FormalRV.Targets.Pinnacle`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
