import FormalRV.Shor.JonesToffoli
import FormalRV.Audit.Pinnacle.Semantic.Bindings.Source
import FormalRV.Audit.Pinnacle.Semantic.Lookup.Compact
import FormalRV.Audit.Pinnacle.Resource.Runtime.HierarchicalRuntime

/-!
# Build target `FormalRV.Targets.Pinnacle`

Parsed source and exact shared-body reuse bindings for the serial, compact-workspace
Pinnacle implementation, with the parsed compact-lookup release channel, its retained
measurement histories, unique bounded record indices, and the coherent strided fanout.
This target does not certify the complete lookup traversal, orchestration, source map
normalization, factoring success, QEC scheduling, decoder performance, or physical resources.

Build with `lake build FormalRV.Targets.Pinnacle`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
