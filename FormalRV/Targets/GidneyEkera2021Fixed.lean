import FormalRV.Audit.GidneyEkera2021Fixed.Semantic.Compilation.ArtifactIsGE
import FormalRV.Audit.GidneyEkera2021Fixed.Semantic.Validation.PointRequires
import FormalRV.Audit.GidneyEkera2021Fixed.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.GidneyEkera2021Fixed.Resource.Runtime.HierarchicalRuntime
import FormalRV.Audit.GidneyEkera2021Fixed.Resource.Runtime.DistanceLaw

/-!
# Build target `FormalRV.Targets.GidneyEkera2021Fixed`

The GidneyEkera2021Fixed construction: GE2021's program under the distance-31 surface code at a new parameter
point. `ArtifactIsGE` shows that the parsed source and logical stage are GE2021's (so every GE2021
theorem about the artifact, its printed row and its noise block holds for them),
`Validation/PointRequires` that GE2021's parsed `requires` holds at the point the VM checks, with
the same numbers, and `StochasticSuccess` the success probability at that point: at least `0.9423`
per run under independent stochastic faults at GE2021's own error laws evaluated at `d = 31`, for a
fault budget of `0.050992` (the System row's locations). The location counts and the runtime behind
the budget are stated inputs, from the `.qppm`'s printed counts and the VM-validated listing; the
physical timing is the VM's, not a Lean theorem. `Resource/Runtime/DistanceLaw` proves that every
machine the study compiles on, and the layer services, price the decode and factory times at
`d = 31` from GE2021's machine at `d = 27` (`FormalRV.QParamSpecSys.DistanceScaling`).

Build it with `lake build FormalRV.Targets.GidneyEkera2021Fixed`. It is part of `FormalRV.Targets.All`, not of the
default target.
-/
