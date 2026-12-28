import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.ArtifactIsG25
import FormalRV.Audit.Gidney2025Fixed.Resource.Runtime.HierarchicalRuntime
import FormalRV.Audit.Gidney2025Fixed.Resource.Runtime.DistanceLaw
import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.LaneArtifact
import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.LaneSuccess
import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.LanePointSuccess
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxBasis
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxBridge
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxLab
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxLower
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxReq
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxReq2
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxRow
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxRun
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxScatter
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneConcrete
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneCores
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneEnv
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneL1Lower
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneLabels
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneLayout
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimes
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimesLower
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimesRow
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneReq
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneReq2
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRest
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRestLab
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRestLower
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRow
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowBasis
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowBlock
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowLab
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneSums
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTabs
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTop
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTopReq
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTopStart
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTrips
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneValues
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneWinLower
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneWindow

/-!
# Build target `FormalRV.Targets.Gidney2025Fixed`

The Gidney2025Fixed construction: Gidney 2025's program under a distance-27 surface code at the
Ekerå–Håstad `s = 1` parameter point, judged by single-shot recovery. `ArtifactIsG25` shows that
the parsed source and logical stage are Gidney2025's, so every Gidney2025 theorem about the artifact
holds for them. `Validation/PointRequires` shows that the parsed `requires` holds at the point the
VM checks (50,064 certified residue primes, `FormalRV.Shor.Witness.RSA2048ResidueL16`).
`Validation/PointSuccess` bounds the success probability of a run at that point under independent
stochastic faults of budget `Λ`, `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`, under the paper's Assumption 2 for
the recoverable event. `Compilation/StochasticSuccess` gives its value at the System row's locations
and rates: `Λ ≤ 0.129` and a recovery probability of at least `0.7796` per run. The physical timing
is the VM's, not a Lean theorem. `Resource/Runtime/DistanceLaw` proves that every machine the study
compiles on (the lane program's included), and the layer services, price the decode and factory
times at `d = 27` from Gidney2025's machine at `d = 25` (`FormalRV.QParamSpecSys.DistanceScaling`).

The prime-lane construction `Gidney2025FixedLanes.prog` (Gidney2025's prime loop as `P/K` trips of
`K` lanes) is proved in `Semantic/Lanes` (its top meets Gidney2025's top row with the recoverable
outcome column, `Lanes.LaneTop`), its artifact's pins in `Compilation/LaneArtifact`, and its success
under independent stochastic faults in `Compilation/LaneSuccess` (`lane_rec_success_fault`).

Build it with `lake build FormalRV.Targets.Gidney2025Fixed`. It is part of `FormalRV.Targets.All`,
not of the default target.
-/
