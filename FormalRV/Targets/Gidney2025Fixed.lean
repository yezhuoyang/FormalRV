import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.ArtifactIsG25
import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.StochasticSuccess

/-!
# Build target `FormalRV.Targets.Gidney2025Fixed`

The Gidney2025Fixed construction: Gidney 2025's program under a distance-27 surface code at the
Ekerå–Håstad `s = 1` parameter point, judged by single-shot recovery. `ArtifactIsG25` shows that
the parsed source and logical stage are Gidney2025's (so every Gidney2025 theorem about the
artifact holds for them); `Validation/PointRequires` that the parsed `requires` holds at the point
the VM checks (50,057 certified residue primes, `FormalRV.Shor.Witness.RSA2048ResidueS1`);
`Validation/PointSuccess` the success probability of a run at that point under independent
stochastic faults of budget `Λ`, `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`, under the paper's Assumption 2 for
the recoverable event; and `Compilation/StochasticSuccess` its value at the System row's locations
and rates: `Λ ≤ 0.1263` and a recovery probability of at least `0.7817` per run. The physical timing
is the VM's, not a Lean theorem.

Build it with `lake build FormalRV.Targets.Gidney2025Fixed`. It is part of `FormalRV.Targets.All`,
not of the default target.
-/
