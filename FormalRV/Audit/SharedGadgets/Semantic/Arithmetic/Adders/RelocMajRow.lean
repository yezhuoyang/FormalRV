/-!
# Layout of the parsed `relocMajChain` row

The register layout of the relocated majority chain: `Layout` names the accumulator and addend bases
and their fit in the machine. CainXu2026's `Arithmetic/Adders/RelocMajRow` states the parsed row of
`relocMajChain` over it, and the full-state arithmetic, preparation and runway rows of
GidneyEkera2021 reuse it.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.RelocMajRow

/-- The register layout of the relocated majority chain: `n` accumulator wires from `accBase`, then
the addend from `addBase`, inside a machine of `dim` wires. -/
structure Layout (dim n accBase addBase : Nat) : Prop where
  positive : 0 < n
  sep : accBase + n ≤ addBase
  fits : addBase + n + 1 ≤ dim

end FormalRV.Audit.CainXu2026.RelocMajRow
