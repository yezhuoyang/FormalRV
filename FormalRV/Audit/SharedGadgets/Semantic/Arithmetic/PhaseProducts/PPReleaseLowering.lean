import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseCell
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.CZBasis

/-!
# `powerProductRelease`'s body, lowered from the parse: the part that reads no program

The declarations of `FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering` that read
no program: `lamCZ`. Gidney2025, Gidney2025Fixed, GidneyEkera2021 and Pinnacle use them.
`FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering` keeps the rows that read
`Gidney2025.prog`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.PPRelease

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_CX toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom toBaseCom_cz)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)
open FormalRV.Examples.MeasAdder (MxLC)

/-! ## §3.  The cell lowers.

`Circ.CZ a b` is stored as `ctrl a (Rz b 0)` and `Rz _ 0` carries the angle `-(π/2^0)`, so the
lowered five-leaf gate is `controlled_Rz a b (-π)`.  That is the `lam` `PPReleaseCell`'s cell lemma
is instantiated at — it is not a choice, it is what the artifact's `CZ` means. -/

/-- the angle `Circ.CZ` lowers at. -/
noncomputable def lamCZ : ℝ := -Real.pi

end FormalRV.Audit.Gidney2025.PPRelease
