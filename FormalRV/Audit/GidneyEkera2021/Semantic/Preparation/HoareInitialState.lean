import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareInitialState

/-!
# The top-level all-zero assertion determines the input density

This module proves that the parsed top-level all-zero `assumes` determines the normalized input
density, through the writer-projector meaning and `ValidState` rather than a separately
prepared-state premise. Full-band zero support and unit trace give the zero density
(`zero_projector`, `zero_density`, `normalized_zero_support`), and the parsed `assumes` row has that
shape (`parsed_assumes_shape`, `parsed_assumes_eq_zero`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareInitialState`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareInitialState

open scoped BigOperators Classical
open FormalRV.Core
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisReadoutEvent FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1 (zeroKet)
open ResourceProof (geTopReq)

/-- Literal shape pin for the actual parsed top-level `assumes` row. -/
theorem parsed_assumes_shape : geTopReq.assumes =
    some ({ ket := .w (.ketConst false (.range .q (.lit 0) (.var "dim"))) } : Assertion) := rfl

/-- Every normalized valid state satisfying the actual full physical-dimension
input assertion is the concrete zero input used by the proved source channel. -/
theorem parsed_assumes_eq_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (h_dim : c.lookupVar "dim" = (dim : ℂ)) (ρ : DensityMat dim)
    (hvalid : ValidState ρ)
    (hassumes : StateAssertionHolds de fuel c dim geTopReq.assumes ρ) :
    ρ = zeroKet dim * (zeroKet dim).conjTranspose := by
  have hquantum := hassumes.1
  rw [parsed_assumes_shape] at hquantum
  change satisfiesWriter de fuel c dim
    (.ketConst false (.range .q (.lit 0) (.var "dim"))) ρ at hquantum
  have hwires := wires_range_zero de fuel c (.var "dim") dim
    (by simpa only [evalF_var_any] using h_dim)
  change bandProj dim ((Band.range .q (.lit 0) (.var "dim")).wires de fuel c)
      (fun _ ↦ false) * ρ *
    (bandProj dim ((Band.range .q (.lit 0) (.var "dim")).wires de fuel c)
      (fun _ ↦ false)).conjTranspose = ρ at hquantum
  rw [hwires] at hquantum
  exact SharedGadgets.HoareInitialState.normalized_zero_support dim ρ hvalid.2 hquantum

#verify_clean SharedGadgets.HoareInitialState.normalized_zero_support
#verify_clean parsed_assumes_shape
#verify_clean parsed_assumes_eq_zero

end FormalRV.Audit.GidneyEkera2021.HoareInitialState
