import FormalRV.QEC.LDPCMatrix
import FormalRV.QEC.LatticeSurgery.LDPCSurgery
import FormalRV.QEC.QECCodeInstances

/-!
# Lattice-surgery gadget measuring logical X̄ on the Steane code

This module builds `steane_x_surgery`, a surgery gadget on the Steane [[7,1,3]] code that measures
the logical X̄ = X₀X₁X₂ with one ancilla qubit carrying two ancilla X-checks (a one-edge tree), a
connection from the first ancilla check to data qubits 0, 1 and 2, and `τ_s = 2`. It proves by
`decide` that the dimensions are consistent, the merged code is qLDPC with degree bound 4, `τ_s` is
sufficient and the target lies in the row span of the merged `H_X` (`steane_x_surgery_verifies`).
The counter-examples `steane_x_surgery_WRONG` (target X₀, not a logical) and
`steane_x_surgery_TAU_TOO_SMALL` (`τ_s = 1`) are rejected by the verifier.

The data code is `steane_713_with_parity`, whose `H_X` and `H_Z` are both the three weight-4 Steane
checks. The ancilla graph has one connected component (`ker H_X'^T` has dimension 1), and `τ_s = 2`
meets the cycle criterion `3·τ_s ≥ 2·d` of `SurgeryGadget.tau_s_sufficient` with equality
(6 = 6). The gadget type and its verifier are in `LDPCSurgery.lean`, over the matrices of
`LDPCMatrix.lean`.
-/

namespace FormalRV.LatticeSurgery.SurgeryDemoSteane

open FormalRV.Framework
open FormalRV.Framework.LDPC

/-! ## The Steane X-surgery gadget -/

/-- Connection matrix `f_X'`: 2 rows (one per ancilla X-check),
    each of length 7 (data qubit count).  Row 0 = (1,1,1,0,0,0,0)
    connects v_0 to data qubits 0, 1, 2 (the support of L̄_X).
    Row 1 = all-zeros: v_1 is a "trivial" boundary vertex with no
    data attachment. -/
def steane_x_surgery_conn_x : BoolMat :=
  [ [ true,  true,  true,  false, false, false, false ]
  , [ false, false, false, false, false, false, false ] ]

/-- Connection matrix `f_Z`: 3 rows (one per data Z-check),
    each of length 1 (one ancilla qubit).  All zeros — for
    X-type surgery, the ancilla qubit isn't coupled into the
    data Z-checks. -/
def steane_x_surgery_conn_z : BoolMat :=
  [ [ false ], [ false ], [ false ] ]

/-- Ancilla X-check matrix: 2 rows (one per ancilla X-check S_X'_i),
    each of length 1 (one ancilla qubit).  Both rows have `true`
    on the ancilla qubit — the tree edge connects both vertices.
    `H_X' = [[1], [1]]`, so `H_X'^T = [[1, 1]]` and
    `ker H_X'^T = {(0,0), (1,1)}`, of dimension 1, matching the
    one-connected-component condition. -/
def steane_x_surgery_ancilla_hx : BoolMat :=
  [ [ true ], [ true ] ]

/-- Ancilla Z-check matrix: empty (tree has no cycles ⇒ no
    Z-stabilisers needed for the ancilla). -/
def steane_x_surgery_ancilla_hz : BoolMat := []

/-- The full surgery gadget measuring logical X̄ on Steane. -/
def steane_x_surgery : SurgeryGadget :=
  { data_code         := steane_713_with_parity
  , ancilla_n         := 1
  , ancilla_hx        := steane_x_surgery_ancilla_hx
  , ancilla_hz        := steane_x_surgery_ancilla_hz
  , conn_x            := steane_x_surgery_conn_x
  , conn_z            := steane_x_surgery_conn_z
  , tau_s             := 2
  -- Target = X̄ on data extended by 0 on ancilla, length 8.
  -- X̄ = X_0 X_1 X_2 ⟹ data side = [1,1,1,0,0,0,0]; ancilla = [0].
  , target_pauli      :=
      [ true,  true,  true,  false, false, false, false, false ]
  -- Witness selects the two bottom rows of merged_hx (the two
  -- ancilla X-checks coupled to data via f_X').  Their XOR has
  -- ancilla side (true ⊕ true) = false and data side (X̄ ⊕ 0) = X̄.
  , span_witness      :=
      [ false, false, false, true,  true ]
  , merged_qldpc_bound := 4
  }

/-! ## Verifier closures -/

theorem steane_x_surgery_dimensions :
    SurgeryGadget.dimensions_consistent steane_x_surgery = true := by decide

theorem steane_x_surgery_tau_s :
    SurgeryGadget.tau_s_sufficient steane_x_surgery = true := by decide

theorem steane_x_surgery_qldpc :
    SurgeryGadget.merged_is_qldpc steane_x_surgery = true := by decide

theorem steane_x_surgery_targets_correctly :
    SurgeryGadget.targets_logical_correctly steane_x_surgery = true := by decide

/-- **Headline:** the Steane logical-X̄ surgery gadget passes
    the framework's complete structural verifier. -/
theorem steane_x_surgery_verifies :
    SurgeryGadget.verify_surgery_gadget steane_x_surgery = true := by decide

/-! ## A "wrong target" counter-example: same gadget but with a
    target that isn't in the row span.  Verifier must reject. -/

def steane_x_surgery_WRONG : SurgeryGadget :=
  { steane_x_surgery with
    target_pauli :=
      [ true, false, false, false, false, false, false, false ]
    -- Claims L̄_X = X_0, which is not a logical X of Steane
    -- (single-qubit X_0 anticommutes with Z-stabiliser S^Z_2).
  }

theorem steane_x_surgery_WRONG_rejected :
    SurgeryGadget.verify_surgery_gadget steane_x_surgery_WRONG = false := by decide

/-! ## A "wrong tau_s" counter-example: tau_s too small.  Verifier
    must reject. -/

def steane_x_surgery_TAU_TOO_SMALL : SurgeryGadget :=
  { steane_x_surgery with tau_s := 1 }   -- 3·1 = 3 < 2·d = 6

theorem steane_x_surgery_TAU_TOO_SMALL_rejected :
    SurgeryGadget.verify_surgery_gadget steane_x_surgery_TAU_TOO_SMALL
      = false := by decide

end FormalRV.LatticeSurgery.SurgeryDemoSteane
