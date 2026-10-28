import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Composites

/-!
# What the GE2021 resource lane does not prove, and its axiom report

This module states what the GE2021 resource lane does not prove (§10) and holds the
`#print axioms` block for §1-§13, the trust base printed where a reader can see all of it at once.
The theorems of the lane's modules and the `#print axioms` lines are authoritative.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §10 What the lane does not prove

* `specCostOK` constrains five of the nine keys: `toffoli`, `t`, `clifford`, `rot` and `meas`.
  `depth`, `width`, `ops` and `qubits` read as `True`, and nothing in the lane proves them.
* The lane proves the resource column only; the `assumes`/`ensures`/`outcomes` halves are in the
  semantic modules (`Semantic/Composition/SemanticProof`).
* A column shows that the artifact's `resource` line is what its circuit costs, not that the
  circuit is the paper's.  Coset preparation, for one, costs `2·toffCosetPrep(2048, 38) =
  17,096,704` Toffolis at RSA-2048 (`toffCosetPrep` is the circuit's count by `MulFromLow` §17),
  `0.6336 %` of the Toffoli total of the paper's `estimate_costs.py` at `ec.eh_rsa(2048, 1e-3)`
  (`2,698,295,529.73`), and the paper excludes it as negligible (`main.tex:1008`). -/

#print axioms geGadgets_count
#print axioms hadamards_defines
#print axioms holdCtrl_defines
#print axioms copyWindowTo_defines
#print axioms gExpAllMeasure_defines
#print axioms hadamards_elab_cost
#print axioms holdCtrl_elab_cost
#print axioms copyWindowTo_elab_cost
#print axioms gExpAllMeasure_elab_cost
#print axioms hadamards_R_count_parsed_holds
#print axioms holdCtrl_R_count_parsed_holds
#print axioms copyWindowTo_R_count_parsed_holds
#print axioms gExpAllMeasure_R_count_parsed_holds
#print axioms hadamards_column_is_satisfiable
#print axioms holdCtrl_column_is_satisfiable
#print axioms copyWindowTo_column_is_satisfiable
#print axioms gExpAllMeasure_column_is_satisfiable
#print axioms hadamards_unelaborated_call_refuses_to_price
#print axioms copyWindowTo_unelaborated_call_refuses_to_price
#print axioms gExpAllMeasure_unelaborated_call_refuses_to_price
#print axioms gRunwayAdd_circuit_costs_two_pieceLen_per_piece
#print axioms relocAdder_circuit_costs_two_n
#print axioms gRunwayAdd_resource_toffoli_is_the_parse
#print axioms regWidth_value
#print axioms readout_defines
#print axioms readout_elab_cost
#print axioms readout_R_count_parsed
#print axioms readout_R_count_parsed_holds
#print axioms readout_column_is_satisfiable
#print axioms readout_circuit_costs_twelve_measurements
#print axioms readout_unelaborated_call_refuses_to_price
-- §11 — the four-level composite
#print axioms toffRelocAdder_lookup
#print axioms cliffRelocAdder_lookup
#print axioms cuccaroMAJ_defines
#print axioms relocMajChain_defines
#print axioms relocUmaChainRev_defines
#print axioms relocAdder_defines
#print axioms gRunwayAdd_defines
#print axioms relocAdder_elab_cost
#print axioms gRunwayAdd_elab_cost
#print axioms runwayAdd_value
#print axioms gRunwayAdd_R_count_parsed
#print axioms gRunwayAdd_R_count_parsed_holds
#print axioms gRunwayAdd_column_is_satisfiable
#print axioms gRunwayAdd_circuit_costs_eighteen_toffoli
#print axioms gRunwayAdd_unelaborated_call_refuses_to_price
-- §12 — the non-constant cell
#print axioms sum_two_pow_sub_one
#print axioms powerProduct_defines
#print axioms powerProduct_elab_cost
#print axioms toffPP_value
#print axioms cliffPP_value
#print axioms powerProduct_R_count_parsed
#print axioms powerProduct_R_count_parsed_holds
#print axioms powerProduct_column_is_satisfiable
#print axioms powerProduct_circuit_costs_eleven_toffoli
-- §13 — the record-parity grid
#print axioms bit_lookup
#print axioms maskedPhaseParity_defines
#print axioms maskedPhaseParity_elab_cost
#print axioms maskedPhaseParity_R_count_parsed
#print axioms maskedPhaseParity_R_count_parsed_holds
#print axioms maskedPhaseParity_circuit_costs_fortyeight_clifford
#print axioms maskedPhaseParity_unelaborated_call_refuses_to_price

end FormalRV.Audit.GidneyEkera2021.ResourceProof
