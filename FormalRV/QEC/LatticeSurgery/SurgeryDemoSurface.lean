import FormalRV.QEC.Instances
import FormalRV.QEC.CSSCode
import FormalRV.QEC.LatticeSurgery.SurgeryCorrect

/-!
# Lattice-surgery gadget measuring logical X̄ on the [[13,1,3]] surface code

This module builds `surface3_x_surgery`, a surgery gadget on the unrotated [[13,1,3]] surface code
`surface3_qec` that measures the logical X̄ = X₆X₇X₈ with one ancilla qubit carrying two ancilla
X-checks, a connection to the support {6,7,8} (`supp678`) and `τ_s = 2`. It proves that the gadget
passes `verify_surgery_gadget` (`surface3_x_surgery_verifies`) and, through
`SurgeryCorrect.surgery_implements_logical_measurement`, that it measures the logical X̄
(`surface3_x_surgery_measures_logicalX`). It also proves that the merged code `surface3_merged_css`
is well shaped and CSS and that its lowered stabilizer group is valid, so the CSS
syndrome-extraction circuit implements the merge (`surface3_merged_syndrome_circuit_implements`).
-/

namespace FormalRV.LatticeSurgery.SurgeryDemoSurface

open FormalRV.Framework
open FormalRV.Framework.LDPC
open FormalRV.Framework.SurgeryCorrect
open FormalRV.Framework.SurgeryReadout
open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMUpdate
open FormalRV.Framework.PPMOp
open FormalRV.QEC
open FormalRV.QEC.Instances

/-! ## surface3 as a flat `QECCode` -/

/-- surface3 ([[13,1,3]]) as the flat `QECCode` the surgery gadget consumes
    (k = 1, d = 3; hx/hz from the CSS construction). -/
def surface3_qec : QECCode := surface3.toQECCode 1 3

/-! ## The surface3 X-surgery gadget -/

/-- The logical X̄ support `{6,7,8}` as a length-13 Bool vector. -/
def supp678 : List Bool :=
  [false, false, false, false, false, false, true, true, true, false, false, false, false]

/-- Connection `f_X'`: 2 rows of length 13.  Row 0 couples ancilla vertex v₀ to
    the X̄ support {6,7,8}; row 1 is the trivial vertex v₁. -/
def surface3_x_surgery_conn_x : BoolMat :=
  [ supp678, List.replicate 13 false ]

/-- Connection `f_Z`: 6 rows (one per data Z-check) of length 1, all false
    (X-type surgery — the ancilla qubit isn't coupled into the data Z-checks). -/
def surface3_x_surgery_conn_z : BoolMat :=
  List.replicate 6 [false]

/-- Ancilla X-checks `H_X' = [[1],[1]]`: 2 checks on 1 ancilla qubit (tree edge). -/
def surface3_x_surgery_ancilla_hx : BoolMat := [ [true], [true] ]

/-- Ancilla Z-checks: empty (tree has no cycles). -/
def surface3_x_surgery_ancilla_hz : BoolMat := []

/-- The full surgery gadget measuring logical X̄ = X₆X₇X₈ on surface3. -/
def surface3_x_surgery : SurgeryGadget :=
  { data_code          := surface3_qec
    ancilla_n          := 1
    ancilla_hx         := surface3_x_surgery_ancilla_hx
    ancilla_hz         := surface3_x_surgery_ancilla_hz
    conn_x             := surface3_x_surgery_conn_x
    conn_z             := surface3_x_surgery_conn_z
    tau_s              := 2
    -- Target = X̄ on data ({6,7,8}) extended by 0 on the ancilla, length 14.
    target_pauli       := supp678 ++ [false]
    -- Witness selects the two ancilla X-checks (rows 6,7 of merged_hx); their
    -- XOR has ancilla side (1⊕1)=0 and data side (X̄⊕0)=X̄.
    span_witness       := List.replicate 6 false ++ [true, true]
    merged_qldpc_bound := 4 }

/-! ## Verifier closures -/

theorem surface3_x_surgery_dimensions :
    SurgeryGadget.dimensions_consistent surface3_x_surgery = true := by decide

theorem surface3_x_surgery_tau_s :
    SurgeryGadget.tau_s_sufficient surface3_x_surgery = true := by decide

theorem surface3_x_surgery_qldpc :
    SurgeryGadget.merged_is_qldpc surface3_x_surgery = true := by decide

theorem surface3_x_surgery_targets_correctly :
    SurgeryGadget.targets_logical_correctly surface3_x_surgery = true := by decide

/-- **Headline (structural):** the surface3 logical-X̄ surgery gadget passes the
    framework's complete structural verifier (dimensions + qLDPC + τ_s + the
    row-span kernel condition). -/
theorem surface3_x_surgery_verifies :
    SurgeryGadget.verify_surgery_gadget surface3_x_surgery = true := by decide

/-! ## Logical-measurement correctness (R ∧ N), the surface instance of the
    code-general, axiom-free theorem. -/

/-- **(R) readout headline: the surface3 surgery gadget measures the logical
    X̄ = X₆X₇X₈.**  The product of the selected signed merged X-checks equals
    `target_pauli` (the logical X̄) signed by the XOR-parity of those checks'
    measurement outcomes — i.e. the surgery measures exactly X̄.  Axiom-free, via
    `SurgeryCorrect.surgery_eigenvalue` instantiated at the verified gadget. -/
theorem surface3_x_surgery_measures_logicalX (signs : List Bool)
    (hsig : signs.length = surface3_x_surgery.merged_hx.length) :
    selectedSignedProduct surface3_x_surgery.span_witness surface3_x_surgery.merged_hx signs
      = signedXRow (selectedParity surface3_x_surgery.span_witness signs)
          surface3_x_surgery.target_pauli :=
  (surgery_implements_logical_measurement surface3_x_surgery 14 signs
    (by decide) (by decide) hsig surface3_x_surgery_verifies).1

/-- **(commuting family):** the measured merged X-checks form a valid
    simultaneously-measurable commuting family — the precondition for the merge
    to be a well-defined PPM step. -/
theorem surface3_x_surgery_checks_commute :
    ∀ p ∈ merged_stabilizers_X surface3_x_surgery,
    ∀ q ∈ merged_stabilizers_X surface3_x_surgery, p.commutes q = true :=
  merged_X_checks_commute surface3_x_surgery

/-! ## (L5) Detailed physical realization: the merged code is CSS, and its
    syndrome-extraction circuit implements the merged stabilizer group.

    The "lattice surgery" of this gadget is the syndrome-measurement of its merged
    data+ancilla code.  That merged code is CSS — and it is CSS *because* the
    target {6,7,8} is a genuine logical (it commutes with every data Z-check, so
    the coupled ancilla X-checks commute with the data Z-checks).  Hence the
    standard CSS syndrome-extraction circuit (`CSSCode.syndrome_circuit_implements_code`,
    each stabiliser an ancilla+CNOT+measure circuit per `CliffordConj`) realises
    the merge.  This is the detailed physical circuit underneath the surgery. -/

/-- The merged surface3+ancilla code as a `CSSCode` (14 qubits). -/
def surface3_merged_css : CSSCode :=
  { n  := surface3_x_surgery.merged_n
    hx := surface3_x_surgery.merged_hx
    hz := surface3_x_surgery.merged_hz }

/-- The merged code is well-shaped and CSS (`H̃_X · H̃_Z^T = 0`).  CSS holds
    precisely because the surgery target is a logical (commutes with all Z-checks). -/
theorem surface3_merged_well_shaped : surface3_merged_css.well_shaped = true := by decide
theorem surface3_merged_is_CSS : surface3_merged_css.css_condition = true := by decide

/-- **The detailed syndrome-extraction circuit implements the merge.**  The
    lowered merged stabiliser group is a valid (well-sized, pairwise-commuting)
    stabilizer code — i.e. the physical CSS syndrome circuit of the merged code
    (one ancilla + CNOTs + measurement per merged check, `CliffordConj`-realised)
    implements the lattice-surgery merge, via
    `CSSCode.syndrome_circuit_implements_code`. -/
theorem surface3_merged_syndrome_circuit_implements :
    StabilizerState.valid surface3_merged_css.toStabilizers surface3_merged_css.n = true := by
  rw [CSSCode.syndrome_circuit_implements_code surface3_merged_css surface3_merged_well_shaped]
  exact surface3_merged_is_CSS

end FormalRV.LatticeSurgery.SurgeryDemoSurface
