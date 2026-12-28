import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInputLayout
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExpWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTPureBound
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceSemantic
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEventFrame
import FormalRV.QParamSpec.ExprLemmas
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureContract
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Cain–Xu terminal measurement admission

This module derives the admission of the terminal measurement from the parsed Cain–Xu top guard.
`BandGeometry` is the numeric geometry read from the top requirement (the two `2·bits + 1`
registers, the exponent band and its copy band), `terminalValues` names the prepared control for the
shared terminal interfaces, and `terminal_geometry_of_top` derives the geometry from the top row,
with `chain_records_eq` relating the chain's records. The measurement command, the positive-state
lifting rule and the measurement-row consumer are the shared ones.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.HoareTerminalAdmission
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame (satCells)
open FormalRV.Audit.SharedGadgets.HoareFinalCleanupRequires (measurementBase)
open HoareModExpInputLayout
open ProgramProof (cxDefs cxTopReq cxExpMeasureReq)

/-- Numeric geometry read from the top requirement, in the form the frame proofs use: the two
`2·bits + 1` registers, the exponent band, its copy band and the records: the modexp's, the
`nA + ehL` exponent bits, and the readout. -/
structure BandGeometry (v : String → Nat) : Prop where
  bits_positive : 0 < v "bits"
  width : ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen") = 2 * v "bits" + 1
  work_disjoint : v "pBase" + (2 * v "bits" + 1) ≤ v "wBase"
  work_exponent : v "wBase" + (2 * v "bits" + 1) ≤ v "expWire"
  exponent_copy : v "expWire" + v "numMults" * v "wExp" ≤ v "recBase"
  copy_control : v "recBase" + v "numMults" * v "wExp" ≤ v "ctrl"
  records_fit : v "ctrl" + 1 + SharedGadgets.ResourceProof.measLaChainN (v "wExp") (v "wMul")
    (v "W") (v "numMults") (v "numWinMul") + (v "nA" + v "ehL") + (2 * v "bits" + 1) ≤
      v "dim"

/-- The shared terminal interfaces call the prepared control `ctrl`. -/
def terminalValues (v : String → Nat) (name : String) : Nat :=
  if name = "ctrl" then v "ctrlWire" else v name

theorem chain_records_eq (we wm W nm nwm : Nat) :
    ResourceProof.measLaChainN we wm W nm nwm =
      SharedGadgets.ResourceProof.measLaChainN we wm W nm nwm := rfl

theorem terminal_geometry_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    BandGeometry (terminalValues v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hw⟩ :=
    topGeometry_of_top F c v hv htop
  have hwidth : ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen") =
      2 * v "bits" + 1 := hw
  rw [chain_records_eq] at h12
  constructor <;> simp only [terminalValues, String.reduceEq, ↓reduceIte]
  all_goals omega

#verify_clean chain_records_eq
#verify_clean terminal_geometry_of_top
end FormalRV.Audit.CainXu2026.HoareTerminalAdmission
