import FormalRV.QParamSpecPPM.RunCertificateProducer
import FormalRV.QParamSpec.FromProg

/-!
The actual measured-adder file contains coherent subgadgets. This client parses `gidneyInterior`
and obtains its source command, local gate dictionary and actual merged pending-compiler pin
from the reusable producer. The original parameter requirement `1 ≤ i` is necessary: at `i=0`
one CX aliases its own control and target. This is a run-certificate demonstration, not a proof
of the measured adder's whole specification or of its resource placement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderRunProducer

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.RunCertificateProducer

prog_env gadgets from "FormalRV/Examples/MeasAdder/MeasAdder.prog"

def source : Circ :=
  ((gadgets.find? (·.name == "gidneyInterior")).map GadgetDef.body).getD .skip

/-- The parsed gadget exists; the default used in the accessor is unreachable. -/
theorem source_present :
    (gadgets.find? (·.name == "gidneyInterior")).map GadgetDef.body = some source := rfl

theorem source_depth : depth source ≤ 8 := by decide

def index : GExpr := .var "i"
def base : GExpr := .mul (.lit 3) index
def body : Circ :=
  .seq (.CCX base (.add base (.lit 1)) (.add base (.lit 2)))
    (.seq (.CX (.add (.mul (.lit 3) (.sub index (.lit 1))) (.lit 2))
        (.add base (.lit 2)))
      (.seq (.CX (.add base (.lit 2)) (.mul (.lit 3) (.add index (.lit 1))))
        (.CX (.add base (.lit 2)) (.add (.mul (.lit 3) (.add index (.lit 1))) (.lit 1)))))

theorem source_shape : source = body := rfl

/-- Address and distinctness checks are discharged from the actual source's scalar bound. -/
theorem admitted (dim i : Nat) (hi : 1 ≤ i) (hwidth : 3 * i + 5 ≤ dim) :
    check dim [("i", i)] [] 0 source = true := by
  rw [source_shape]
  simp [body, base, index, check, nexpr_eval]
  omega

/-- All four gates are kept in one actual compiler run. No source channel or rotation-matrix
identity is supplied by this client; those are constructed from the shared gate library. -/
theorem produced (dim i : Nat) (hi : 1 ≤ i) (hwidth : 3 * i + 5 ≤ dim) :
    ∃ Cs : BaseCom dim,
      RunDictionary.Certificate dim [("i", i)] [] 0 source (rotations source)
        (distinct source) Cs ∧
      SourceExecution.At gadgets 8 [] dim [("i", i)] 0 source Cs ∧
      Circ.toQParamPPMAST source =
        some (PendingRun.flush ⟨rotations source, distinct source, .lit 0⟩) :=
  produce_uniform dim [("i", i)] [] 0 source gadgets 8 source_depth (admitted dim i hi hwidth)

theorem zero_index_rejected : check 5 [("i", 0)] [] 0 source = false := by decide

theorem short_width_rejected : check 7 [("i", 1)] [] 0 source = false := by decide

#verify_clean source_present
#verify_clean source_depth
#verify_clean source_shape
#verify_clean admitted
#verify_clean produced
#verify_clean zero_index_rejected
#verify_clean short_width_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderRunProducer
