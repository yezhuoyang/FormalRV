import FormalRV.Compile.Passes.Validate.Validate
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
# R1's printed programs with gadgets, validated against the verified layout rules

For every `.qppm` example with gadgets whose program lies inside the L5 rules and whose R1
output is on disk, this module proves, in the kernel:

* `*_target`, `*_source`: the kernel-checked readers parse the two files to the cached terms;
* `*_valid`: `Passes.validateProgram` accepts the pair.  Every gadget body and the program body
  are selected (L3, L4) and laid out by `Layout.derive`; the gadget summaries are checked
  (`checkGadgets_sound`), and every rules' output converts to R1's printed body.

With `compile_sound_program`, each validated program implements its source at every call
budget above its certificate's ranks, for every code model satisfying the encoding interface
and every parameter point where the operands are valid.

The artifacts cover a gadget with a parameter conditional (`PauliCall`), a measuring
gadget called in a loop with per-iteration resource frames (`GadgetLoop`), and repeated
calls on a code other than the surface code (`parallel_frames`, Steane).
-/

namespace FormalRV.CompilerArtifactTests.PassesCallValidation

open Lean Elab Command Term Meta
open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.QParamPPM (QParamPPMAST PPMGadgetEnv)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Cache a parsed source program (gadgets and body) as a definition.  This proves nothing:
each use proves the association with the file text separately, in the kernel. -/
syntax "passes_source_def " ident " := " term : command
elab_rules : command
  | `(passes_source_def $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (Option (PPMGadgetEnv × QParamPPMAST))
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let some value ← unsafe Meta.evalExpr (Option (PPMGadgetEnv × QParamPPMAST)) type expression
      | throwError "QParamPPM artifact reader refused the input"
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := []
      type := toTypeExpr (PPMGadgetEnv × QParamPPMAST), value := toExpr value
      hints := .regular 0, safety := .safe })

/-- The gadgets and program body of a `.qppm` file. -/
def sourceProgram (text : String) : Option (PPMGadgetEnv × QParamPPMAST) :=
  (ArtifactRead.source text).bind fun f ↦ f.progBody.map ((f.gadgets, ·))

/-- Validate a program against a printed file: one declared code, `d` rounds per surgery,
merged types named by arity, data family `LogicData`. -/
def validateFile (s : PPMGadgetEnv × QParamPPMAST) (t : FormalRV.QParamQEC.Syntax.File) : Bool :=
  match t.codes with
  | [code] => validateProgram "LogicData" ⟨code.d, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩
      code.stabs.length code.k s.1 s.2 t.gadgets t.body
  | _ => false

/-! ### `PauliCall` -/

artifact_text_def pauliCallQppm from "FormalRV/Examples/PauliCall/PauliCall.qppm"
artifact_text_def pauliCallQec from "FormalRV/Examples/PauliCall/PauliCall.qec"
artifact_qec_def pauliCallTarget := ArtifactRead.target pauliCallQec
passes_source_def pauliCallSource := sourceProgram pauliCallQppm

theorem pauliCall_target : ArtifactRead.target pauliCallQec = some pauliCallTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars pauliCallQec
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliCall_source : sourceProgram pauliCallQppm = some pauliCallSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    pauliCallQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliCall_valid : validateFile pauliCallSource pauliCallTarget = true := by
  decide +kernel

/-! ### `GadgetLoop` -/

artifact_text_def gadgetLoopQppm from "FormalRV/Examples/QParamPPM/GadgetLoop.qppm"
artifact_text_def gadgetLoopQec from "FormalRV/Examples/QParamPPM/GadgetLoop.qec"
artifact_qec_def gadgetLoopTarget := ArtifactRead.target gadgetLoopQec
passes_source_def gadgetLoopSource := sourceProgram gadgetLoopQppm

theorem gadgetLoop_target : ArtifactRead.target gadgetLoopQec = some gadgetLoopTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars gadgetLoopQec
  simp only [String.toList_ofList]
  decide +kernel

theorem gadgetLoop_source : sourceProgram gadgetLoopQppm = some gadgetLoopSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    gadgetLoopQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem gadgetLoop_valid : validateFile gadgetLoopSource gadgetLoopTarget = true := by
  decide +kernel

/-! ### `parallel_frames` (Steane) -/

artifact_text_def parallelQppm from "FormalRV/Examples/ContractInputs/parallel_frames.qppm"
artifact_text_def parallelQec from "FormalRV/Examples/ContractInputs/parallel_frames.qec"
artifact_qec_def parallelTarget := ArtifactRead.target parallelQec
passes_source_def parallelSource := sourceProgram parallelQppm

theorem parallel_target : ArtifactRead.target parallelQec = some parallelTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars parallelQec
  simp only [String.toList_ofList]
  decide +kernel

theorem parallel_source : sourceProgram parallelQppm = some parallelSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    parallelQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem parallel_valid : validateFile parallelSource parallelTarget = true := by
  decide +kernel

theorem all_valid : [validateFile pauliCallSource pauliCallTarget,
    validateFile gadgetLoopSource gadgetLoopTarget,
    validateFile parallelSource parallelTarget].all id = true := by
  simp only [pauliCall_valid, gadgetLoop_valid, parallel_valid]
  rfl

#verify_clean all_valid

end FormalRV.CompilerArtifactTests.PassesCallValidation
