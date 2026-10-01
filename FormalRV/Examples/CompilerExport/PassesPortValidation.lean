import FormalRV.Examples.CompilerExport.PassesCallValidation

/-!
# Ports across calls and guards, validated in the kernel

The five R1 outputs in `Examples/PortEffects` read a port past a construct that prepares
another one:

* `CallReturn`: a `|CCZ⟩` on three ports, a call whose callee prepares the middle one, then a
  measurement of all three;
* `EffectLoop`: a port read inside a loop whose body calls a gadget that prepares nothing;
* `RecursivePortPreservation`: a `|T⟩` port read after a call of a recursive gadget;
* `PortOverwrite`: a port read after a guard that prepares `ancilla[i + 3]`;
* `NestedRuntimeGuards`: ports read after nested guards that prepare `ancilla[i + 1]` and
  `ancilla[i + 2]`.

A call keeps the caller's port bindings (`PEntry.freeze`, `lays_addPorts`); a recursive gadget
that prepares nothing bars no port at its self-calls (`RecInfo.pbar`); a guard masks exactly
the slots it prepares (`PEntry.mask`).  For each file, the kernel-checked readers parse both
files and `validateProgram` accepts the pair, so by `compile_sound_program` each printed
program implements its source.
-/

namespace FormalRV.CompilerArtifactTests.PassesPortValidation

open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.CompilerArtifactTests.PassesCallValidation (sourceProgram validateFile)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-! ### `CallReturn` -/

artifact_text_def callReturnQppm from "FormalRV/Examples/PortEffects/CallReturn.qppm"
artifact_text_def callReturnQec from "FormalRV/Examples/PortEffects/CallReturn.qec"
artifact_qec_def callReturnTarget := ArtifactRead.target callReturnQec
passes_source_def callReturnSource := sourceProgram callReturnQppm

theorem callReturn_target : ArtifactRead.target callReturnQec = some callReturnTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars callReturnQec
  simp only [String.toList_ofList]
  decide +kernel

theorem callReturn_source : sourceProgram callReturnQppm = some callReturnSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    callReturnQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem callReturn_valid : validateFile callReturnSource callReturnTarget = true := by
  decide +kernel

/-! ### `EffectLoop` -/

artifact_text_def effectLoopQppm from "FormalRV/Examples/PortEffects/EffectLoop.qppm"
artifact_text_def effectLoopQec from "FormalRV/Examples/PortEffects/EffectLoop.qec"
artifact_qec_def effectLoopTarget := ArtifactRead.target effectLoopQec
passes_source_def effectLoopSource := sourceProgram effectLoopQppm

theorem effectLoop_target : ArtifactRead.target effectLoopQec = some effectLoopTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars effectLoopQec
  simp only [String.toList_ofList]
  decide +kernel

theorem effectLoop_source : sourceProgram effectLoopQppm = some effectLoopSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    effectLoopQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem effectLoop_valid : validateFile effectLoopSource effectLoopTarget = true := by
  decide +kernel

/-! ### `RecursivePortPreservation` -/

artifact_text_def recPortQppm from "FormalRV/Examples/PortEffects/RecursivePortPreservation.qppm"
artifact_text_def recPortQec from "FormalRV/Examples/PortEffects/RecursivePortPreservation.qec"
artifact_qec_def recPortTarget := ArtifactRead.target recPortQec
passes_source_def recPortSource := sourceProgram recPortQppm

theorem recPort_target : ArtifactRead.target recPortQec = some recPortTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars recPortQec
  simp only [String.toList_ofList]
  decide +kernel

theorem recPort_source : sourceProgram recPortQppm = some recPortSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    recPortQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem recPort_valid : validateFile recPortSource recPortTarget = true := by
  decide +kernel

/-! ### `PortOverwrite` -/

artifact_text_def overwriteQppm from "FormalRV/Examples/PortEffects/PortOverwrite.qppm"
artifact_text_def overwriteQec from "FormalRV/Examples/PortEffects/PortOverwrite.qec"
artifact_qec_def overwriteTarget := ArtifactRead.target overwriteQec
passes_source_def overwriteSource := sourceProgram overwriteQppm

theorem overwrite_target : ArtifactRead.target overwriteQec = some overwriteTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars overwriteQec
  simp only [String.toList_ofList]
  decide +kernel

theorem overwrite_source : sourceProgram overwriteQppm = some overwriteSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    overwriteQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem overwrite_valid : validateFile overwriteSource overwriteTarget = true := by
  decide +kernel

/-! ### `NestedRuntimeGuards` -/

artifact_text_def guardsQppm from "FormalRV/Examples/PortEffects/NestedRuntimeGuards.qppm"
artifact_text_def guardsQec from "FormalRV/Examples/PortEffects/NestedRuntimeGuards.qec"
artifact_qec_def guardsTarget := ArtifactRead.target guardsQec
passes_source_def guardsSource := sourceProgram guardsQppm

theorem guards_target : ArtifactRead.target guardsQec = some guardsTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars guardsQec
  simp only [String.toList_ofList]
  decide +kernel

theorem guards_source : sourceProgram guardsQppm = some guardsSource := by
  unfold sourceProgram ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    guardsQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem guards_valid : validateFile guardsSource guardsTarget = true := by
  decide +kernel

theorem all_valid : [validateFile callReturnSource callReturnTarget,
    validateFile effectLoopSource effectLoopTarget,
    validateFile recPortSource recPortTarget,
    validateFile overwriteSource overwriteTarget,
    validateFile guardsSource guardsTarget].all id = true := by
  simp only [callReturn_valid, effectLoop_valid, recPort_valid, overwrite_valid, guards_valid]
  rfl

#verify_clean all_valid

end FormalRV.CompilerArtifactTests.PassesPortValidation
