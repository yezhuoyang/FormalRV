import FormalRV.Compile.SourcePasses
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.Examples.SourcePasses.Current.Effects

/-! Independent reads of the frozen malformed source and regenerated parametric Examples.
The parser is the input boundary. These claims concern source admission/effects, not the
semantic preservation of the entire OCaml pipeline. -/
namespace FormalRV.Examples.SourcePasses.Audit

open FormalRV.Compile.SourcePasses

qppm_file_def duplicate from "FormalRV/Examples/SourcePasses/Before/duplicate_formals.qppm"
qppm_file_def loopMerge from "FormalRV/Examples/SourcePasses/Current/LoopMerge.qppm"
qppm_file_def gadgetLoop from "FormalRV/Examples/SourcePasses/Current/GadgetLoop.qppm"

theorem duplicate_refused : checkInterfaces duplicate = false := by decide +kernel

theorem current_interfaces :
    checkInterfaces loopMerge = true ∧ checkInterfaces gadgetLoop = true := by decide +kernel

theorem gadget_effects :
    FormalRV.Compile.EffectInference.lookup Current.Effects.gadgetLoop "zzm" =
      { ports := false, c := true, m := false } := by decide +kernel

theorem actual_effects_checked :
    FormalRV.Compile.EffectInference.check loopMerge.gadgets Current.Effects.loopMerge = true ∧
    FormalRV.Compile.EffectInference.check gadgetLoop.gadgets Current.Effects.gadgetLoop = true := by
  decide +kernel

def actualGadgetAnalysis : Analyzed gadgetLoop :=
  ⟨Current.Effects.gadgetLoop, actual_effects_checked.2⟩

#verify_clean duplicate_refused
#verify_clean current_interfaces
#verify_clean gadget_effects
#verify_clean actual_effects_checked

end FormalRV.Examples.SourcePasses.Audit
