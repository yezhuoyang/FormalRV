import FormalRV.Compile.Lowering.Walk.Effect.EffectInference

/-!
# Effect tables of the source passes

Actual OCaml pass outputs; independently checked in SourcePasses/Audit.lean.
-/

namespace FormalRV.Examples.SourcePasses.Current.Effects

def loopMerge : FormalRV.Compile.EffectInference.Table :=
  []

def gadgetLoop : FormalRV.Compile.EffectInference.Table :=
  [("zzm", { ports := false, c := true, m := false })]

end FormalRV.Examples.SourcePasses.Current.Effects
