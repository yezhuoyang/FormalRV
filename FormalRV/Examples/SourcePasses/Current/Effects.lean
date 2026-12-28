import FormalRV.Compile.Lowering.Walk.Effect.EffectInference

/-!
# Effect tables of the source passes

The tables that the OCaml source passes compute for the `LoopMerge` and `GadgetLoop` examples. They
are data: nothing here proves the OCaml analysis correct.
-/

namespace FormalRV.Examples.SourcePasses.Current.Effects

def loopMerge : FormalRV.Compile.EffectInference.Table :=
  []

def gadgetLoop : FormalRV.Compile.EffectInference.Table :=
  [("zzm", { ports := false, c := true, m := false })]

end FormalRV.Examples.SourcePasses.Current.Effects
