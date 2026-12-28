import FormalRV.Compile.Preparation.CanonicalPreparation

/-!
# Exact signed rotation of the canonical source primitive

This module proves `correct`: the source rotation primitive is the exact signed rotation of its
resolved ordered axis. The statement is uniform in parameters, arrays, source placement and
interpreter fuel.
-/

namespace FormalRV.Compile.CanonicalRotation

open FormalRV.QParamPPM Instrument CanonicalSourceExecution
open AddressedPauliMatrix

theorem correct (dataCapacity width : Nat) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (ctx : Context) (negative : Bool) (factors : List PFactorS)
    (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr)
    (words : List Word) (resolved : sourceWords dataCapacity width ctx factors = some words)
    (state : State (Density width)) :
    eval (CanonicalPreparation.sourceLeaf dataCapacity width) gadgets fuel ctx
      (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi) state =
      .ok [{ state with quantum :=
        let U := FormalRV.PauliRotation.rotOf
          (RotationPrimitive.angle negative (ctx.index exponent))
          (product width words)
        U * state.quantum * U.conjTranspose }] := by
  cases fuel <;> simp only [eval, evalBody, CanonicalPreparation.sourceLeaf, sourceLeaf, resolved]

#verify_clean correct

end FormalRV.Compile.CanonicalRotation
