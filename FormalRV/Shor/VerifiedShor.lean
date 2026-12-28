import FormalRV.Shor.VerifiedShor.RelaxedSetting
import FormalRV.Shor.VerifiedShor.ModMul.CircuitImpl
import FormalRV.Shor.VerifiedShor.RelaxedBasicSetting
import FormalRV.Shor.VerifiedShor.RelaxedQPEModMulImpl
import FormalRV.Shor.VerifiedShor.VerifiedShorTheorem
import FormalRV.Shor.VerifiedShor.ModExpWelded
import FormalRV.Shor.VerifiedShor.ShorSettingCircuitSizing
import FormalRV.Shor.VerifiedShor.ShorSettingLemmas
import FormalRV.Shor.VerifiedShor.CanonicalBitWidth
import FormalRV.Shor.VerifiedShor.ModMul.BitWidth
import FormalRV.Shor.VerifiedShor.ModMul.Gate
import FormalRV.Shor.VerifiedShor.ModMul.VerifiedFamily
import FormalRV.Shor.VerifiedShor.ModMul.FamilyShorCorrect
import FormalRV.Shor.VerifiedShor.ModMul.SqirCuccaroFamily
import FormalRV.Shor.VerifiedShor.ModMul.ControlledModAddLayout
import FormalRV.Shor.VerifiedShor.ModMul.MultiplierStepLayout
import FormalRV.Shor.VerifiedShor.ModMul.McpAdapterLayout
import FormalRV.Shor.VerifiedShor.Windowed.Window2Gates
import FormalRV.Shor.VerifiedShor.Windowed.Window2StateEq
import FormalRV.Shor.VerifiedShor.Windowed.Window2NoOps
import FormalRV.Shor.VerifiedShor.Windowed.Window2Spec
import FormalRV.Shor.VerifiedShor.Windowed.SelectedAddFrames
import FormalRV.Shor.VerifiedShor.Windowed.SwapLoader
import FormalRV.Shor.VerifiedShor.Windowed.SwapLoaderApply

/-!
# Verified Shor: the end-to-end theorem and its supporting layers

This module imports the parts of the verified Shor development, so importing it gives the whole
layer:

- the relaxed setting and its QPE results (`RelaxedSetting`, `RelaxedBasicSetting`,
  `RelaxedQPEModMulImpl`), with the sizing and bit-width lemmas (`ShorSettingCircuitSizing`,
  `ShorSettingLemmas`, `CanonicalBitWidth`, `ModMul.BitWidth`);
- verified modular-multiplier families and the Shor bound for them (`ModMul.CircuitImpl`,
  `ModMul.VerifiedFamily`, `ModMul.FamilyShorCorrect`, `ModMul.SqirCuccaroFamily`), the main theorem
  `VerifiedShorTheorem` and the welded modular exponentiation `ModExpWelded`;
- the gate and layout layers of the multiplier (`ModMul.Gate`, `ModMul.ControlledModAddLayout`,
  `ModMul.MultiplierStepLayout`, `ModMul.McpAdapterLayout`);
- the windowed multiplier (`Windowed.Window2Gates`, `Windowed.Window2StateEq`,
  `Windowed.Window2NoOps`, `Windowed.Window2Spec`, `Windowed.SelectedAddFrames`,
  `Windowed.SwapLoader`, `Windowed.SwapLoaderApply`).
-/
