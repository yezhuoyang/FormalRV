import FormalRV.Shor.VerifiedShor.RelaxedSetting
import FormalRV.Shor.VerifiedShor.ModMul.CircuitImpl
import FormalRV.Shor.VerifiedShor.RelaxedBasicSetting
import FormalRV.Shor.VerifiedShor.RelaxedQPE_MMI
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

This module imports the parts of the verified Shor development: the relaxed setting and its QPE
results (`RelaxedSetting`, `RelaxedBasicSetting`, `RelaxedQPE_MMI`), Shor from a verified
modular-multiplier family (`ShorFromVerifiedModMulFamily`, `VerifiedModMulFamilyCorrectness`,
`SqirModMulFamilyInstance`), the headline `VerifiedShorTheorem`, the welded modular exponentiation
`ModExpWelded`, the sizing and setting lemmas, the multiplier interface layers
(`ControlledModAddLayer`, `MultiplierStepLayerIntro`, `McpAdapterLayerIntro`,
`ReservedExtensionSlot`), the windowed-multiplier state equalities (`ToyWindow2Case3StateEquality`,
`ToyWindow2CaseNoOpHelper`, `WindowedCaseUnifiedStateEq`, `WindowedMultiplyAddSpecification`,
`WindowedLoaderBitExtraction`, `WindowedSwapLoaderWithDataClear`) and the compatibility aliases
`ShorAPIDeprecationCompat`. Importing it gives the whole layer.
-/
