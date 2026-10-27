import FormalRV.Shor.VerifiedShor.RelaxedSetting
import FormalRV.Shor.VerifiedShor.ShorFromVerifiedModMulFamily
import FormalRV.Shor.VerifiedShor.RelaxedBasicSetting
import FormalRV.Shor.VerifiedShor.RelaxedQPE_MMI
import FormalRV.Shor.VerifiedShor.VerifiedShorTheorem
import FormalRV.Shor.VerifiedShor.ModExpWelded
import FormalRV.Shor.VerifiedShor.ShorSettingCircuitSizing
import FormalRV.Shor.VerifiedShor.ShorSettingLemmas
import FormalRV.Shor.VerifiedShor.CanonicalBitWidth
import FormalRV.Shor.VerifiedShor.ModularMultiplicationGates
import FormalRV.Shor.VerifiedShor.ShorSuccessProbabilityTheorems
import FormalRV.Shor.VerifiedShor.VerifiedModMulFamilyCorrectness
import FormalRV.Shor.VerifiedShor.SqirModMulFamilyInstance
import FormalRV.Shor.VerifiedShor.ControlledModAddLayer
import FormalRV.Shor.VerifiedShor.MultiplierStepLayerIntro
import FormalRV.Shor.VerifiedShor.McpAdapterLayerIntro
import FormalRV.Shor.VerifiedShor.ReservedExtensionSlot
import FormalRV.Shor.VerifiedShor.ToyWindow2Case3StateEquality
import FormalRV.Shor.VerifiedShor.ToyWindow2CaseNoOpHelper
import FormalRV.Shor.VerifiedShor.WindowedCaseUnifiedStateEq
import FormalRV.Shor.VerifiedShor.WindowedMultiplyAddSpecification
import FormalRV.Shor.VerifiedShor.WindowedLoaderBitExtraction
import FormalRV.Shor.VerifiedShor.WindowedSwapLoaderWithDataClear
import FormalRV.Shor.VerifiedShor.ShorAPIDeprecationCompat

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
