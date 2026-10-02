import FormalRV.Examples.Grover.CompilationInputChecks
import FormalRV.Examples.Grover.CompilationChecks

/-! A nonvacuous four-data-qubit, two-iteration parameter point. Its forward and reverse
Toffoli loops each execute, and the ambient register includes every reserved VM resource. -/

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CompiledWitness
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Examples.Grover.CompilationInputChecks
open FormalRV.Examples.Grover.ActualParsedOutcomes
open FormalRV.Examples.Grover.Spec (groverEnv)

theorem four_bit_requires : reviewed.pre reviewed_defs 64 (context 1695 4 2 11 4 6) := by
  simp [SpecBlock.pre,reviewed,underBinders,SProp'.holds,CmpOp.rel,SExpr.evalF,
    context,ctxOf,natEnv,Ctx.lookupVar]
  norm_num [toI]

/-- The requires clause also holds at the exact fuel used by the verified instance. -/
theorem four_bit_requires_verified_fuel :
    reviewed.pre reviewed_defs 8 (context 1695 4 2 11 4 6) := by
  simp [SpecBlock.pre,reviewed,underBinders,SProp'.holds,CmpOp.rel,SExpr.evalF,
    context,ctxOf,natEnv,Ctx.lookupVar]
  norm_num [toI]

theorem four_bit_embedding : QParamSpecPPM.ResourceColumn.Fits CompiledResources.column
    (groverEnv 4 2 11 4 6) [] 1695 := by
  unfold QParamSpecPPM.ResourceColumn.Fits
  decide

theorem four_bit_parameters : 2≤4 ∧ 4≤4 ∧ 4+(4-2)≤6 ∧ (11:Nat)<2^4 ∧ 2*2+4≤64 := by
  decide

theorem four_bit_verified : CompilationChecks.Verified 8 1695 4 2 11 4 6 :=
  CompilationChecks.verified 8 1695 4 2 11 4 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#verify_clean four_bit_requires
#verify_clean four_bit_requires_verified_fuel
#verify_clean four_bit_embedding
#verify_clean four_bit_parameters
#verify_clean four_bit_verified
end FormalRV.Examples.Grover.CompiledWitness
