import FormalRV.Examples.DJ.CompilationChecks

/-! A concrete nonvacuous use of the parametric compiled-program theorem. The proof
does not evaluate a 318-qubit density matrix: it specializes the local compiler proof. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.CompiledWitness
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.DJ.CompilationInputChecks

theorem eight_bit_verified : CompilationChecks.Verified 64 318 8 37 :=
  CompilationChecks.verified 64 318 8 37 (by decide) (by decide)

theorem eight_bit_requires : reviewed.pre reviewed_defs 64 (SourceSemantic.context 318 8 37) := by
  simp [SpecBlock.pre,reviewed,underBinders,SProp'.holds,CmpOp.rel,SExpr.evalF,
    SourceSemantic.context,FormalRV.QParamSpecPPM.Obligation.ctxOfEnv,
    SourceSemantic.runEnv,Ctx.lookupVar]
  norm_num [toI]

#verify_clean eight_bit_verified
#verify_clean eight_bit_requires
end FormalRV.Examples.DJ.CompiledWitness
