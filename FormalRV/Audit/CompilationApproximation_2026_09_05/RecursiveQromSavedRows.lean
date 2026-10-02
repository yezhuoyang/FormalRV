import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupRetainedResources

/-! Seven same-file operation-row endpoints. Every theorem allows arbitrary natural depth
and width and every specification fuel, including zero. These are resource projections;
quantum clauses, source approximation, SSA, and physical capacity are separate obligations. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromSavedRows

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open ResourceExpressions ResourceUsage BinaryRetainedResources
open RecursiveQromClients LookupRetainedResources

theorem lookup_segment (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings ["d", "W"] [] env ae c) :
    RetainedOperationCertificate lookup.resource lookup.file.gadgets lookup.defs fuel env ae c
      lookup.body (lookupCapsule.bound ((.var "d" : GExpr).eval env ae)
        ((.var "W" : GExpr).eval env ae)) :=
  lookupCapsule.saved_row _ rfl rfl _ lookup_found _ fuel env ae c bindings

theorem example_segment (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings ["d", "W"] [] env ae c) :
    RetainedOperationCertificate exampleLookup.resource exampleLookup.file.gadgets
      exampleLookup.defs fuel env ae c exampleLookup.body
      (exampleCapsule.bound ((.var "d" : GExpr).eval env ae) ((.var "W" : GExpr).eval env ae)) :=
  exampleCapsule.saved_row _ rfl rfl _ example_found _ fuel env ae c bindings

theorem cain_segment (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings ["d", "W"] [] env ae c) :
    RetainedOperationCertificate cain.resource cain.file.gadgets cain.defs fuel env ae c
      cain.body (cainCapsule.bound ((.var "d" : GExpr).eval env ae)
        ((.var "W" : GExpr).eval env ae)) :=
  cainCapsule.saved_row _ rfl rfl _ cain_found _ fuel env ae c bindings

theorem lookup_wrapper (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings ["d", "W"] [] env ae c) :
    RetainedOperationCertificate wrapper.resource wrapper.file.gadgets wrapper.defs fuel env ae c
      wrapper.body (lookupCapsule.bound ((.var "d" : GExpr).eval env ae)
        ((.var "W" : GExpr).eval env ae)) := by
  refine ⟨rfl, ?_, wrapper_budget env ae, wrapper_exists env ae⟩
  exact lookupCapsule.operationSummary_value _ fuel _ _ c
    (bindings.scalars "d" (by simp)) (bindings.scalars "W" (by simp))

theorem example_wrapper (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings ["d", "W"] [] env ae c) :
    RetainedOperationCertificate exampleWrapper.resource exampleWrapper.file.gadgets
      exampleWrapper.defs fuel env ae c exampleWrapper.body
      (exampleCapsule.bound ((.var "d" : GExpr).eval env ae) ((.var "W" : GExpr).eval env ae)) := by
  refine ⟨rfl, ?_, exampleWrapper_budget env ae, exampleWrapper_exists env ae⟩
  exact exampleCapsule.operationSummary_value _ fuel _ _ c
    (bindings.scalars "d" (by simp)) (bindings.scalars "W" (by simp))

theorem lookup_program (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings ["d", "W"] [] env ae c) :
    RetainedOperationCertificate program.resource program.file.gadgets program.defs fuel env ae c
      program.body ((⟨0, 1, 0⟩ : Cost).add (lookupCapsule.bound
        ((.var "d" : GExpr).eval env ae) ((.var "W" : GExpr).eval env ae))) := by
  refine ⟨rfl, ?_, program_budget env ae, program_exists env ae⟩
  exact (frame_value _ fuel c).add (lookupCapsule.operationSummary_value _ fuel _ _ c
    (bindings.scalars "d" (by simp)) (bindings.scalars "W" (by simp)))

theorem example_program (fuel : Nat) (env : VarEnv) (ae : ArrEnv) (c : Ctx)
    (bindings : Bindings ["d", "W"] [] env ae c) :
    RetainedOperationCertificate exampleProgram.resource exampleProgram.file.gadgets
      exampleProgram.defs fuel env ae c exampleProgram.body
      ((⟨0, 1, 0⟩ : Cost).add (exampleCapsule.bound
        ((.var "d" : GExpr).eval env ae) ((.var "W" : GExpr).eval env ae))) := by
  refine ⟨rfl, ?_, exampleProgram_budget env ae, exampleProgram_exists env ae⟩
  exact (frame_value _ fuel c).add (exampleCapsule.operationSummary_value _ fuel _ _ c
    (bindings.scalars "d" (by simp)) (bindings.scalars "W" (by simp)))

#verify_clean lookup_segment
#verify_clean example_segment
#verify_clean cain_segment
#verify_clean lookup_wrapper
#verify_clean example_wrapper
#verify_clean lookup_program
#verify_clean example_program

end FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromSavedRows
