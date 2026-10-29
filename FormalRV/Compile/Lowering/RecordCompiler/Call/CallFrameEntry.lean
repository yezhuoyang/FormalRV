import FormalRV.Compile.Lowering.Calls.CallAtomicCorrespondence
import FormalRV.Compile.Lowering.RecordCompiler.SymbolicCallEntry

/-!
# Concrete resource frame of a call binding

This module derives the concrete resource frame from the actual simultaneous call binding: `frame`, `entered`
and `admitted` show that the four symbolic administrative names evaluate to the bases captured in the caller
environment.
-/

namespace FormalRV.Compile.CallFrameEntry

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ValidationTraversal (hiddenScalarFormals)
open CallAtomicCorrespondence (context)
open CheckedExecution (targetContext)

theorem frame (env : Environment) (params : List String) (args : List IdxExpr)
    (bases : CallConvention.Bases) (fresh : ∀ name ∈ hiddenScalarFormals, name ∉ params) :
    CallLocalOperands.frame (CallConvention.environment env params args bases)
      SymbolicCallEntry.offsets =
      (CallConvention.enter (targetContext env) params args bases).frame := by
  obtain ⟨physical, logical, syndrome, record⟩ :=
    SymbolicCallEntry.values env params args bases fresh
  simp only [CallLocalOperands.frame, physical, logical, syndrome, record]
  simp [CallConvention.enter, targetContext]

theorem entered (env : Environment) (params : List String) (args : List IdxExpr)
    (bases : CallConvention.Bases) (fresh : ∀ name ∈ hiddenScalarFormals, name ∉ params) :
    context (CallConvention.environment env params args bases) SymbolicCallEntry.offsets =
      CallConvention.enter (targetContext env) params args bases := by
  simp only [context, frame env params args bases fresh]
  rfl

theorem admitted (r : CallEntryAdmission.Result gadgets name args)
    (env : Environment) (bases : CallConvention.Bases) :
    context (CallConvention.environment env r.gadget.params r.actuals.target bases)
      SymbolicCallEntry.offsets =
      CallConvention.enter (targetContext env) r.gadget.params r.actuals.target bases :=
  entered env r.gadget.params r.actuals.target bases r.fresh.1

#verify_clean frame
#verify_clean entered
#verify_clean admitted

end FormalRV.Compile.CallFrameEntry
