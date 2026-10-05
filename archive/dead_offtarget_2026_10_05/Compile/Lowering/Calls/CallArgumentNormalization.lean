import FormalRV.Compile.Lowering.Calls.FramedOperandNormalization
import FormalRV.Compile.Lowering.Calls.CallConvention
import FormalRV.Compile.Target.TargetComposition

/-! Normalize numeric call arguments without changing family identifiers. Actuals and all
resource bases are still evaluated simultaneously in the caller, including nested frames. -/
namespace FormalRV.Compile.CallArgumentNormalization

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FramedOperandNormalization (index index_eval)

def bases (b : CallConvention.Bases) : CallConvention.Bases :=
  ⟨index b.dataBase, index b.physical, index b.logical, index b.syndrome, index b.record⟩

theorem environment (env : TranslationValidation.Environment) (params : List String)
    (args : List IdxExpr) (b : CallConvention.Bases) :
    CallConvention.environment env params (args.map index) (bases b) =
      CallConvention.environment env params args b := by
  simp [CallConvention.environment, bases, CallConvention.Bases.indices, List.map_map,
    Function.comp_def, index_eval]

theorem enter (ctx : TargetExecution.Context) (params : List String)
    (args : List IdxExpr) (b : CallConvention.Bases) :
    CallConvention.enter ctx params (args.map index) (bases b) =
      CallConvention.enter ctx params args b := by
  simp only [CallConvention.enter, CallArgumentNormalization.environment]
  simp only [bases, index_eval]

theorem called (gadgets : List Gadget) (ctx : TargetExecution.Context) (name : String)
    (args : List IdxExpr) (b : CallConvention.Bases) (dataFamily logicalFamily : String) :
    TargetExecution.called gadgets ctx name
      (CallConvention.actuals (args.map index) (bases b) dataFamily logicalFamily) =
    TargetExecution.called gadgets ctx name
      (CallConvention.actuals args b dataFamily logicalFamily) := by
  unfold TargetExecution.called
  cases found : gadgets.find? (fun g ↦ g.gname == name) with
  | none => rfl
  | some g =>
      by_cases arity : g.gformals.length - 7 = args.length
      · simp [CallConvention.actuals, CallConvention.Bases.indices, bases, arity,
          List.map_map, Function.comp_def, index_eval]
      · simp [CallConvention.actuals, CallConvention.Bases.indices, bases]
        have bad : (args.length == g.gformals.length - 7) = false :=
          beq_eq_false_iff_ne.mpr (Ne.symm arity)
        rw [bad]
        simp only [Bool.and_false]
        rfl

#verify_clean environment
#verify_clean enter
#verify_clean called

end FormalRV.Compile.CallArgumentNormalization
