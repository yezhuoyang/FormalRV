import FormalRV.Examples.ResourceComposition.RecursiveFile
import FormalRV.Compile.NativeResourceContract

/-! Regression of the finite call-graph rule against the saved recursive QEC file.
The two local bodies refer to declared callee contracts; there is no recursion-depth induction
or expanded child resource proof. These local graph witnesses are still written here: the
generic native-plan contract constructor required by D3 is not claimed complete.
-/
namespace FormalRV.Examples.ResourceComposition.RecursiveContracts

open FormalRV.Compile TranslationValidation FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open ResourceContract (Body Closed)
open ReservationTraversal (Bases Ordered)
open RecursiveFile
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def graph : ResourceContract.Calls := fun ctx g start stop ↦
  ctx.environment.dataFamily = "LogicData" ∧ ctx.logicalFamily = "LogicalAncilla" ∧
    ((g = Calls.gadget ∧ start = origin ctx ∧ stop = finish ctx 1) ∨
      (g = walk ∧ start = origin ctx ∧
        stop = finish ctx (ctx.environment.eval (.var "d") + 1)))

theorem helper (ctx : TargetExecution.Context) :
    Body graph Recursive.target.gadgets ctx Calls.gadget.gbody.spine
      (origin ctx) (finish ctx 1) := by
  have actual : Calls.gadget.gbody = Calls.helper.step.target := by decide +kernel
  have first : Calls.helper.step.before.resources = NativePlanReservations.zero := by
    decide +kernel
  have last : Calls.helper.step.after.resources = ⟨.lit 0, .lit 3, .lit 0, .lit 2⟩ := by
    decide +kernel
  rw [actual]
  have result := NativeResourceContract.measurement (calls := graph)
    (gadgets := Recursive.target.gadgets) (ctx := ctx) (code := Calls.code)
    (decls := Recursive.target.mergedDecls) (s := Calls.helper.step)
    (body := Calls.helper.step.target) (by decide +kernel)
    (Body.nil (base := NativePlanWindows.bases ctx.environment ctx.frame
      Calls.helper.step.after.resources))
  simpa only [List.append_nil, first, last, NativePlanWindows.bases,
    NativePlanReservations.zero, origin, finish, Environment.eval, nexpr_eval,
    Nat.add_zero, Nat.mul_one] using result

theorem walk_contract (ctx : TargetExecution.Context)
    (dataFamily : ctx.environment.dataFamily = "LogicData")
    (logicalFamily : ctx.logicalFamily = "LogicalAncilla") :
    Body graph Recursive.target.gadgets ctx walk.gbody.spine (origin ctx)
      (finish ctx (ctx.environment.eval (.var "d") + 1)) := by
  rw [walk_spine]
  apply Body.call (helper_resolved ctx dataFamily logicalFamily)
    (middle := finish ctx 1)
  · have place : Calls.placement =
        ⟨.var "rv_database", .lit 0, .lit 0, .lit 0, .lit 0⟩ := by rfl
    refine ⟨dataFamily, logicalFamily, Or.inl ⟨rfl, ?_, ?_⟩⟩
    all_goals simp [origin, finish, Calls.inside, CallConvention.enter, place,
      Environment.eval, nexpr_eval]
  · apply ResourceContract.optional
      (middle := finish ctx (ctx.environment.eval (.var "d") + 1))
    · simp only [positive, Environment.eval, nexpr_eval]
      omega
    · simp only [Ordered, finish]
      omega
    · intro i inside
      have first : i = 0 := by
        simp only [positive, Environment.eval, nexpr_eval] at inside
        omega
      have enabled : 0 < ctx.environment.eval (.var "d") := by
        simp only [positive, Environment.eval, nexpr_eval] at inside ⊢
        omega
      subst i
      change Body graph Recursive.target.gadgets (TargetBodyProduction.bind ctx "rv_g1" 0)
        [.call "walk" _] _ _
      apply Body.call (recursive_resolved ctx dataFamily logicalFamily) (tail := Body.nil)
      refine ⟨dataFamily, logicalFamily, Or.inr ⟨rfl, (next_origin ctx).symm, ?_⟩⟩
      rw [next_rank, next_finish]
      congr 1
      omega
    · apply Body.range (fun _ ↦ finish ctx (ctx.environment.eval (.var "d") + 1))
      · intro _ _
        exact Body.nil
      · exact Body.nil

theorem closed : Closed graph Recursive.target.gadgets := by
  intro ctx g start stop reference
  obtain ⟨dataFamily, logicalFamily, reference⟩ := reference
  rcases reference with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact helper ctx
  · exact walk_contract ctx dataFamily logicalFamily

theorem program_contract (depth : Nat) (tables : IdxExpr.IdxArrEnv) :
    Body graph Recursive.target.gadgets { environment := parameters depth tables }
      Recursive.target.body.spine {} ⟨3 * (depth + 1), 2 * (depth + 1), 0, 0⟩ := by
  rw [file_spine]
  apply Body.call (root_resolved depth tables) (tail := Body.nil)
  refine ⟨rfl, rfl, Or.inr ⟨rfl, ?_, ?_⟩⟩
  all_goals simp [origin, finish, entry, rootBases, CallConvention.enter,
    CallConvention.environment, parameters, Environment.eval, nexpr_eval, List.lookup]

/-- Any producer-returned expansion, at any budgets, obeys the solved recursive reservation. -/
theorem resources (depth : Nat) (tables : IdxExpr.IdxArrEnv)
    (result : TargetDerivationProducer.Certificate Recursive.target.gadgets budget fuel
      { environment := parameters depth tables } Recursive.target.body.spine) :
    ReservationTraversal.Derivation {} result.tree
      ⟨3 * (depth + 1), 2 * (depth + 1), 0, 0⟩ :=
  NativeResourceContract.produced closed (program_contract depth tables) result

theorem checked (depth : Nat) (tables : IdxExpr.IdxArrEnv)
    (decoded : (TargetDerivationProducer.certify Recursive.target.gadgets budget fuel
      { environment := parameters depth tables } Recursive.target.body.spine).isSome = true) :
    (NativeResourceAudit.certify Recursive.source Recursive.target (parameters depth tables)
      budget fuel).isOk = true :=
  NativeResourceContract.file_checked closed (program_contract depth tables) decoded
    (header_checked depth tables) rfl rfl (capacity depth tables)

theorem instances : ([0, 1, 3].all fun depth ↦
    (TargetDerivationProducer.certify Recursive.target.gadgets 128 32
      { environment := parameters depth [] } Recursive.target.body.spine).isSome) = true := by
  decide +kernel

theorem checked_instances : ([0, 1, 3].all fun depth ↦
    (NativeResourceAudit.certify Recursive.source Recursive.target (parameters depth [])
      128 32).isOk) = true := by
  apply List.all_eq_true.mpr
  intro depth present
  exact checked depth [] (List.all_eq_true.mp instances depth present)

#verify_clean helper
#verify_clean walk_contract
#verify_clean closed
#verify_clean program_contract
#verify_clean resources
#verify_clean checked
#verify_clean instances
#verify_clean checked_instances
end FormalRV.Examples.ResourceComposition.RecursiveContracts
