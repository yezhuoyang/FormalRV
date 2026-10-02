import FormalRV.QParamSpecPPM.BinaryRetainedResources
import FormalRV.QParamSpecPPM.ResourceInputScope

/-! A proof builder for saved binary-recursive resource capsules. It reduces only the
actual closed instruction syntax and leaves parameter arithmetic universally quantified.
Every field is checked by Lean; unsupported shapes or incorrect costs fail the proof. -/

namespace FormalRV.QParamSpecPPM.BinaryRetainedResources

open FormalRV.QParamPPM ResourceUsage ResourceExpressions

def recursivePart : QParamPPMAST → QParamPPMAST
  | .ite _ a _ => a
  | _ => .nop

def leafPart : QParamPPMAST → QParamPPMAST
  | .ite _ _ b => b
  | _ => .nop

theorem y_admitted : (MagicSpecies.yState != MagicSpecies.cczState) = true := rfl
theorem t_admitted : (MagicSpecies.tState != MagicSpecies.cczState) = true := rfl
theorem y_not_t : (MagicSpecies.yState == MagicSpecies.tState) = false := rfl
theorem t_is_t : (MagicSpecies.tState == MagicSpecies.tState) = true := rfl

open Lean Meta Elab Tactic in
elab "qppm_binary_capsule " leaf:term " overhead " node:term : tactic => withMainContext do
  let target ← whnf (← (← getMainGoal).getType)
  unless target.isAppOfArity ``Capsule 3 do throwError "expected a binary resource Capsule"
  let gadget ← PrettyPrinter.delab target.getAppArgs[0]!
  evalTactic (← `(tactic| refine {
    recursiveBody := recursivePart ($gadget).body
    leafBody := leafPart ($gadget).body
    leafCoefficients := $leaf
    node := $node
    root := by rfl
    leafSupported := by rfl
    selfCalls := by
      qppm_reduce_resource_syntax
      simp only [SelfSpine, supported, y_admitted, t_admitted, and_true, true_and,
        Bool.and_true]
      constructor <;> exact ⟨rfl, rfl, fun env ae ↦ ⟨rfl, rfl⟩⟩
    leafCount := by
      intro env ae
      rw [ReservedCostFold.reserved_eq]
      qppm_reduce_resource_syntax
      simp [ReservedCostFold.fold, BinaryResourceSummary.linearCost, Cost.add,
        nexpr_eval, Nat.mul_comm]
    nodeCount := by
      intro env ae c
      qppm_reduce_resource_syntax
      dsimp only [spineCost, reserved, costAt, Cost.add]
      simp only [y_not_t, t_is_t, Bool.false_eq_true, Bool.true_or, if_false, if_true,
        Nat.zero_add, Nat.add_zero, Cost.mk.injEq]
      constructor
      · omega
      constructor <;> omega
  }))

#verify_clean y_admitted
#verify_clean t_admitted
#verify_clean y_not_t
#verify_clean t_is_t

end FormalRV.QParamSpecPPM.BinaryRetainedResources
