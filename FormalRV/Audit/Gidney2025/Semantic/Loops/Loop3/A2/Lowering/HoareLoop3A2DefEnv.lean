import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Condition
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2PostWriter
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# A2 candidate's define table on its step row

This module shows that the candidate's own define table `defs` agrees with `gDefs` on every semantic
expression of its step row: the closure `names` agrees and is closed (`agree`, `closed`) and contains
every call of the target and input families (`target_calls`, `input_calls`), so the row's `requires`,
precondition, postcondition and whole row read the same under both tables (`requires_agree`,
`pre_agree`, `post_agree`, `row_agree`). The repaired Clifford resource definition is outside this
semantic dependency closure.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option maxErrors 5

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2DefEnv

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open DefCongr
open HoareLoop3A2Family (row)
open HoareLoop3A2PostFamily (target)
open ResourceProof (gDefs)

qparmspec_defs defs from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"

def names : List String :=
  ["bit", "bitXor", "isSubmask", "anfFold", "lookupVal", "modAddBackVal"]

theorem agree : DefAgreeOn gDefs defs names := by
  intro nm hn
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem closed : DefClosedOn gDefs names := by
  intro nm hn d hd x hx
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold gDefs at hd
    simp at hd
    subst d
    simp_all [SExpr.appsOf, names] <;> tauto

theorem target_calls : ∀ x ∈ Ket.appsOf target, x ∈ names := by
  intro x hx
  simp [HoareLoop3A2PostFamily.target, HoareLoop3A2PostFamily.family,
    HoareLoop3A2PostFamily.scale, HoareLoop3A2PostFamily.phase,
    HoareLoop3A2PostWriter.source_shape, HoareLoop3A2PostWriter.prepend,
    HoareLoop3A2PostWriter.spectator, HoareLoop3A2PostWriter.scratchEnd,
    HoareLoop3StepWriters.common, HoareLoop3StepWriters.controlBand,
    HoareLoop3StepWriters.helperBand, HoareLoop3StepWriters.addressBand,
    HoareLoop3StepWriters.productBand, HoareLoop3StepWriters.flagExpr,
    HoareLoop3A2Family.ampIdx, HoareLoop3StepValue.resultExpr,
    HoareLoop3StepValue.sumExpr, HoareLoop3StepValue.lookupExpr,
    HoareLoop3StepValue.addressExpr, SExpr.appsOf, Ket.appsOf, Writer.appsOf,
    Band.appsOf, names] at hx ⊢
  tauto

theorem input_calls : ∀ x ∈ Ket.appsOf
    (HoareLoop3A2Family.family (.amp "α" HoareLoop3A2Family.ampIdx)
      HoareLoop3A2Family.input), x ∈ names := by
  intro x hx
  simp [HoareLoop3A2Family.family, HoareLoop3A2Family.ampIdx,
    HoareLoop3A2Input.input_shape, HoareLoop3A2Input.withSpectator,
    HoareLoop3StepWriters.input, HoareLoop3StepWriters.common,
    HoareLoop3StepWriters.controlBand, HoareLoop3StepWriters.helperBand,
    HoareLoop3StepWriters.addressBand, HoareLoop3StepWriters.productBand,
    HoareLoop3StepWriters.flagExpr, HoareLoop3StepWriters.recordBand,
    SExpr.appsOf, Ket.appsOf, Writer.appsOf, Band.appsOf] at hx

theorem requires_agree (F : Nat) (c : Ctx) :
    SProp'.holds defs F c row.requires ↔ SProp'.holds gDefs F c row.requires := by
  unfold row
  simp only [SProp'.holds, evalF_lit_any, evalF_var_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any]

theorem pre_agree (F dim : Nat) (c : Ctx) (rho : DensityMat dim) :
    StateAssertionHolds defs F c dim row.assumes rho ↔
      StateAssertionHolds gDefs F c dim row.assumes rho := by
  rw [HoareLoop3A2Family.source_shape]
  change (satisfiesKetStab defs F c dim
    (HoareLoop3A2Family.family (.amp "α" HoareLoop3A2Family.ampIdx)
      HoareLoop3A2Family.input) rho ∧ cregHolds defs F c dim rho []) ↔ _
  simp only [StateAssertionHolds, AssertionHolds, postHolds, Assertion.asWriter,
    cregHolds, List.not_mem_nil, false_implies, forall_const, and_true]
  exact (satisfiesKetStab_defEnv_congr gDefs defs names agree closed F dim _
    input_calls c rho).symm

theorem post_agree (F dim : Nat) (c : Ctx) (rho : DensityMat dim) :
    StateAssertionHolds defs F c dim row.ensures rho ↔
      StateAssertionHolds gDefs F c dim row.ensures rho := by
  rw [HoareLoop3A2PostFamily.source_shape]
  change (satisfiesKetStab defs F c dim target rho ∧ cregHolds defs F c dim rho []) ↔ _
  simp only [StateAssertionHolds, AssertionHolds, postHolds, Assertion.asWriter,
    cregHolds, List.not_mem_nil, false_implies, forall_const, and_true]
  exact (satisfiesKetStab_defEnv_congr gDefs defs names agree closed F dim target
    target_calls c rho).symm

theorem row_agree (F dim : Nat) (c : Ctx) (C : BaseCom dim) :
    SourceRowAt row defs F c dim C ↔ SourceRowAt row gDefs F c dim C := by
  rw [sourceRowAt_some _ _ _ _ _ _ HoareLoop3A2Condition.condition
      HoareLoop3A2Condition.source_fields.1,
    sourceRowAt_some _ _ _ _ _ _ HoareLoop3A2Condition.condition
      HoareLoop3A2Condition.source_fields.1]
  unfold Triple ConditionalPost
  simp_rw [pre_agree, post_agree]
  simp only [selectedRecord, HoareLoop3A2Condition.condition,
    HoareLoop3A2Condition.lo, HoareLoop3A2Condition.hi, Band.wires,
    evalF_sub_any, evalF_add_any, evalF_var_any, evalF_lit_any]

#verify_clean agree
#verify_clean closed
#verify_clean target_calls
#verify_clean input_calls
#verify_clean requires_agree
#verify_clean pre_agree
#verify_clean post_agree
#verify_clean row_agree

end FormalRV.Audit.Gidney2025.HoareLoop3A2DefEnv
