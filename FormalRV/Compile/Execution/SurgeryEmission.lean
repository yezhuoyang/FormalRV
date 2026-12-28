import FormalRV.Compile.Execution.ExecutionMatch
import FormalRV.Compile.Execution.Dynamic.DynamicFileScope

/-!
# The R1 measurement template

This module states the eight-instruction R1 measurement template (`emit`) before arithmetic
printing, and proves `checked`: it passes the measurement check for arbitrary code parameters,
target operands and allocation bases, with `final_pair` and `fresh_pair` for its final record pair.
Parent extraction uses its exact distinct-parent demand; the allocator may reserve a larger
operand-count envelope.
-/

namespace FormalRV.Compile.SurgeryEmission

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation

def span (base width : IdxExpr) : Band := ⟨base, .add base width⟩

def emit (code : CodeBlock) (target : LTarget) (typeName blockName : String)
    (physical syndrome record parentWidth : IdxExpr) : Protocol :=
  let helper := span physical (.lit 1)
  let checks := span helper.hi (.lit (2 * code.d))
  let parent := span checks.hi parentWidth
  let syn := span syndrome parentWidth
  let outcome := span record (.lit (2 * code.d))
  { allocatedData := helper, preparedData := helper, allocatedChecks := checks, target := target
    merged := ⟨typeName, blockName, helper, checks, outcome, true, none⟩
    rounds := .lit code.d
    extraction := ⟨⟨blockName, .lit 0, .lit 0⟩, syn, target.length, some parent, some target, none⟩
    parentDecodeRounds := .lit code.d, parentDecodeReg := .cSyn, parentDecodeBand := syn
    outcomeDecodeRounds := .lit code.d, outcomeDecodeReg := .cRec, outcomeDecodeBand := outcome
    split := ⟨blockName, target⟩ }

theorem span_at (env : Environment) (base width : IdxExpr) :
    (span base width).at env = (env.eval base, env.eval base + env.eval width) := rfl

theorem checked (code : CodeBlock) (target : LTarget) (typeName blockName : String)
    (physical syndrome record parentWidth : IdxExpr) (env : Environment)
    (decls : List (String × String × Nat))
    (logicalPositive : 0 < code.k) (roundsPositive : 0 < code.d) (nonempty : target ≠ [])
    (declared : (typeName, code.name, target.length) ∈ decls)
    (commuting : (groundTarget env target).Pairwise factorsCommute)
    (logical : ∀ f ∈ target, env.eval f.logical < code.k)
    (exactWidth : env.eval parentWidth = (parents env target).length * code.d * code.stabs.length)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval physical)
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval record)
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval syndrome) :
    (emit code target typeName blockName physical syndrome record parentWidth).check
      code decls env = true := by
  apply (Protocol.check_iff _ _ _ _).mpr
  refine ⟨logicalPositive, roundsPositive, nonempty, declared,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    commuting, logical, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change env.eval syndrome + env.eval parentWidth =
      env.eval syndrome + (parents env target).length * code.d * code.stabs.length
    rw [exactWidth]
  · refine ⟨span (.add (.add physical (.lit 1)) (.lit (2 * code.d))) parentWidth,
      rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change env.eval physical + 1 + 2 * code.d + env.eval parentWidth =
        env.eval physical + 1 + 2 * code.d +
          (parents env target).length * code.d * code.stabs.length
      rw [exactWidth]
    · exact Or.inl (Nat.le_refl _)
    · exact Or.inl (Nat.le_add_right _ _)
    · exact Or.inl (Nat.le_refl _)
    · intro old ho
      have h := priorPhysical old ho
      simp only [emit, span, Band.at, Environment.eval, nexpr_eval, disjoint] at *
      exact ⟨Or.inr h, Or.inr (by omega), Or.inr (by omega)⟩
  · intro old ho
    exact Or.inr (priorRecord old ho)
  · intro old ho
    exact Or.inr (priorSyndrome old ho)

theorem final_pair (code : CodeBlock) (target : LTarget) (typeName blockName : String)
    (physical syndrome record parentWidth : IdxExpr) (env : Environment) :
    ExecutionMatch.finalPair env
      (emit code target typeName blockName physical syndrome record parentWidth) =
        (env.eval record + 2 * code.d - 2, env.eval record + 2 * code.d) := rfl

theorem fresh_pair (code : CodeBlock) (target : LTarget) (typeName blockName : String)
    (physical syndrome record parentWidth : IdxExpr) (env : Environment)
    (before : ExecutionSimulation.Records) (positive : 0 < code.d)
    (prior : ∀ pair ∈ before.used, pair.2 ≤ env.eval record) :
    ExecutionMatch.finalPair env
      (emit code target typeName blockName physical syndrome record parentWidth) ∉ before.used := by
  intro member
  have h := prior _ member
  rw [final_pair] at h
  dsimp at h
  omega

#verify_clean span_at
#verify_clean checked
#verify_clean final_pair
#verify_clean fresh_pair

end FormalRV.Compile.SurgeryEmission
