import FormalRV.Compile.Validation.ParentCount
import FormalRV.Compile.Execution.SurgeryEmission
import FormalRV.Compile.Source.SourceComposition

/-!
# Local measurement matching from the R1 template

This module generates local measurement matching from the R1 template and distinct-parent arithmetic:
`protocol` is the surgery protocol for a target, `width` its merged width (`exact_width`, `width_bound`),
`checked` its protocol check, and `measurement` the measurement derivation. No successful protocol check or
leaf matching receipt is a premise. Source factor grounding, commutation, declared logical bounds and incoming
cursor ceilings are local obligations.
-/

namespace FormalRV.Compile.SurgeryComposition

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock LTarget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation
open GuardedPreparationCursor (Cursor)

def width (code : CodeBlock) (target : LTarget) : IdxExpr :=
  .mul (ParentCount.count [] target) (.lit (code.d * code.stabs.length))

def protocol (code : CodeBlock) (target : LTarget) (typeName blockName : String)
    (physical syndrome record : IdxExpr) : Protocol :=
  SurgeryEmission.emit code target typeName blockName physical syndrome record (width code target)

theorem exact_width (code : CodeBlock) (target : LTarget) (env : Environment) :
    env.eval (width code target) = (parents env target).length * code.d * code.stabs.length := by
  change env.eval (ParentCount.count [] target) * (code.d * code.stabs.length) = _
  rw [ParentCount.exact_count, Nat.mul_assoc]

theorem width_bound (code : CodeBlock) (target : LTarget) (env : Environment) :
    env.eval (width code target) ≤ target.length * code.d * code.stabs.length := by
  change env.eval (ParentCount.count [] target) * (code.d * code.stabs.length) ≤ _
  simpa [Nat.mul_assoc] using!
    Nat.mul_le_mul_right (code.d * code.stabs.length) (ParentCount.count_bound env target)

variable (code : CodeBlock) (target : LTarget) (typeName blockName : String)
  (physical syndrome record : IdxExpr) (env : Environment)
  (decls : List (String × String × Nat))
  (logicalPositive : 0 < code.k) (roundsPositive : 0 < code.d) (nonempty : target ≠ [])
  (declared : (typeName, code.name, target.length) ∈ decls)
  (commuting : (groundTarget env target).Pairwise factorsCommute)
  (logical : ∀ f ∈ target, env.eval f.logical < code.k)
  (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval physical)
  (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval record)
  (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval syndrome)

include logicalPositive roundsPositive nonempty declared commuting logical
  priorPhysical priorRecord priorSyndrome

theorem checked : (protocol code target typeName blockName physical syndrome record).check
    code decls env = true :=
  SurgeryEmission.checked code target typeName blockName physical syndrome record _ env decls
    logicalPositive roundsPositive nonempty declared commuting logical (exact_width code target env)
    priorPhysical priorRecord priorSyndrome

def measurement (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context)
    (factors : List PFactorS) (destination : CSite) (before : List Cursor)
    (grounded : ∀ c ∈ before, ExecutionMatch.groundSource code c.addressing ctx factors =
      some (groundTarget env target))
    (bounded : ∀ c ∈ before, ∀ pair ∈ c.records.used, pair.2 ≤ env.eval record) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.measP factors destination) before
      [.atom (.measurement env (protocol code target typeName blockName physical syndrome record))]
      (before.map (fun c ↦ c.write true destination.reg (ctx.index destination.idx)
        (ExecutionMatch.finalPair env
          (protocol code target typeName blockName physical syndrome record)))) := by
  apply SourceComposition.Derivation.leaf (by trivial)
  induction before with
  | nil => exact .nil
  | cons c rest ih =>
      apply List.Forall₂.cons
      · apply PreparationMatch.Atom.ordinary
        apply ExecutionMatch.Atom.measP
        · exact checked code target typeName blockName physical syndrome record env decls
            logicalPositive roundsPositive nonempty declared commuting logical
            priorPhysical priorRecord priorSyndrome
        · exact grounded c (by simp)
        · exact SurgeryEmission.fresh_pair code target typeName blockName
            physical syndrome record _ env c.records roundsPositive (bounded c (by simp))
      · exact ih (fun c hc ↦ grounded c (by simp [hc]))
          (fun c hc ↦ bounded c (by simp [hc]))

#verify_clean exact_width
#verify_clean width_bound
#verify_clean checked
#verify_clean measurement

end FormalRV.Compile.SurgeryComposition
