import FormalRV.Compile.Lowering.Scoped.Port.ScopedPortRelocation
import FormalRV.Compile.Lowering.Walk.SurgeryComposition

/-!
# Scoped surgery lowering of measurements

This module compiles a measurement's operands with allocation origins, relocates them and emits its complete
surgery protocol: `lower` produces a `Result` with `Result.protocol`, `Result.operands` and `Result.width`.
The parent demand is computed before relocation, and `Result.checked` and `Result.measurement` derive its
correctness from accepted operand lookup and the allocation ledger.
-/

namespace FormalRV.Compile.ScopedSurgeryLowering

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation
open ScopedPortRelocation (Export Bounded)

structure Result (code : CodeBlock) (dataFamily : String) (base : IdxExpr)
    (exports : List Export) (source : List PFactorS) where
  factors : LTarget
  accepted : source.mapM (ScopedPortRelocation.lower code dataFamily base exports) = .ok factors

def lower (code : CodeBlock) (dataFamily : String) (base : IdxExpr)
    (exports : List Export) (source : List PFactorS) :
    Option (Result code dataFamily base exports source) :=
  match accepted : source.mapM (ScopedPortRelocation.lower code dataFamily base exports) with
  | .error _ => none
  | .ok factors => some ⟨factors, accepted⟩

variable {code : CodeBlock}

def Result.protocol (result : Result code dataFamily base exports source)
    (offset : IdxExpr) (above : Nat) (typeName blockName : String)
    (physical syndrome record : IdxExpr) : Protocol :=
  SurgeryEmission.emit code (LogicalRelocation.target offset above result.factors)
    typeName blockName physical syndrome record (LogicalRelocation.width code result.factors)

theorem Result.operands (result : Result code dataFamily base exports source)
    (offset : IdxExpr) (above : Nat) :
    source.mapM (ScopedPortRelocation.lower code dataFamily base
      (exports.map (ScopedPortRelocation.move offset above))) =
        .ok (LogicalRelocation.target offset above result.factors) := by
  rw [ScopedPortRelocation.list_move, result.accepted]
  rfl

theorem Result.width (result : Result code dataFamily base exports source)
    (offset : IdxExpr) (above : Nat) (env : Environment) (bands : Nat → Nat × Nat)
    (data : dataFamily ≠ "LogicalAncilla") (bounded : Bounded env bands exports)
    (separated : ∀ a b, a ≠ b → (above < a ↔ above < b) → disjoint (bands a) (bands b))
    (imports : ∀ depth ≤ above, (bands depth).2 ≤ env.eval offset) :
    env.eval (LogicalRelocation.width code result.factors) =
      (parents env (LogicalRelocation.target offset above result.factors)).length *
        code.d * code.stabs.length := by
  have count := (ScopedPortRelocation.relocation code dataFamily base offset above env exports
    source result.factors bands data result.accepted bounded separated imports).2
  change env.eval (ScopedParentCount.count [] result.factors) * (code.d * code.stabs.length) = _
  rw [count, Nat.mul_assoc]

theorem Result.checked (result : Result code dataFamily base exports source)
    (offset : IdxExpr) (above : Nat) (env : Environment) (bands : Nat → Nat × Nat)
    (typeName blockName : String) (physical syndrome record : IdxExpr)
    (decls : List (String × String × Nat))
    (data : dataFamily ≠ "LogicalAncilla") (bounded : Bounded env bands exports)
    (separated : ∀ a b, a ≠ b → (above < a ↔ above < b) → disjoint (bands a) (bands b))
    (imports : ∀ depth ≤ above, (bands depth).2 ≤ env.eval offset)
    (positive : 0 < code.k) (rounds : 0 < code.d) (nonempty : result.factors ≠ [])
    (declared : (typeName, code.name, result.factors.length) ∈ decls)
    (commuting : (groundTarget env (LogicalRelocation.target offset above result.factors)).Pairwise
      factorsCommute)
    (logical : ∀ f ∈ result.factors, env.eval f.logical < code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval physical)
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval record)
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval syndrome) :
    (result.protocol offset above typeName blockName physical syndrome record).check
      code decls env = true := by
  apply SurgeryEmission.checked code (LogicalRelocation.target offset above result.factors)
    typeName blockName physical syndrome record (LogicalRelocation.width code result.factors)
    env decls positive rounds
  · simpa [LogicalRelocation.target] using! nonempty
  · simpa [LogicalRelocation.target] using! declared
  · exact commuting
  · intro f member
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp member
    simpa only [(LogicalRelocation.metadata offset above g).1] using! logical g hg
  · exact result.width offset above env bands data bounded separated imports
  · exact priorPhysical
  · exact priorRecord
  · exact priorSyndrome

/-- The complete measurement replay is constructed from the accepted source operands and
current scoped bindings. Neither a successful protocol check nor factor matching is an input. -/
def Result.measurement (result : Result code dataFamily base exports source)
    (offset : IdxExpr) (above : Nat) (env : Environment) (bands : Nat → Nat × Nat)
    (typeName blockName : String) (physical syndrome record : IdxExpr)
    (decls : List (String × String × Nat))
    (data : dataFamily ≠ "LogicalAncilla") (bounded : Bounded env bands exports)
    (separated : ∀ a b, a ≠ b → (above < a ↔ above < b) → disjoint (bands a) (bands b))
    (imports : ∀ depth ≤ above, (bands depth).2 ≤ env.eval offset)
    (positive : 0 < code.k) (rounds : 0 < code.d) (nonempty : result.factors ≠ [])
    (declared : (typeName, code.name, result.factors.length) ∈ decls)
    (commuting : (groundTarget env (LogicalRelocation.target offset above result.factors)).Pairwise
      factorsCommute)
    (logical : ∀ f ∈ result.factors, env.eval f.logical < code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval physical)
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval record)
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval syndrome)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context) (destination : CSite)
    (before : List GuardedPreparationCursor.Cursor)
    (scope : ∀ c ∈ before, FactorCompilation.Scope env ctx c base
      (ScopedPortRelocation.erase (exports.map (ScopedPortRelocation.move offset above))))
    (family : ∀ c ∈ before, c.family = "LogicalAncilla" ∧ c.addressing.dataFamily = dataFamily)
    (records : ∀ c ∈ before, ∀ pair ∈ c.records.used, pair.2 ≤ env.eval record) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.measP source destination) before
      [.atom (.measurement env
        (result.protocol offset above typeName blockName physical syndrome record))]
      (before.map (fun c ↦ c.write true destination.reg (ctx.index destination.idx)
        (ExecutionMatch.finalPair env
          (result.protocol offset above typeName blockName physical syndrome record)))) := by
  apply SourceComposition.Derivation.leaf (by trivial)
  induction before with
  | nil => exact .nil
  | cons c rest ih =>
      apply List.Forall₂.cons
      · apply PreparationMatch.Atom.ordinary
        apply ExecutionMatch.Atom.measP
        · exact result.checked offset above env bands typeName blockName physical syndrome record
            decls data bounded separated imports positive rounds nonempty declared commuting
            logical priorPhysical priorRecord priorSyndrome
        · apply ScopedPortRelocation.list_sound code positive env ctx c base
            (exports.map (ScopedPortRelocation.move offset above)) (scope c (by simp))
            (family c (by simp)).1 source _
          rw [(family c (by simp)).2]
          exact result.operands offset above
        · exact SurgeryEmission.fresh_pair code _ typeName blockName physical syndrome record
            _ env c.records rounds (records c (by simp))
      · exact ih (fun c member ↦ scope c (by simp [member]))
          (fun c member ↦ family c (by simp [member]))
          (fun c member ↦ records c (by simp [member]))

#verify_clean Result.operands
#verify_clean Result.width
#verify_clean Result.checked
#verify_clean Result.measurement

end FormalRV.Compile.ScopedSurgeryLowering
