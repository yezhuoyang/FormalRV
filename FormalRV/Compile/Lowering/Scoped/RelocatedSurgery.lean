import FormalRV.Compile.Lowering.Resources.ProgramRelocation
import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveContext
import FormalRV.Compile.Lowering.Scoped.ScopedSurgeryLowering

/-!
# Validation of relocated surgery instructions

This module validates the actual relocated surgery instructions, including all four resource namespaces
(`checked`, `emitted`, `checked_scoped`, `final_pair`, `measurement`). The temporary unplaced protocol need
not itself pass an addressed-code check.
-/

namespace FormalRV.Compile.RelocatedSurgery

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation
open ProgramRelocation (Offsets band protocol)
open FormalRV.QParamPPM
open ScopedAllocationContext (State Allocated)

variable {state : State}

theorem checked (code : CodeBlock) (target : LTarget) (typeName blockName : String)
    (physical syndrome record parentWidth : IdxExpr) (offset : Offsets) (above : Nat)
    (env : Environment) (decls : List (String × String × Nat))
    (positive : 0 < code.k) (rounds : 0 < code.d) (nonempty : target ≠ [])
    (declared : (typeName, code.name, target.length) ∈ decls)
    (commuting : (groundTarget env (LogicalRelocation.target offset.logical above target)).Pairwise
      factorsCommute)
    (logical : ∀ f ∈ target, env.eval f.logical < code.k)
    (exactWidth : env.eval parentWidth =
      (parents env (LogicalRelocation.target offset.logical above target)).length *
        code.d * code.stabs.length)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval (.add offset.physical physical))
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval (.add offset.record record))
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval (.add offset.syndrome syndrome)) :
    (protocol offset above (SurgeryEmission.emit code target typeName blockName
      physical syndrome record parentWidth)).check code decls env = true := by
  apply (Protocol.check_iff _ _ _ _).mpr
  refine ⟨positive, rounds, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, commuting, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [protocol, SurgeryEmission.emit, LogicalRelocation.target] using! nonempty
  · simpa [protocol, SurgeryEmission.emit, ProgramRelocation.merged,
      LogicalRelocation.target] using! declared
  · simp [protocol, SurgeryEmission.emit, ProgramRelocation.extraction, LogicalRelocation.target]
  · intro f member
    obtain ⟨g, present, rfl⟩ := List.mem_map.mp member
    simpa only [(LogicalRelocation.metadata offset.logical above g).1] using! logical g present
  · change env.eval offset.physical + (env.eval physical + 1) =
      env.eval offset.physical + env.eval physical + 1
    omega
  · change env.eval offset.physical + (env.eval physical + 1 + 2 * code.d) =
      env.eval offset.physical + (env.eval physical + 1) + 2 * code.d
    omega
  · change env.eval offset.record + (env.eval record + 2 * code.d) =
      env.eval offset.record + env.eval record + 2 * code.d
    omega
  · change env.eval offset.syndrome + (env.eval syndrome + env.eval parentWidth) =
      env.eval offset.syndrome + env.eval syndrome + _
    rw [exactWidth]
    dsimp only [protocol, SurgeryEmission.emit]
    omega
  · refine ⟨band offset.physical
      (SurgeryEmission.span (.add (.add physical (.lit 1)) (.lit (2 * code.d))) parentWidth),
      rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change env.eval offset.physical + (env.eval physical + 1 + 2 * code.d +
        env.eval parentWidth) = env.eval offset.physical + (env.eval physical + 1 + 2 * code.d) + _
      rw [exactWidth]
      dsimp only [protocol, SurgeryEmission.emit]
      omega
    · exact Or.inl le_rfl
    · apply Or.inl
      change env.eval offset.physical + (env.eval physical + 1) ≤
        env.eval offset.physical + (env.eval physical + 1 + 2 * code.d)
      omega
    · exact Or.inl le_rfl
    · intro old member
      have h := priorPhysical old member
      simp only [protocol, SurgeryEmission.emit, SurgeryEmission.span, ProgramRelocation.merged,
        band, Band.at, Environment.eval, nexpr_eval, disjoint] at h ⊢
      exact ⟨Or.inr h, Or.inr (by omega), Or.inr (by omega)⟩
  · intro old member
    exact Or.inr (priorRecord old member)
  · intro old member
    exact Or.inr (priorSyndrome old member)

variable {code : CodeBlock}

def emitted (result : ScopedSurgeryLowering.Result code dataFamily base state.ports source)
    (offset : Offsets) (above : Nat) (typeName blockName : String)
    (physical syndrome record : IdxExpr) : Protocol :=
  protocol offset above (SurgeryEmission.emit code result.factors typeName blockName
    physical syndrome record (LogicalRelocation.width code result.factors))

theorem checked_scoped
    (result : ScopedSurgeryLowering.Result code dataFamily base state.ports source)
    (offset : Offsets) (above depth : Nat) (env : Environment)
    (valid : Allocated env above depth state)
    (imports : OriginAllocationLedger.Imports env above offset.logical state.ledger)
    (typeName blockName : String) (physical syndrome record : IdxExpr)
    (decls : List (String × String × Nat)) (data : dataFamily ≠ "LogicalAncilla")
    (positive : 0 < code.k) (rounds : 0 < code.d) (nonempty : result.factors ≠ [])
    (declared : (typeName, code.name, result.factors.length) ∈ decls)
    (commuting : (groundTarget env
      (LogicalRelocation.target offset.logical above result.factors)).Pairwise factorsCommute)
    (logical : ∀ f ∈ result.factors, env.eval f.logical < code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval (.add offset.physical physical))
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval (.add offset.record record))
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval (.add offset.syndrome syndrome)) :
    (emitted result offset above typeName blockName physical syndrome record).check code decls env =
      true := by
  have origins := ScopedPortRelocation.list_origins code dataFamily base state.ports source
    result.factors data result.accepted
  exact checked code result.factors typeName blockName physical syndrome record
    (LogicalRelocation.width code result.factors) offset above env decls positive rounds
    nonempty declared commuting logical
    (LogicalRelocation.exact_width code env above offset.logical result.factors
      (OriginAllocationLedger.regions env above state.ledger state.ports valid.covered
        valid.separated result.factors origins)
      (OriginAllocationLedger.imported env above offset.logical state.ledger state.ports
        valid.covered imports result.factors origins)) priorPhysical priorRecord priorSyndrome

theorem final_pair (result : ScopedSurgeryLowering.Result code dataFamily base state.ports source)
    (offset : Offsets) (above : Nat) (typeName blockName : String)
    (physical syndrome record : IdxExpr) (env : Environment) :
    ExecutionMatch.finalPair env (emitted result offset above typeName blockName
      physical syndrome record) =
      (env.eval offset.record + env.eval record + 2 * code.d - 2,
        env.eval offset.record + env.eval record + 2 * code.d) := by
  change (env.eval offset.record + (env.eval record + 2 * code.d) - 2,
    env.eval offset.record + (env.eval record + 2 * code.d)) = _
  simp only [Nat.add_assoc]

def measurement (result : ScopedSurgeryLowering.Result code dataFamily base state.ports source)
    (offset : Offsets) (above depth : Nat) (env : Environment)
    (valid : Allocated env above depth state)
    (imports : OriginAllocationLedger.Imports env above offset.logical state.ledger)
    (typeName blockName : String) (physical syndrome record : IdxExpr)
    (decls : List (String × String × Nat)) (data : dataFamily ≠ "LogicalAncilla")
    (positive : 0 < code.k) (rounds : 0 < code.d) (nonempty : result.factors ≠ [])
    (declared : (typeName, code.name, result.factors.length) ∈ decls)
    (commuting : (groundTarget env
      (LogicalRelocation.target offset.logical above result.factors)).Pairwise factorsCommute)
    (logical : ∀ f ∈ result.factors, env.eval f.logical < code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval (.add offset.physical physical))
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval (.add offset.record record))
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval (.add offset.syndrome syndrome))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context) (destination : CSite)
    (before : List GuardedPreparationCursor.Cursor)
    (semantics : ∀ c ∈ before, FamilyCompilerContext.Invariant env ctx base
      (state.place offset.logical above).toFamily c)
    (family : ∀ c ∈ before, c.family = "LogicalAncilla" ∧ c.addressing.dataFamily = dataFamily)
    (records : ∀ c ∈ before, ∀ pair ∈ c.records.used,
      pair.2 ≤ env.eval (.add offset.record record)) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.measP source destination) before
      [.atom (.measurement env (emitted result offset above typeName blockName
        physical syndrome record))]
      (before.map (fun c ↦ c.write true destination.reg (ctx.index destination.idx)
        (ExecutionMatch.finalPair env (emitted result offset above typeName blockName
          physical syndrome record)))) := by
  apply SourceComposition.Derivation.leaf (by trivial)
  induction before with
  | nil => exact .nil
  | cons c rest ih =>
      apply List.Forall₂.cons
      · apply PreparationMatch.Atom.ordinary
        apply ExecutionMatch.Atom.measP
        · exact checked_scoped result offset above depth env valid imports typeName blockName
            physical syndrome record decls data positive rounds nonempty declared commuting
            logical priorPhysical priorRecord priorSyndrome
        · apply ScopedPortRelocation.list_sound code positive env ctx c base
            (state.ports.map (ScopedPortRelocation.move offset.logical above))
            (semantics c (by simp)).scope (family c (by simp)).1 source _
          rw [(family c (by simp)).2]
          exact result.operands offset.logical above
        · intro member
          have h := records c (by simp) _ member
          rw [final_pair] at h
          change env.eval offset.record + env.eval record + 2 * code.d ≤
            env.eval offset.record + env.eval record at h
          omega
      · exact ih (fun c member ↦ semantics c (by simp [member]))
          (fun c member ↦ family c (by simp [member]))
          (fun c member ↦ records c (by simp [member]))

#verify_clean checked
#verify_clean checked_scoped
#verify_clean final_pair
#verify_clean measurement

end FormalRV.Compile.RelocatedSurgery
