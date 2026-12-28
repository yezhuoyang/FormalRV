import FormalRV.Compile.Lowering.Scoped.ScopedAllocationContext
import FormalRV.Compile.Lowering.Scoped.ScopedSurgeryLowering

/-!
# Origin and separation facts for generated surgery

This module shows that the allocation context supplies the origin and separation facts for generated
surgery (`lower`, `checked`, `measurement`). Individual reservations support interleaving, and no
interval-per-depth certificate is required.
-/

namespace FormalRV.Compile.ScopedAllocationSurgery

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation
open ScopedAllocationContext (State Allocated)

def lower (code : CodeBlock) (dataFamily : String) (base : IdxExpr) (state : State)
    (source : List PFactorS) :=
  ScopedSurgeryLowering.lower code dataFamily base state.ports source

variable {code : CodeBlock}

theorem checked (result : ScopedSurgeryLowering.Result code dataFamily base state.ports source)
    (offset : IdxExpr) (above depth : Nat) (env : Environment)
    (valid : Allocated env above depth state)
    (imports : OriginAllocationLedger.Imports env above offset state.ledger)
    (typeName blockName : String) (physical syndrome record : IdxExpr)
    (decls : List (String × String × Nat)) (data : dataFamily ≠ "LogicalAncilla")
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
  have origins := ScopedPortRelocation.list_origins code dataFamily base state.ports source
    result.factors data result.accepted
  exact LogicalRelocation.checked code env above offset result.factors typeName blockName
    physical syndrome record decls
    (OriginAllocationLedger.regions env above state.ledger state.ports valid.covered
      valid.separated result.factors origins)
    (OriginAllocationLedger.imported env above offset state.ledger state.ports valid.covered
      imports result.factors origins)
    positive rounds nonempty declared commuting logical priorPhysical priorRecord priorSyndrome

def measurement (result : ScopedSurgeryLowering.Result code dataFamily base state.ports source)
    (offset : IdxExpr) (above depth : Nat) (env : Environment)
    (valid : Allocated env above depth state)
    (imports : OriginAllocationLedger.Imports env above offset state.ledger)
    (typeName blockName : String) (physical syndrome record : IdxExpr)
    (decls : List (String × String × Nat)) (data : dataFamily ≠ "LogicalAncilla")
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
    (semantics : ∀ c ∈ before, FamilyCompilerContext.Invariant env ctx base
      (state.place offset above).toFamily c)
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
        · exact checked result offset above depth env valid imports typeName blockName
            physical syndrome record decls data positive rounds nonempty declared commuting
            logical priorPhysical priorRecord priorSyndrome
        · apply ScopedPortRelocation.list_sound code positive env ctx c base
            (state.ports.map (ScopedPortRelocation.move offset above))
            (semantics c (by simp)).scope (family c (by simp)).1 source _
          rw [(family c (by simp)).2]
          exact result.operands offset above
        · exact SurgeryEmission.fresh_pair code _ typeName blockName physical syndrome record
            _ env c.records rounds (records c (by simp))
      · exact ih (fun c member ↦ semantics c (by simp [member]))
          (fun c member ↦ family c (by simp [member]))
          (fun c member ↦ records c (by simp [member]))

#verify_clean checked
#verify_clean measurement

end FormalRV.Compile.ScopedAllocationSurgery
