import FormalRV.Compile.Lowering.Scoped.ScopedAllocationSurgery
import FormalRV.Examples.CompilerExport.ScopedLoweringParents

/-! Allocation contexts derived from the actual saved T/Y preparations, and controls for
interleaving and skipped CCZ preparation. Convex per-depth bounds are deliberately refuted. -/
namespace FormalRV.CompilerExportTests.OriginAllocationContext

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedAllocationContext
open ScopedLoopParentsFixture (source)

def first : QParamPPMAST := match source.progBody with
  | some (.app p _) => p
  | _ => .nop

def second : QParamPPMAST := match source.progBody with
  | some (.app _ (.forRange _ _ _ (.app p _))) => p
  | _ => .nop

def incoming : State := (lowerPrepare {} 0 true first).get (show
  (lowerPrepare {} 0 true first).isSome = true from rfl)

def inside : State := (lowerPrepare incoming.enter 1 true second).get (show
  (lowerPrepare incoming.enter 1 true second).isSome = true from rfl)

theorem incoming_allocated (env : Environment) : Allocated env 0 0 incoming :=
  (allocated_empty env 0 0).lowerPrepare true first incoming rfl

theorem inside_allocated (env : Environment) : Allocated env 0 1 inside := by
  have entered := (incoming_allocated env).enter 1 (by omega) (by
    change ∀ r ∈ [OriginAllocationLedger.reserve 0 (.lit 0) 1], r.depth ≤ 0
    simp [OriginAllocationLedger.reserve])
  exact entered.lowerPrepare true second inside rfl

theorem actual_ports : inside.ports = ScopedLoweringParents.exports := rfl

theorem imported (env : Environment) : OriginAllocationLedger.Imports env 0
    ScopedLoweringParents.offset inside.ledger := by
  intro r member old
  change r ∈ [OriginAllocationLedger.reserve 1 (.lit 0) 1,
    OriginAllocationLedger.reserve 0 (.lit 0) 1] at member
  rcases List.mem_cons.mp member with rfl | member
  · change 1 ≤ 0 at old
    omega
  · have same := List.mem_singleton.mp member
    subst r
    simp [OriginAllocationLedger.reserve, ScopedLoweringParents.offset, Environment.eval,
      nexpr_eval]

theorem positioned (env : Environment) (above depth : Nat) :
    Allocated env above depth (inside.place ScopedLoweringParents.offset 0) :=
  (inside_allocated env).place _ above depth (by omega) (imported env)

def compiled := (ScopedAllocationSurgery.lower ScopedLoopParents.code "LogicData" (.lit 0)
  inside ScopedLoweringParents.factors).get (show
    (ScopedAllocationSurgery.lower ScopedLoopParents.code "LogicData" (.lit 0)
      inside ScopedLoweringParents.factors).isSome = true from rfl)

theorem compiled_factors : compiled.factors = RelocatedParents.temporary := rfl

theorem exact_parents (env : Environment) :
    (TranslationValidation.parents env ScopedLoopParents.protocol.target).length =
      env.eval (ScopedParentCount.count [] compiled.factors) := by
  have relocated := OriginAllocationLedger.relocation ScopedLoopParents.code "LogicData" (.lit 0)
    ScopedLoweringParents.offset 0 env inside.ports ScopedLoweringParents.factors compiled.factors
    inside.ledger (by decide) compiled.accepted (inside_allocated env).covered
    (inside_allocated env).separated (imported env)
  simpa only [compiled_factors, ScopedLoweringParents.offset, RelocatedParents.actual_target]
    using! relocated.2

def interleaved : State :=
  ((({} : State).prepare 1 true .tState (.lit 0)).prepare 2 true .yState (.lit 1)).prepare
    1 true .tState (.lit 2)

theorem interleaved_allocated (env : Environment) : Allocated env 0 1 interleaved := by
  have a := (allocated_empty env 0 1).prepare true .tState (.lit 0)
  have b := (a.redepth 2 (by omega)).prepare true .yState (.lit 1)
  exact (b.redepth 1 (by omega)).prepare true .tState (.lit 2)

theorem convex_intervals_refused (env : Environment) (bands : Nat → Nat × Nat)
    (bounded : ScopedPortRelocation.Bounded env bands interleaved.ports) :
    ¬ TranslationValidation.disjoint (bands 1) (bands 2) := by
  have a := bounded (.lit 0) (.lit 0) 1 (by
    simp [interleaved, State.prepare, ScopedPortRelocation.prepare, PortPreparation.exports,
      PreparationExecution.arity])
  have b := bounded (.lit 1) (.add (.lit 0) (.lit 1)) 2 (by
    simp [interleaved, State.prepare, ScopedPortRelocation.prepare, PortPreparation.exports,
      PreparationExecution.arity])
  have c := bounded (.lit 2) (.add (.add (.lit 0) (.lit 1)) (.lit 1)) 1 (by
    simp [interleaved, State.prepare, ScopedPortRelocation.prepare, PortPreparation.exports,
      PreparationExecution.arity])
  change (bands 1).1 ≤ 0 ∧ 0 < (bands 1).2 at a
  change (bands 2).1 ≤ 1 ∧ 1 < (bands 2).2 at b
  change (bands 1).1 ≤ 2 ∧ 2 < (bands 1).2 at c
  intro overlap
  rcases overlap with left | right <;> omega

def skipped : State := ({} : State).prepare 0 false .cczState (.lit 7)

theorem skipped_allocated (env : Environment) : Allocated env 0 0 skipped :=
  (allocated_empty env 0 0).prepare false .cczState (.lit 7)

theorem skipped_reserves : ({} : Environment).eval skipped.next = 3 ∧
    skipped.ledger.length = 1 ∧ ScopedPortRelocation.resolve (.lit 7) skipped.ports = .error () :=
  ⟨rfl, rfl, rfl⟩

theorem compiled_checked (i : Nat) :
    (compiled.protocol ScopedLoweringParents.offset 0 "merged2" "LogicDataMerged0"
      (.mul (.var "i") (.lit 43)) (.mul (.var "i") (.lit 36))
      (.mul (.var "i") (.lit 6))).check ScopedLoopParents.code
        ScopedLoopParentsFixture.target.mergedDecls (ScopedLoweringParents.environment i) =
          true := by
  apply ScopedAllocationSurgery.checked compiled _ 0 1 _ (inside_allocated _) (imported _)
  · decide
  · decide
  · decide
  · rw [compiled_factors]; decide
  · decide
  · change (TranslationValidation.groundTarget (ScopedLoweringParents.environment i)
      ScopedLoopParents.protocol.target).Pairwise TranslationValidation.factorsCommute
    rw [RelocatedParents.actual_target]
    simp [TranslationValidation.groundTarget, TranslationValidation.groundFactor,
      TranslationValidation.factorsCommute, LogicalRelocation.target, LogicalRelocation.factor,
      RelocatedParents.temporary, ScopedParentCount.logical]
  · rw [compiled_factors]
    simp [RelocatedParents.temporary, ScopedParentCount.logical, Environment.eval, nexpr_eval,
      ScopedLoopParents.code, ScopedLoopParentsFixture.target]
  · simp [ScopedLoweringParents.environment]
  · simp [ScopedLoweringParents.environment]
  · simp [ScopedLoweringParents.environment]

#verify_clean incoming_allocated
#verify_clean inside_allocated
#verify_clean actual_ports
#verify_clean imported
#verify_clean positioned
#verify_clean compiled_factors
#verify_clean exact_parents
#verify_clean interleaved_allocated
#verify_clean convex_intervals_refused
#verify_clean skipped_allocated
#verify_clean skipped_reserves
#verify_clean compiled_checked

end FormalRV.CompilerExportTests.OriginAllocationContext
