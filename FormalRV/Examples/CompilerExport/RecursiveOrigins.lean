import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveContext
import FormalRV.Examples.CompilerExport.GuardNestedChoice
import FormalRV.Examples.CompilerExport.OriginLoopReturn
import FormalRV.Examples.CompilerExport.SingleTripParents

/-! Scoped contexts are generated from accepted saved source programs, without manually
replaying their preparation schedules. Controls exercise nested guards and imported origins. -/
namespace FormalRV.CompilerExportTests.RecursiveOrigins

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedAllocationContext (State Allocated)
open ScopedRecursiveContext (Result)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace Guarded
open GuardNestedChoice (cfg body)
open GuardNestedChoiceFixture (source target)
open ChoiceRecords (environment context start)

def compiled : Result cfg {} {} 0 body := ⟨GuardNestedChoice.result, GuardNestedChoice.lowered⟩

theorem accepted : ScopedRecursiveContext.lower cfg {} {} 0 body = .ok compiled := rfl

theorem allocated (env : Environment) (depth above : Nat) :
    Allocated env above depth (compiled.state depth) :=
  compiled.allocated (ScopedAllocationContext.allocated_empty env above depth)

theorem constructed (n fuel : Nat) : ∃ after,
    SparseReplay.Derivation cfg.code target.mergedDecls [start n]
      (SourceExecution.expand source.gadgets fuel (context n) body)
      (DynamicPreparationMatch.spine (compiled.body.output.tree cfg (environment n))) after ∧
      Allocated (environment n) 0 0 (compiled.state 0) ∧
      (∀ c ∈ after, FamilySparseContext.Invariant cfg (environment n) (context n)
          (compiled.sparse 0) c ∧
        ScopedAllocationContext.Invariant (environment n) (context n) cfg.base 0 0
          (compiled.state 0)
          (FamilySparseContext.staticCursor (environment n) (compiled.sparse 0) c)) ∧
      ContextHistory.Branches (environment n) {} compiled.body.after [start n] after :=
  compiled.correct (environment n) (context n) 0 0
    (ScopedAllocationContext.allocated_empty _ _ _) target.mergedDecls source.gadgets fuel
    [start n] (by decide) (by decide) (GuardNestedChoice.conditions n) (ChoiceSpine.fresh n)
    (by simp)
    (by
      intro c member
      obtain rfl := List.mem_singleton.mp member
      exact ChoiceRecords.entry n)
    (by intro c _; exact RecordFamilies.Tracks.empty _ _)

theorem reservation (env : Environment) :
    (compiled.state 0).ledger.map (fun r ↦ (r.depth, r.band.at env)) = [(0, 0, 7)] := rfl

theorem port_status :
    (ScopedPortRelocation.resolve (.lit 0) (compiled.state 0).ports).isOk = true ∧
    (ScopedPortRelocation.resolve (.lit 1) (compiled.state 0).ports).isOk = false ∧
    (ScopedPortRelocation.resolve (.lit 2) (compiled.state 0).ports).isOk = false ∧
    (ScopedPortRelocation.resolve (.lit 3) (compiled.state 0).ports).isOk = false ∧
    (ScopedPortRelocation.resolve (.lit 4) (compiled.state 0).ports).map
      (fun found ↦ (({} : Environment).eval found.1, found.2)) = .ok (6, 0) := by
  decide +kernel

#verify_clean accepted
#verify_clean allocated
#verify_clean constructed
#verify_clean reservation
#verify_clean port_status
end Guarded

namespace Imported
open SingleTripParents (cfg imports body prefixResult)
open OriginAllocationContext (incoming)

def compiled : Result cfg incoming imports prefixResult.nextName body :=
  ⟨SingleTripParents.compiled.body, SingleTripParents.compiled.accepted⟩

theorem accepted : ScopedRecursiveContext.lower cfg incoming imports prefixResult.nextName body =
    .ok compiled := rfl

theorem allocated (env : Environment) : Allocated env 1 1 (compiled.state 1) :=
  compiled.allocated
    (((ScopedAllocationContext.allocated_empty env 1 0).prepare true .tState (.lit 0)).redepth 1
      (by omega))

theorem origins :
    ScopedPortRelocation.resolve (.lit 0) (compiled.state 1).ports = .ok (.lit 0, 0) ∧
    (ScopedPortRelocation.resolve (.lit 1) (compiled.state 1).ports).map Prod.snd = .ok 1 :=
  ⟨rfl, rfl⟩

theorem bands (env : Environment) :
    (compiled.state 1).ledger.map (fun r ↦ (r.depth, r.band.at env)) =
      [(1, 1, 2), (0, 0, 1)] := rfl

#verify_clean accepted
#verify_clean allocated
#verify_clean origins
#verify_clean bands
end Imported

namespace LoopBody
open ConstructedPreparationLoop (cfg body environment)

def compiled : Result cfg {} {} 0 body :=
  ⟨OriginLoopReturn.boundResult.body, OriginLoopReturn.boundResult.accepted⟩

theorem allocated (env : Environment) : Allocated env 0 1 (compiled.state 1) :=
  compiled.allocated (ScopedAllocationContext.allocated_empty _ _ _)

theorem all_reservations (n i : Nat) (inside : i < n)
    (r : OriginAllocationLedger.Reservation) (member : r ∈ (compiled.state 1).ledger) :
    let bodyEnv := EnvironmentTransport.bind (environment n) "i" i
    let placed := OriginAllocationLedger.move
      (LoopBodySlots.index "i" (.lit 0) (.lit 0) (.lit 2)) 0 r
    0 ≤ bodyEnv.eval placed.band.lo ∧
      bodyEnv.eval placed.band.hi ≤ (environment n).eval OriginLoopReturn.returned.next := by
  have origin : r.depth = 1 := by
    obtain rfl := List.mem_singleton.mp member
    rfl
  have bounded := ScopedLoopReturn.body_reservation (environment n) {} (compiled.state 1) 0 0 1
    "i" (.lit 0) (.var "n") ConstructedPreparationLoop.start ConstructedPreparationLoop.result.after
    OriginLoopReturn.boundResult.logical rfl rfl rfl i inside (allocated _) (by omega)
    r member (by omega)
  simpa only [show (environment n).eval (.lit 0) = 0 from rfl, Nat.zero_add] using! bounded

#verify_clean allocated
#verify_clean all_reservations
end LoopBody

namespace Records
open MixedLoopRecords (cfg environment)

def caller : State := { records := MixedLoopRecords.loopState.records }

def position : LocalLowering.State :=
  { record := .add (.lit 4) (.mul (.var "n") (.lit 2)) }

def finalSource : QParamPPMAST := match MixedLoopRecordsFixture.source.progBody with
  | some (.app _ (.app _ (.app _ (.app _ (.app _ (.app measurement _)))))) => measurement
  | _ => .nop

def attempt := ScopedRecursiveContext.lower cfg caller position 0 finalSource

theorem accepted : attempt.toOption.isSome = true := by decide +kernel

def compiled := attempt.toOption.get accepted

theorem actual_source : finalSource =
    .measP [⟨.lit 0, .z, .q⟩] ⟨.lit 3, .c⟩ := rfl

theorem retained_family : (compiled.state 0).records.drop 1 = caller.records := rfl

theorem newest (n : Nat) : RecordFamilies.resolve (environment n) .c (.lit 3)
    (compiled.state 0).records = .ok (some (4 + n * 2, 6 + n * 2)) := by
  change Except.ok (some (4 + n * 2 + 2 - 2, 4 + n * 2 + 2)) = _
  congr 3
  omega

theorem unrelated (n : Nat) : RecordFamilies.resolve (environment n) .m (.lit 0)
    (compiled.state 0).records = .ok (some (0, 2)) :=
  MixedLoopRecords.old_scalar n

#verify_clean accepted
#verify_clean actual_source
#verify_clean retained_family
#verify_clean newest
#verify_clean unrelated
end Records

end FormalRV.CompilerExportTests.RecursiveOrigins
