import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopCorrect
import FormalRV.Examples.CompilerExport.ConstructedLoopContext
import FormalRV.Examples.CompilerExport.OriginAllocationContext

/-! The actual LoopGap loop returns its allocation ledger and semantic context for every n.
Both branch slots remain reserved; the following saved preparation starts beyond the entire
loop. A depth-reuse control shows why retaining the nested ledger unchanged is insufficient. -/
namespace FormalRV.CompilerExportTests.OriginLoopReturn

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
open ScopedAllocationContext
open ConstructedPreparationLoop (cfg environment body position start result)

def returned := ScopedLoopReturn.close ({} : State) 0 "i" (.lit 0) (.var "n") start result.after

theorem constructed (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code LoopGapFixture.target.mergedDecls [({} : Cursor)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 0) (.var "n") body))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 0) (.var "n") result.output))
      outputs ∧ Allocated (environment n) 0 0 returned ∧ ∀ c ∈ outputs,
        FamilySparseContext.Invariant cfg (environment n)
          (CheckedExecution.sourceContext (environment n))
          ConstructedLoopContext.Preparation.state c ∧
        Invariant (environment n) (CheckedExecution.sourceContext (environment n)) cfg.base 0 0
          returned (FamilySparseContext.staticCursor (environment n)
            ConstructedLoopContext.Preparation.state c) := by
  exact ScopedLoopCorrect.correct cfg (environment n) "i" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl [] body {} position 0 fuel LoopGapFixture.target.mergedDecls
    result ConstructedPreparationLoop.lowered rfl rfl (by decide) (by decide)
    (fun i _ ↦ ConstructedPreparationLoop.conditions n i)
    (fun i _ ↦ ConstructedPreparationLoop.fresh n i)
    (fun i _ ↦ ConstructedPreparationLoop.room n i) [({} : Cursor)] (by simp)
    (by intro c member; obtain rfl := List.mem_singleton.mp member
        exact ConstructedPreparationLoop.initial n)
    {} 0 0 (allocated_empty _ _ _) rfl
    (by intro c _; exact RecordFamilies.Tracks.empty _ _)
    (by intro c _; exact SymbolicPorts.Tracks.empty _ _ _)
    (.lit 2) rfl rfl rfl rfl

theorem allocated (n : Nat) : Allocated (environment n) 0 0 returned :=
  ScopedLoopReturn.allocated_folded (allocated_empty _ _ _) "i" (.lit 0) (.var "n") (.lit 2)
    start result.after rfl rfl rfl rfl

theorem reservation (n : Nat) :
    returned.ledger.map (fun r ↦ (r.depth, r.band.at (environment n))) = [(0, 0, n * 2)] := rfl

theorem barrier : ScopedPortRelocation.resolve (.lit 0) returned.ports = .error () := rfl

theorem sibling_entry (n : Nat) : Allocated (environment n) 0 1 returned.enter :=
  (allocated n).enter 1 (by omega)
    (ScopedLoopReturn.depths {} 0 "i" (.lit 0) (.var "n") start result.after (by simp))

def nextSource : QParamPPMAST := match LoopGapFixture.source.progBody with
  | some (.app _ (.app preparation _)) => preparation
  | _ => .nop

def continued := (lowerPrepare returned 0 true nextSource).get (show
  (lowerPrepare returned 0 true nextSource).isSome = true from rfl)

theorem source_preparation : nextSource = .prepMagic .tState (.lit 1) := rfl

theorem continued_allocated (n : Nat) : Allocated (environment n) 0 0 continued :=
  (allocated n).lowerPrepare true nextSource continued rfl

theorem continued_context (n : Nat) (cursor : Cursor)
    (valid : Invariant (environment n) (CheckedExecution.sourceContext (environment n)) cfg.base
      0 0 returned cursor) :
    Invariant (environment n) (CheckedExecution.sourceContext (environment n)) cfg.base 0 0
      continued (cursor.prepare true .tState 1) :=
  valid.prepare true true .tState (.lit 1) (by intros; rfl)

theorem continued_position (n : Nat) : (environment n).eval continued.next = n * 2 + 1 ∧
    ScopedPortRelocation.resolve (.lit 1) continued.ports = .ok (returned.next, 0) := ⟨rfl, rfl⟩

def actualParents : FormalRV.QParamQEC.Syntax.LTarget :=
  LoopGapFixture.target.body.spine.foldl (fun parents p ↦ match p with
    | .stmt (.mergeOp factors _) => factors
    | _ => parents) []

theorem emitted_parent (n : Nat) : TranslationValidation.groundTarget (environment n)
    actualParents = [("LogicalAncilla", n * 2, 0, .z)] := rfl

theorem emitted_lookup (n : Nat) :
    (ScopedPortRelocation.resolve (.lit 1) continued.ports).map
      (fun found ↦ [("LogicalAncilla", (environment n).eval found.1, 0,
        FormalRV.PPM.Prog.PKind.z)]) =
        .ok (TranslationValidation.groundTarget (environment n) actualParents) := rfl

theorem nested_depths_cannot_be_reused :
    ¬ (∀ r ∈ OriginAllocationContext.interleaved.ledger, r.depth ≤ 1) := by
  intro bound
  have impossible := bound (OriginAllocationLedger.reserve 2 (.add (.lit 0) (.lit 1)) 1)
    (by simp [OriginAllocationContext.interleaved, State.prepare, PreparationExecution.arity])
  change 2 ≤ 1 at impossible
  omega

def localBody : State :=
  (({} : State).prepare 1 false .tState (.lit 0)).prepare 1 false .yState (.lit 0)

theorem actual_choice : body =
    .ite (.isZero (.var "i")) (.prepMagic .tState (.lit 0)) (.prepMagic .yState (.lit 0)) := rfl

theorem local_allocated (env : TranslationValidation.Environment) :
    Allocated env 0 1 localBody :=
  ((allocated_empty env 0 1).prepare false .tState (.lit 0)).prepare false .yState (.lit 0)

def boundAttempt := LoopBodyLowering.lower cfg {} 0 body "i" (.lit 0) (.var "n")

theorem bound_accepted : boundAttempt.isSome = true := by decide +kernel

def boundResult := boundAttempt.get bound_accepted

theorem actual_bound : boundResult.body.after.bindings.next = localBody.next ∧
    boundResult.logical.upper = .lit 2 := ⟨rfl, rfl⟩

theorem all_reservations (n i : Nat) (inside : i < n)
    (r : OriginAllocationLedger.Reservation) (member : r ∈ localBody.ledger) :
    let bodyEnv := EnvironmentTransport.bind (environment n) "i" i
    let placed := OriginAllocationLedger.move
      (LoopBodySlots.index "i" (.lit 0) (.lit 0) (.lit 2)) 0 r
    0 ≤ bodyEnv.eval placed.band.lo ∧
      bodyEnv.eval placed.band.hi ≤ (environment n).eval returned.next := by
  have origin : r.depth = 1 := by
    change r ∈ [OriginAllocationLedger.reserve 1 (.add (.lit 0) (.lit 1)) 1,
      OriginAllocationLedger.reserve 1 (.lit 0) 1] at member
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · obtain rfl := List.mem_singleton.mp member; rfl
  have bounded := ScopedLoopReturn.body_reservation (environment n) {} localBody 0 0 1 "i"
    (.lit 0) (.var "n") start result.after boundResult.logical rfl rfl rfl i inside
    (local_allocated _) (by omega) r member (by omega)
  simpa only [show (environment n).eval (.lit 0) = 0 from rfl, Nat.zero_add] using! bounded

#verify_clean constructed
#verify_clean allocated
#verify_clean reservation
#verify_clean barrier
#verify_clean sibling_entry
#verify_clean source_preparation
#verify_clean continued_allocated
#verify_clean continued_context
#verify_clean continued_position
#verify_clean emitted_parent
#verify_clean emitted_lookup
#verify_clean nested_depths_cannot_be_reused
#verify_clean actual_choice
#verify_clean local_allocated
#verify_clean bound_accepted
#verify_clean actual_bound
#verify_clean all_reservations

end FormalRV.CompilerExportTests.OriginLoopReturn
