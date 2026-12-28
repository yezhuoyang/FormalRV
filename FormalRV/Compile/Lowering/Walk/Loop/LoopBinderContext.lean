import FormalRV.Compile.Lowering.Walk.Loop.LoopReentryContext
import FormalRV.Compile.Source.SourceScope
import FormalRV.Compile.Index.IndexScope
import FormalRV.Compile.Lowering.Walk.EnvironmentTransport

/-!
# Imported bindings across loop iterations

This module transports imported bindings between loop iterations. Only indices free of the loop
binder are retained (`portFree`, `recordFree`, `free`, `eval_free`). Resource positions may depend
on the binder and advance by a separate arithmetic bound (`transfer`). The actual cursor, including
active ports and its entire allocation log, is unchanged; `leave` restores the enclosing scalar
scope while keeping every real allocation and active port.
-/

namespace FormalRV.Compile.LoopBinderContext

open FormalRV.Core
open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config State bases)
open HierarchicalLowering (SparseInvariant staticCursor)
open EnvironmentTransport (bind)

def portFree (binder : String) : SymbolicPorts.Export → Bool
  | .prepared source patch => IndexScope.absent binder source && IndexScope.absent binder patch
  | .barrier none => true
  | .barrier (some source) => IndexScope.absent binder source

def recordFree (binder : String) (item : SymbolicRecordLookup.Entry) : Bool :=
  IndexScope.absent binder item.index && IndexScope.absent binder item.band.lo &&
    IndexScope.absent binder item.band.hi

def free (binder : String) (state : CompilerContext.State) : Bool :=
  state.ports.all (portFree binder) && state.records.all (recordFree binder)

/-- The environment of iteration `iteration` of a loop over `binder` from `lower`. -/
def environment (env : Environment) (binder : String) (lower iteration : Nat) : Environment :=
  bind env binder (lower + iteration)

/-- The source context of iteration `iteration`. -/
def context (env : Environment) (binder : String) (lower iteration : Nat) :=
  CheckedExecution.sourceContext (environment env binder lower iteration)

theorem eval_free (env : Environment) (binder : String) (value : Nat) (index : IdxExpr)
    (unused : IndexScope.absent binder index = true) :
    (bind env binder value).eval index = env.eval index := by
  have scalars : (fun name ↦ ((bind env binder value).vars.lookup name).getD 0) =
      Symbolic.Env.update (fun name ↦ (env.vars.lookup name).getD 0) binder value := by
    funext name
    by_cases equal : name = binder
    · subst name; simp [EnvironmentTransport.bind, Symbolic.Env.update]
    · simp [EnvironmentTransport.bind, List.lookup, Symbolic.Env.update, equal,
        beq_eq_false_iff_ne.mpr equal]
  change index.eval _ env.arrays = index.eval _ env.arrays
  rw [scalars]
  exact IndexScope.independent binder index unused _ _ value

theorem represents (env : Environment) (binder : String) (first second : Nat)
    (family : String) (item : SymbolicPorts.Export) (writes : List PortHistory.Write)
    (unused : portFree binder item = true) :
    SymbolicPorts.Represents (bind env binder first) family item writes ↔
      SymbolicPorts.Represents (bind env binder second) family item writes := by
  cases item with
  | prepared source patch =>
      obtain ⟨hs, hp⟩ := Bool.and_eq_true_iff.mp unused
      simp only [SymbolicPorts.Represents, eval_free env binder _ source hs,
        eval_free env binder _ patch hp]
  | barrier source =>
      cases source with
      | none => rfl
      | some source => simp only [SymbolicPorts.Represents, eval_free env binder _ source unused]

theorem ports (env : Environment) (binder : String) (first second : Nat)
    (family : String) (exports : List SymbolicPorts.Export) (active : PortHistory.Map)
    (unused : exports.all (portFree binder) = true)
    (tracked : SymbolicPorts.Tracks (bind env binder first) family exports active) :
    SymbolicPorts.Tracks (bind env binder second) family exports active := by
  obtain ⟨actual, initial, shape, valid, ledger⟩ := tracked
  refine ⟨actual, initial, shape, ?_, ledger⟩
  intro item member
  have entryMember : item.1 ∈ exports := shape ▸ List.mem_map.mpr ⟨item, member, rfl⟩
  exact (represents env binder first second family item.1 item.2
    (List.all_eq_true.mp unused _ entryMember)).mp (valid item member)

theorem writes (env : Environment) (binder : String) (first second : Nat)
    (item : SymbolicRecordLookup.Entry) (taken : Bool)
    (unused : recordFree binder item = true) :
    SymbolicRecordLookup.writes (bind env binder first) item taken =
      SymbolicRecordLookup.writes (bind env binder second) item taken := by
  obtain ⟨low, hh⟩ := Bool.and_eq_true_iff.mp unused
  obtain ⟨hi, hl⟩ := Bool.and_eq_true_iff.mp low
  simp only [SymbolicRecordLookup.writes, FormalRV.QParamQEC.Syntax.Band.at,
    eval_free env binder _ item.index hi, eval_free env binder _ item.band.lo hl,
    eval_free env binder _ item.band.hi hh]

theorem records (env : Environment) (binder : String) (first second : Nat)
    (entries : List SymbolicRecordLookup.Entry) (cursor : Cursor)
    (unused : entries.all (recordFree binder) = true)
    (tracked : RecordComposition.Tracks (bind env binder first) entries cursor) :
    RecordComposition.Tracks (bind env binder second) entries cursor := by
  obtain ⟨actual, initial, shape, known, ledger⟩ := tracked
  refine ⟨actual, initial, shape, known, ?_⟩
  have history : SymbolicRecordLookup.history (bind env binder first) actual =
      SymbolicRecordLookup.history (bind env binder second) actual := by
    apply List.flatMap_congr
    intro item member
    exact writes env binder first second item.1 item.2 (List.all_eq_true.mp unused _
      (shape ▸ List.mem_map.mpr ⟨item, member, rfl⟩))
  rw [← history]
  exact ledger

/-- The arithmetic premise concerns allocation positions only, never intermediate executions. -/
theorem transfer (cfg : Config) (env : Environment) (binder : String) (first second : Nat)
    (state next : State) (cursor : Cursor)
    (samePorts : next.bindings.ports = state.bindings.ports)
    (sameRecords : next.bindings.records = state.bindings.records)
    (unused : free binder state.bindings = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : SparseInvariant cfg (bind env binder first)
      (CheckedExecution.sourceContext (bind env binder first)) state cursor)
    (ordered : ReservationTraversal.Ordered (bases (bind env binder first) state)
      (bases (bind env binder second) next)) :
    SparseInvariant cfg (bind env binder second)
      (CheckedExecution.sourceContext (bind env binder second)) next cursor := by
  obtain ⟨hp, hr⟩ := Bool.and_eq_true_iff.mp unused
  refine ⟨valid.bound.trans ordered.2.2.2, ?_⟩
  refine ⟨⟨⟨?_, rfl, ?_, ?_⟩, ?_, rfl⟩, valid.exact.family, valid.exact.dataFamily,
    ?_, ?_, ?_, ?_, valid.exact.names⟩
  · funext name; exact SourceScope.scalar_lookup _ _
  · simpa only [eval_free env binder _ cfg.base baseFree] using!
      valid.exact.bindings.scope.placement
  · rw [samePorts]
    exact ports env binder first second _ _ _ hp valid.exact.bindings.scope.ports
  · rw [sameRecords]
    exact records env binder first second _ _ hr valid.exact.bindings.records
  · intro pair member; exact (valid.exact.recordCeiling pair member).trans ordered.2.1
  · intro pair member; exact (valid.exact.physicalFloor pair member).trans ordered.1
  · intro pair member; exact (valid.exact.syndromeFloor pair member).trans ordered.2.2.1
  · intro pair member; exact (valid.exact.recordFloor pair member).trans ordered.2.1

/-- Restore the enclosing scalar scope while keeping every real allocation and active port. -/
theorem leave (cfg : Config) (env : Environment) (binder : String) (value : Nat)
    (state next : State) (cursor : Cursor)
    (samePorts : next.bindings.ports = state.bindings.ports)
    (sameRecords : next.bindings.records = state.bindings.records)
    (unused : free binder state.bindings = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : SparseInvariant cfg (bind env binder value)
      (CheckedExecution.sourceContext (bind env binder value)) state cursor)
    (ordered : ReservationTraversal.Ordered (bases (bind env binder value) state)
      (bases env next)) :
    SparseInvariant cfg env (CheckedExecution.sourceContext env) next cursor := by
  obtain ⟨hp, hr⟩ := Bool.and_eq_true_iff.mp unused
  let original := (env.vars.lookup binder).getD 0
  have equivalent := EnvironmentTransport.bind_equivalent env binder original rfl
  refine ⟨valid.bound.trans ordered.2.2.2, ?_⟩
  refine ⟨⟨⟨?_, rfl, ?_, ?_⟩, ?_, rfl⟩, valid.exact.family, valid.exact.dataFamily,
    ?_, ?_, ?_, ?_, valid.exact.names⟩
  · funext name; exact SourceScope.scalar_lookup _ _
  · simpa only [eval_free env binder _ cfg.base baseFree] using!
      valid.exact.bindings.scope.placement
  · rw [samePorts]
    exact equivalent.ports.mp
      (ports env binder value original _ _ _ hp valid.exact.bindings.scope.ports)
  · rw [sameRecords]
    exact equivalent.records.mp
      (records env binder value original _ _ hr valid.exact.bindings.records)
  · intro pair member; exact (valid.exact.recordCeiling pair member).trans ordered.2.1
  · intro pair member; exact (valid.exact.physicalFloor pair member).trans ordered.1
  · intro pair member; exact (valid.exact.syndromeFloor pair member).trans ordered.2.2.1
  · intro pair member; exact (valid.exact.recordFloor pair member).trans ordered.2.1

#verify_clean eval_free
#verify_clean represents
#verify_clean ports
#verify_clean writes
#verify_clean records
#verify_clean transfer
#verify_clean leave

end FormalRV.Compile.LoopBinderContext
