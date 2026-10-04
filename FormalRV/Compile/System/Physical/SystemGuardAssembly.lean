import FormalRV.Compile.System.Physical.SystemGuardValidation
import FormalRV.Compile.System.Physical.SystemGuardOptional
import FormalRV.QParamSpecSys.Instrument.SystemPotentialSSA

/-! Assemble a source-linked guard boundary from its actual structured read prefix. Prefix
loops keep their lexical environments and timestamps; conditional prefixes and opaque calls
are refused. The guarded body remains opaque. Traffic is compared with multiplicity, allowing
the compiler to reorder transfers without changing the source's grouped parity predicate.
Machine capacity, record readiness and ownership still use the canonical resource certificate. -/
namespace FormalRV.Compile.SystemGuardAssembly

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
set_option autoImplicit false

def prefixCheck (env : Environment) (offset : Nat) : SysProg → Bool
  | .skip => true
  | .op op => SystemGuardValidation.serviceCheck env op.reads op
  | .seq a b => prefixCheck env offset a && prefixCheck env offset b
  | .forRange name lo hi period body =>
      (List.range (hi.eval env - lo.eval env)).all (fun j ↦
        prefixCheck (SystemInstrument.bind env name (lo.eval env + j))
          (offset + j * period.toNs env) body)
  | .guard _ _ | .call _ _ _ => false

def history (env : Environment) (offset : Nat) (program : SysProg) : List Event :=
  SystemPotentialSSA.inventory (fun _ _ _ ↦ []) env offset program

private theorem indices_identity {α : Type*} (body : Nat → Step α) (indices : List Nat)
    (unchanged : ∀ i ∈ indices, ∀ state, body i state = .ok [state]) (state : State α) :
    runIndices body indices state = .ok [state] := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [runIndices, unchanged i (by simp), follow, collect]
    rw [ih (fun j member ↦ unchanged j (by simp [member]))]
    rfl

/-- Any reader with the certified classical-service behavior can reuse the same prefix walk.
Only the reached service leaves are obligations; the guarded body stays opaque. -/
theorem prefix_identity_of {α : Type*} (leaf : Leaf α)
    (services : ∀ env offset op, SystemGuardValidation.serviceCheck env op.reads op = true →
      ∀ state, leaf env offset op state = .ok [state])
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : prefixCheck env offset program = true) (calls : Calls α) (state : State α) :
    run leaf calls env offset program state = .ok [state] := by
  induction program generalizing env offset state with
  | skip => rfl
  | op op => exact services env offset op accepted state
  | seq a b ia ib =>
    simp only [prefixCheck, Bool.and_eq_true] at accepted
    rw [SystemGuardOptional.prepend_identity _ calls env offset a b state
      (ia env offset accepted.1 state)]
    exact ib env offset accepted.2 state
  | forRange name lo hi period body ih =>
    exact indices_identity _ _ (fun j member ↦ ih _ _
      (List.all_eq_true.mp accepted j member)) state
  | guard bands body ih => contradiction
  | call name args start => contradiction

theorem prefix_identity {n : Nat} (arena : SystemEncoder.Block n)
    (physical : arena.reg ≠ .patch) (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : prefixCheck env offset program = true)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset program state = .ok [state] := by
  exact prefix_identity_of _ (fun env offset op valid ↦
    SystemGuardValidation.service_identity arena env op.reads op physical valid offset)
    env offset program accepted calls state

private theorem trips_exact (allowed : Nat → Language) (full : Nat → List Event)
    (indices : List Nat) (exact : ∀ i ∈ indices, ∀ trace, allowed i trace ↔ trace = full i)
    (trace : List Event) : trips allowed indices trace ↔ trace = indices.flatMap full := by
  induction indices generalizing trace with
  | nil => rfl
  | cons i rest ih =>
    simp only [trips, append, List.flatMap_cons]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      rw [(exact i (by simp) a).mp ha,
        (ih (fun j member ↦ exact j (by simp [member])) b).mp hb]
    · intro same
      exact ⟨full i, rest.flatMap full, (exact i (by simp) _).mpr rfl,
        (ih (fun j member ↦ exact j (by simp [member])) _).mpr rfl, same⟩

/-- The inventory is an exact executed prefix here, not merely a potential branch union. -/
theorem prefix_paths (calls : CallLanguages) (env : Environment) (offset : Nat)
    (program : SysProg) (accepted : prefixCheck env offset program = true) (trace : List Event) :
    paths calls env offset program trace ↔ trace = history env offset program := by
  induction program generalizing env offset trace with
  | skip => rfl
  | op op => rfl
  | seq a b ia ib =>
    simp only [prefixCheck, Bool.and_eq_true] at accepted
    simp only [paths, append, ia env offset accepted.1, ib env offset accepted.2]
    simp [history, SystemPotentialSSA.inventory]
  | forRange name lo hi period body ih =>
    exact trips_exact _ _ _ (fun j member ↦ ih _ _
      (List.all_eq_true.mp accepted j member)) trace
  | guard bands body ih => contradiction
  | call name args start => contradiction

structure View where
  events : List Event
  bands : List RecordBand
  body : SysProg

/-- Read the maximal right-associated boundary without inspecting the guarded body. -/
def read (env : Environment) (offset : Nat) : SysProg → Option View
  | .guard bands body => some ⟨[], bands, body⟩
  | .seq before rest => do
      if prefixCheck env offset before then
        let tail ← read env offset rest
        return ⟨history env offset before ++ tail.events, tail.bands, tail.body⟩
      else none
  | _ => none

/-- Reader-independent boundary composition retains the existing inferred view and source tree. -/
theorem read_execution_of {α : Type*} (leaf : Leaf α)
    (services : ∀ env offset op, SystemGuardValidation.serviceCheck env op.reads op = true →
      ∀ state, leaf env offset op state = .ok [state]) (env : Environment) (offset : Nat)
    (target : SysProg) (view : View) (accepted : read env offset target = some view)
    (calls : Calls α) (state : State α) :
    run leaf calls env offset target state =
      run leaf calls env offset (.guard view.bands view.body) state := by
  induction target generalizing view with
  | guard bands body ih => cases Option.some.inj accepted; rfl
  | seq before rest ib ir =>
    simp only [read] at accepted
    split at accepted
    · rename_i valid
      obtain ⟨tail, found, same⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj same
      rw [SystemGuardOptional.prepend_identity _ calls env offset before rest state
        (prefix_identity_of leaf services env offset before valid calls state)]
      exact ir tail found
    · contradiction
  | skip => contradiction
  | op op => contradiction
  | forRange name lo hi period body ih => contradiction
  | call name args start => contradiction

theorem read_execution {n : Nat} (arena : SystemEncoder.Block n)
    (physical : arena.reg ≠ .patch) (env : Environment) (offset : Nat)
    (target : SysProg) (view : View) (accepted : read env offset target = some view)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset target state =
      run (SystemPhysicalInstrument.leaf arena) calls env offset
        (.guard view.bands view.body) state :=
  read_execution_of _ (fun env offset op valid ↦
    SystemGuardValidation.service_identity arena env op.reads op physical valid offset)
    env offset target view accepted calls state

theorem read_paths (calls : CallLanguages) (env : Environment) (offset : Nat)
    (target : SysProg) (view : View) (accepted : read env offset target = some view)
    (trace : List Event) : paths calls env offset target trace ↔
      ∃ tail, paths calls env offset (.guard view.bands view.body) tail ∧
        trace = view.events ++ tail := by
  induction target generalizing view trace with
  | guard bands body ih => cases Option.some.inj accepted; simp
  | seq before rest ib ir =>
    simp only [read] at accepted
    split at accepted
    · rename_i valid
      obtain ⟨tail, found, same⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj same
      simp only [paths, append, prefix_paths calls env offset before valid, ir tail found]
      constructor
      · rintro ⟨a, b, rfl, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨c, hc, (List.append_assoc _ _ _).symm⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨_, _, rfl, ⟨c, hc, rfl⟩, List.append_assoc _ _ _⟩
    · contradiction
  | skip => contradiction
  | op op => contradiction
  | forRange name lo hi period body ih => contradiction
  | call name args start => contradiction

def traffic (events : List Event) : List Protocol.RecordKey :=
  events.flatMap Event.reads

def finish (timing : SysParams) (events : List Event) : Nat :=
  (events.map (fun event ↦ event.start +
    opHoldNsAt timing event.environment event.instruction.kind)).foldr max 0

def check (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector) (view : View) : Bool :=
  SystemSelectors.check env seam source view.bands &&
    decide ((traffic view.events).Perm (Protocol.recordKeys env view.bands)) &&
    !view.events.isEmpty &&
    view.events.all (fun event ↦
      MachineContract.timed timing event.environment event.instruction) &&
    SystemScheduleFloor.check (finish timing view.events) env offset view.body

theorem source_traffic (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector) (view : View)
    (groups : List (List Protocol.RecordKey))
    (accepted : check timing env offset seam source view = true)
    (resolved : SystemSelectors.expectedGroups env seam source = some groups) :
    (traffic view.events).Perm groups.flatten := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  have linked := SystemSelectors.check_sound env seam source view.bands accepted.1.1.1.1
  rw [resolved] at linked
  rw [Option.some.inj linked]
  simpa [Protocol.recordKeys, List.flatMap_def] using accepted.1.1.1.2

theorem execution {n : Nat} (arena : SystemEncoder.Block n) (physical : arena.reg ≠ .patch)
    (timing : SysParams) (env : Environment) (offset : Nat) (seam : Option RecordBand)
    (source : List SystemSelectors.Selector) (target : SysProg) (view : View)
    (assembled : read env offset target = some view)
    (accepted : check timing env offset seam source view = true)
    (groups : List (List Protocol.RecordKey))
    (resolved : SystemSelectors.expectedGroups env seam source = some groups)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset target state =
      if SystemSelectors.observed state.records groups then
        run (SystemPhysicalInstrument.leaf arena) calls env offset view.body state
      else .ok [state] := by
  rw [read_execution arena physical env offset target view assembled calls state]
  simp only [check, Bool.and_eq_true] at accepted
  exact SystemSelectors.checked_guard env seam source view.bands groups accepted.1.1.1.1
    resolved _ calls offset view.body state

/-- Every body event waits for every selector transfer, including differently timed loop reads. -/
theorem body_fence (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector) (view : View)
    (accepted : check timing env offset seam source view = true) :
    SystemScheduleFloor.check (finish timing view.events) env offset view.body = true := by
  simp only [check, Bool.and_eq_true] at accepted
  exact accepted.2

theorem event_finish_le (timing : SysParams) (events : List Event)
    (event : Event) (member : event ∈ events) :
    event.start + opHoldNsAt timing event.environment event.instruction.kind ≤
      finish timing events := by
  induction events with
  | nil => cases member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.le_max_left _ _
    · exact (ih tail).trans (Nat.le_max_right _ _)

structure Plan (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector) (target : SysProg) where
  view : View
  assembled : read env offset target = some view
  accepted : check timing env offset seam source view = true

/-- Inference produces the checked proof inputs together; failure cannot synthesize a plan. -/
def assemble (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector) (target : SysProg) :
    Option (Plan timing env offset seam source target) :=
  match found : read env offset target with
  | none => none
  | some view =>
    if accepted : check timing env offset seam source view = true then
      some ⟨view, found, accepted⟩
    else none

/-- Reuse the body's one local contract, including its successful outputs and caller invariant. -/
theorem Plan.body_contract {n : Nat} (arena : SystemEncoder.Block n)
    (physical : arena.reg ≠ .patch) {timing : SysParams} {env : Environment} {offset : Nat}
    {seam : Option RecordBand} {source : List SystemSelectors.Selector} {target : SysProg}
    (plan : Plan timing env offset seam source target) (groups : List (List Protocol.RecordKey))
    (resolved : SystemSelectors.expectedGroups env seam source = some groups)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (inv : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ) → Prop)
    (sourceBody : Step (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (proved : StepContract inv sourceBody
      (run (SystemPhysicalInstrument.leaf arena) calls env offset plan.view.body)) :
    StepContract inv (fun state ↦ if SystemSelectors.observed state.records groups then
      sourceBody state else pureStep state)
      (run (SystemPhysicalInstrument.leaf arena) calls env offset target) := by
  intro state valid
  rw [execution arena physical timing env offset seam source target plan.view
    plan.assembled plan.accepted groups resolved]
  dsimp only
  split
  · exact proved state valid
  · exact pureStep_contract inv state valid

/-- The same inferred history is available to the existing exact resource/SSA reification. -/
theorem Plan.paths {timing : SysParams} {env : Environment} {offset : Nat}
    {seam : Option RecordBand} {source : List SystemSelectors.Selector} {target : SysProg}
    (plan : Plan timing env offset seam source target) (calls : CallLanguages)
    (trace : List Event) :
    SystemInstrumentPaths.paths calls env offset target trace ↔
      ∃ tail, SystemInstrumentPaths.paths calls env offset
        (.guard plan.view.bands plan.view.body) tail ∧ trace = plan.view.events ++ tail :=
  read_paths calls env offset target plan.view plan.assembled trace

theorem Plan.body_trace {α : Type*} {timing : SysParams} {env : Environment} {offset : Nat}
    {seam : Option RecordBand} {source : List SystemSelectors.Selector} {target : SysProg}
    (plan : Plan timing env offset seam source target) (original : Leaf α)
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat) (state : State α)
    (outputs : List (State (α × List Event)))
    (success : execute (SystemInstrumentTrace.leaf original) gadgets globals fuel env offset
      plan.view.body (SystemInstrumentTrace.attach [] state) = .ok outputs) :
    ∀ next ∈ outputs, SystemScheduleFloor.After (finish timing plan.view.events) next := by
  apply SystemScheduleFloor.checked_trace _ original gadgets globals fuel env offset plan.view.body
    (body_fence timing env offset seam source plan.view plan.accepted)
    (SystemInstrumentTrace.attach [] state) _ outputs success
  intro event member
  cases member

#verify_clean prefix_identity
#verify_clean prefix_identity_of
#verify_clean read_execution_of
#verify_clean prefix_paths
#verify_clean read_execution
#verify_clean read_paths
#verify_clean source_traffic
#verify_clean execution
#verify_clean body_fence
#verify_clean event_finish_le
#verify_clean assemble
#verify_clean Plan.body_contract
#verify_clean Plan.paths
#verify_clean Plan.body_trace

end FormalRV.Compile.SystemGuardAssembly
