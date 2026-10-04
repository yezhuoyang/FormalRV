import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! A source's potential event history covers every runtime branch. One historical SSA proof
for that history therefore suffices for all outcomes, including nested guards, loops and opaque
calls. The history is a static projection, never an executable resource schedule: incompatible
branches must not be unioned for protocol readiness or lifetime admission. Local gadget proofs
supply potential histories without exposing their implementation to the caller. -/
namespace FormalRV.QParamSpecSys.SystemPotentialSSA

open List
open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false
variable {α : Type*}

abbrev CallInventory := String → List Nat → Nat → List Event

def inventory (calls : CallInventory) (env : Environment) (offset : Nat) : SysProg → List Event
  | .skip => []
  | .op op => [⟨env, offset, op⟩]
  | .seq a b => inventory calls env offset a ++ inventory calls env offset b
  | .guard _ body => inventory calls env offset body
  | .forRange name lo hi period body =>
      (List.range (hi.eval env - lo.eval env)).flatMap (fun j ↦
        inventory calls (bind env name (lo.eval env + j)) (offset + j * period.toNs env) body)
  | .call name args start => calls name (args.map (fun arg ↦ arg.eval env))
      (offset + start.toNs env)

theorem trips_sublist (allowed : Nat → Language) (full : Nat → List Event)
    (indices : List Nat) (children : ∀ i ∈ indices, ∀ events, allowed i events → events <+ full i)
    (events : List Event) (permitted : trips allowed indices events) :
    events <+ indices.flatMap full := by
  induction indices generalizing events with
  | nil => subst events; exact List.Sublist.refl _
  | cons i rest ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := permitted
    exact (children i (by simp) a ha).append
      (ih (fun j member ↦ children j (by simp [member])) b hb)

/-- The proof follows the source tree once; no list of Boolean branch assignments is built. -/
theorem paths_sublist (allowed : CallLanguages) (calls : CallInventory)
    (children : ∀ name args start events, allowed name args start events →
      events <+ calls name args start)
    (env : Environment) (offset : Nat) (program : SysProg) (events : List Event)
    (permitted : paths allowed env offset program events) :
    events <+ inventory calls env offset program := by
  induction program generalizing env offset events with
  | skip => subst events; exact List.Sublist.refl _
  | op op => subst events; exact List.Sublist.refl _
  | seq a b ia ib =>
    obtain ⟨a, b, ha, hb, rfl⟩ := permitted
    exact (ia env offset a ha).append (ib env offset b hb)
  | guard bands body ih =>
    rcases permitted with rfl | taken
    · exact List.nil_sublist _
    · exact ih env offset events taken
  | forRange name lo hi period body ih =>
    exact trips_sublist _ _ _ (fun j _ ↦ ih _ _) events permitted
  | call name args start => exact children name _ _ events permitted

theorem reifies_flatMap {ι : Type} (items : List ι) (events : ι → List Event)
    (ops : ι → List SysOp) (children : ∀ i ∈ items, Reifies (events i) (ops i)) :
    Reifies (items.flatMap events) (items.flatMap ops) := by
  induction items with
  | nil => exact .nil
  | cons i rest ih =>
    exact reifies_append (children i (by simp))
      (ih (fun j member ↦ children j (by simp [member])))

/-- Exact scalar closure and every operation field survive selecting a runtime subtrace. -/
theorem reifies_sublist {full events : List Event} {raw : List SysOp}
    (reified : Reifies full raw) (chosen : events <+ full) :
    ∃ ops, Reifies events ops ∧ ops <+ raw := by
  induction reified generalizing events with
  | nil =>
    have empty := List.sublist_nil.mp chosen
    subst events
    exact ⟨[], .nil, .refl _⟩
  | @cons bindings offset op full raw closed rest ih =>
    cases chosen with
    | cons _ tail =>
      obtain ⟨ops, reified, sub⟩ := ih tail
      exact ⟨ops, reified, .cons _ sub⟩
    | cons₂ _ tail =>
      obtain ⟨ops, reified, sub⟩ := ih tail
      exact ⟨_, .cons closed reified, .cons₂ _ sub⟩

theorem subtrace_checked (env : Environment) {ops raw : List SysOp}
    (chosen : ops <+ raw) (accepted : WholeTraceSSA.check env raw = true) :
    WholeTraceSSA.check env ops = true := by
  apply WholeTraceSSA.complete
  apply List.Nodup.sublist _ (WholeTraceSSA.checked accepted)
  exact ((chosen.flatMap (fun op ↦ Lifetimes.allocationKeys env op ++
    Lifetimes.workspaceKeys env op)).map WholeTraceSSA.quantum).append
    ((chosen.flatMap (fun op ↦ Protocol.recordKeys env op.writes)).map WholeTraceSSA.classical)

/-- Any existing compositional/cursor proof of the potential history can discharge acceptance. -/
theorem paths_checked (allowed : CallLanguages) (calls : CallInventory)
    (children : ∀ name args start events, allowed name args start events →
      events <+ calls name args start)
    (env later : Environment) (offset : Nat) (program : SysProg) (raw : List SysOp)
    (reified : Reifies (inventory calls env offset program) raw)
    (accepted : WholeTraceSSA.check later raw = true)
    (events : List Event) (permitted : paths allowed env offset program events) :
    ∃ ops, Reifies events ops ∧ ops <+ raw ∧ WholeTraceSSA.check later ops = true := by
  obtain ⟨ops, image, subset⟩ := reifies_sublist reified
    (paths_sublist allowed calls children env offset program events permitted)
  exact ⟨ops, image, subset, subtrace_checked later subset accepted⟩

/-- An actual successful execution has no repeated allocation, workspace or record identity.
Only the newly produced history is checked; caller history is retained by the trace semantics. -/
theorem actual_checked (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (allowed : CallLanguages) (calls : CallInventory)
    (contracts : ∀ name args start, Produces (allowed name args start)
      (SystemInstrumentConservation.dispatch (leaf original) gadgets globals fuel name args start))
    (children : ∀ name args start events, allowed name args start events →
      events <+ calls name args start)
    (env later : Environment) (offset : Nat) (program : SysProg) (raw : List SysOp)
    (reified : Reifies (inventory calls env offset program) raw)
    (accepted : WholeTraceSSA.check later raw = true)
    (state : State (α × List Event)) (outputs : List (State (α × List Event)))
    (success : execute (leaf original) gadgets globals fuel env offset program state = .ok outputs)
    (next : State (α × List Event)) (member : next ∈ outputs) :
    ∃ events ops, next.quantum.2 = state.quantum.2 ++ events ∧ Reifies events ops ∧
      ops <+ raw ∧ WholeTraceSSA.check later ops = true ∧
      (WholeTraceSSA.allocations later ops).Nodup ∧ (ProtocolSSA.writes later ops).Nodup := by
  obtain ⟨events, permitted, history⟩ := execute_produces original gadgets globals fuel allowed
    contracts env offset program state outputs success next member
  obtain ⟨ops, image, subset, checked⟩ := paths_checked allowed calls children env later offset
    program raw reified accepted events permitted
  exact ⟨events, ops, history, image, subset, checked,
    WholeTraceSSA.all_allocations_unique checked, WholeTraceSSA.all_records_unique checked⟩

theorem run_covers (original : Leaf α) (calls : Calls (α × List Event)) (full : CallInventory)
    (contracts : ∀ name args start,
      Produces (fun events ↦ events <+ full name args start) (calls name args start))
    (env : Environment) (offset : Nat) (program : SysProg) :
    Produces (fun events ↦ events <+ inventory full env offset program)
      (run (leaf original) calls env offset program) := by
  apply produces_mono (run_produces original calls _ contracts env offset program)
  exact paths_sublist _ full (fun _ _ _ _ h ↦ h) env offset program

/-- Automatic call-table assembly uses the executor's lexical scope and call fuel.
Failed calls contribute no possible successful trace; they do not become successful no-ops. -/
def executionInventory (gadgets : List SysGadget) (globals : Materialize.Bindings) :
    Nat → Environment → Nat → SysProg → List Event
  | 0, env, offset, program => inventory (fun _ _ _ ↦ []) env offset program
  | fuel + 1, env, offset, program =>
      inventory (fun name args start ↦
        match gadgets.find? (fun gadget ↦ gadget.name == name) with
        | none => []
        | some gadget =>
          if args.length = gadget.formals.length then
            executionInventory gadgets globals fuel
              (Materialize.envOf (gadget.formals.zip args ++ globals)) start gadget.body
          else []) env offset program

/-- No caller-supplied call-language or child-expansion hypotheses remain in this theorem. -/
theorem execution_covers (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) :
    Produces (fun events ↦ events <+ executionInventory gadgets globals fuel env offset program)
      (execute (leaf original) gadgets globals fuel env offset program) := by
  induction fuel generalizing env offset program with
  | zero =>
    apply run_covers
    intro name args start state outputs success
    cases success
  | succ fuel ih =>
    apply run_covers
    intro name args start
    cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
    | none =>
      intro state outputs success
      cases success
    | some gadget =>
      by_cases arity : args.length = gadget.formals.length
      · simpa only [found, if_pos arity] using ih
          (Materialize.envOf (gadget.formals.zip args ++ globals)) start gadget.body
      · intro state outputs success
        simp only [if_neg arity] at success
        cases success

/-- One certificate for the potential history implies SSA for every actual execution outcome. -/
theorem execution_checked (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env later : Environment) (offset : Nat)
    (program : SysProg) (raw : List SysOp)
    (reified : Reifies (executionInventory gadgets globals fuel env offset program) raw)
    (accepted : WholeTraceSSA.check later raw = true)
    (state : State (α × List Event)) (outputs : List (State (α × List Event)))
    (success : execute (leaf original) gadgets globals fuel env offset program state = .ok outputs)
    (next : State (α × List Event)) (member : next ∈ outputs) :
    ∃ events ops, next.quantum.2 = state.quantum.2 ++ events ∧ Reifies events ops ∧
      ops <+ raw ∧ WholeTraceSSA.check later ops = true ∧
      (WholeTraceSSA.allocations later ops).Nodup ∧ (ProtocolSSA.writes later ops).Nodup := by
  obtain ⟨events, subset, history⟩ := execution_covers original gadgets globals fuel env offset
    program state outputs success next member
  obtain ⟨ops, image, sub⟩ := reifies_sublist reified subset
  have checked := subtrace_checked later sub accepted
  exact ⟨events, ops, history, image, sub, checked,
    WholeTraceSSA.all_allocations_unique checked, WholeTraceSSA.all_records_unique checked⟩

#verify_clean trips_sublist
#verify_clean paths_sublist
#verify_clean reifies_flatMap
#verify_clean reifies_sublist
#verify_clean subtrace_checked
#verify_clean paths_checked
#verify_clean actual_checked
#verify_clean run_covers
#verify_clean execution_covers
#verify_clean execution_checked

end FormalRV.QParamSpecSys.SystemPotentialSSA
