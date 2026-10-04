import FormalRV.QParamSpecSys.Guarded.GuardedHierarchyClock
import FormalRV.QParamSpecSys.Guarded.GuardedRecursiveRegistry

/-! Resolve repeated guarded calls from a complete saved family at an earlier epoch.
Lookup normalizes actual arguments and chooses the exact nonnegative clock difference.
The existing source planner and audit assemble the caller; each matched call retains the
transported recursive receipts rather than requiring a new local proof at each timestamp.
-/
namespace FormalRV.QParamSpecSys.GuardedEpochRegistry

open FormalRV.System.SysProg Materialize GuardedBoundaryAssembly
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {specs : ParametricCallAssembly.Specifications} {fuel : Nat}
  {factories : List VerifiedResources.FactoryFootprint}

abbrev Entry := GuardedRecursiveRegistry.Entry timing gadgets globals specs
  (VerifiedResources.factoryDemand factories) fuel

def moved (saved : Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel)) (delta : Nat) :
    Entry (timing := timing) (gadgets := gadgets) (globals := globals)
      (specs := specs) (factories := factories) (fuel := fuel) :=
  GuardedRecursiveRegistry.Entry.ofFamily (GuardedNamedClock.shift saved.named delta)
    (GuardedHierarchyClock.family saved.named saved.family delta)

theorem moved_key (saved : Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel)) (delta : Nat) :
    (moved saved delta).name = saved.name ∧ (moved saved delta).values = saved.values ∧
      (moved saved delta).start = saved.start + delta := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [moved, GuardedRecursiveRegistry.Entry.ofFamily, GuardedRecursiveRegistry.Entry.start,
    SourceCompletion.start, Nat.add_assoc, Nat.add_comm]

def baseAccepts (saved : Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel))
    (name : String) (args : List Nat) (start : Nat) : Bool :=
  saved.name == name && saved.values == args && decide (saved.start ≤ start)

theorem resolves (saved : Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel))
    (name : String) (args : List Nat) (start : Nat)
    (accepted : baseAccepts saved name args start = true) :
    (moved saved (start - saved.start)).accepts name args start = true := by
  have same := accepted
  simp only [baseAccepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at same
  simp only [GuardedRecursiveRegistry.Entry.accepts, (moved_key saved _).1,
    (moved_key saved _).2.1, (moved_key saved _).2.2, same.1.1, same.1.2,
    Nat.add_sub_of_le same.2, beq_self_eq_true, Bool.and_self]

def lookup (entries : List (Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel)))
    (name : String) (args : List Nat) (start : Nat) :
    Option {entry : Entry (timing := timing) (gadgets := gadgets) (globals := globals)
      (specs := specs) (factories := factories) (fuel := fuel) //
        entry.accepts name args start = true} :=
  match entries with
  | [] => none
  | saved :: rest =>
      if accepted : baseAccepts saved name args start = true then
        some ⟨moved saved (start - saved.start), resolves saved name args start accepted⟩
      else lookup rest name args start

def accepts (entries : List (Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel)))
    (name : String) (args : List Nat) (start : Nat) : Bool :=
  (lookup entries name args start).isSome

def calls (entries : List (Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel))) :
    GuardedBoundarySource.Calls timing (envOf globals) (VerifiedResources.factoryDemand factories)
      (GuardedNamedBoundary.callLanguages gadgets globals fuel) := fun name args start ↦ do
  let hit ← lookup entries name args start
  return by
    rcases hit with ⟨resolved, accepted⟩
    obtain ⟨rfl, rfl, rfl⟩ := GuardedRecursiveRegistry.Entry.accepted accepted
    exact resolved.callee

theorem call_proofs (entries : List (Entry (timing := timing) (gadgets := gadgets)
    (globals := globals) (specs := specs) (factories := factories) (fuel := fuel))) :
    GuardedRegistryPlanning.CallProofs timing gadgets globals specs
      (VerifiedResources.factoryDemand factories) fuel (accepts entries) := by
  intro locals offset name args time closed accepted
  let hit := (lookup entries name (args.map (fun arg ↦ arg.eval (envOf (locals ++ globals))))
    (offset + time.toNs (envOf (locals ++ globals)))).get accepted
  exact hit.val.contract locals offset name args time closed hit.property

structure Result (entries : List (Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel)))
    (locals : Bindings) (offset : Nat) (program : SysProg) where
  plan : GuardedBoundarySource.Plan timing (envOf globals)
    (VerifiedResources.factoryDemand factories)
    (GuardedNamedBoundary.callLanguages gadgets globals fuel) (locals ++ globals) offset program
  checked : SystemInstrumentAudit.check (fun _ _ _ ↦ true) (accepts entries)
    (envOf (locals ++ globals)) offset program = true
  hierarchy : GuardedBoundaryHierarchy.Contract timing gadgets globals specs
    (VerifiedResources.factoryDemand factories) (fuel + 1) locals offset program

def assemble (entries : List (Entry (timing := timing) (gadgets := gadgets) (globals := globals)
    (specs := specs) (factories := factories) (fuel := fuel)))
    (locals : Bindings) (offset : Nat) (program : SysProg) :
    Option (Result entries locals offset program) := do
  let plan ← GuardedBoundarySource.build (calls entries) (locals ++ globals) offset program
  if checked : SystemInstrumentAudit.check (fun _ _ _ ↦ true) (accepts entries)
      (envOf (locals ++ globals)) offset program = true then
    return ⟨plan, checked, GuardedRegistryPlanning.assemble (call_proofs entries) plan checked⟩
  else none

#verify_clean moved
#verify_clean moved_key
#verify_clean resolves
#verify_clean calls
#verify_clean call_proofs
#verify_clean assemble

end FormalRV.QParamSpecSys.GuardedEpochRegistry
