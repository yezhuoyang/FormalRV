import FormalRV.QParamSpecSys.Guarded.GuardedNamedTransport
import FormalRV.QParamSpecSys.Guarded.GuardedRegistryPlanning

/-! Register complete recursive gadget families by name, evaluated arguments and start time.
Machine timing, source gadgets, global bindings and specifications are fixed type indices.
Matching calls reuse the saved interface and descendant proofs through lexical rebinding;
source assembly never traverses the registered callee body or reruns its resource checker.
-/
namespace FormalRV.QParamSpecSys.GuardedRecursiveRegistry
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
set_option autoImplicit false

structure Entry (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : ParametricCallAssembly.Specifications) (extra : MachineContract.Axis → SysOp → Nat)
    (fuel : Nat) where
  locals : Bindings
  offset : Nat
  name : String
  args : List IdxExpr
  time : Time
  named : GuardedNamedInterface.Certificate gadgets globals locals specs fuel offset name args time
  family : GuardedNamedTransport.Family (timing := timing) (extra := extra) named

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {specs : ParametricCallAssembly.Specifications} {extra : MachineContract.Axis → SysOp → Nat}
  {fuel : Nat}

def Entry.ofFamily {locals : Bindings} {offset : Nat} {name : String}
    {args : List IdxExpr} {time : Time}
    (named : GuardedNamedInterface.Certificate gadgets globals locals specs fuel offset
      name args time)
    (family : GuardedNamedTransport.Family (timing := timing) (extra := extra) named) :
    Entry timing gadgets globals specs extra fuel :=
  ⟨locals, offset, name, args, time, named, family⟩

def Entry.values (entry : Entry timing gadgets globals specs extra fuel) : List Nat :=
  GuardedNamedTransport.values globals entry.locals entry.args

def Entry.start (entry : Entry timing gadgets globals specs extra fuel) : Nat :=
  SourceCompletion.start globals entry.locals entry.offset entry.time

def Entry.accepts (entry : Entry timing gadgets globals specs extra fuel)
    (name : String) (args : List Nat) (start : Nat) : Bool :=
  entry.name == name && entry.values == args && entry.start == start

theorem Entry.accepted {entry : Entry timing gadgets globals specs extra fuel}
    {name : String} {args : List Nat} {start : Nat}
    (accepted : entry.accepts name args start = true) :
    entry.name = name ∧ entry.values = args ∧ entry.start = start := by
  simpa only [Entry.accepts, Bool.and_eq_true, beq_iff_eq, and_assoc] using accepted

def Entry.callee (entry : Entry timing gadgets globals specs extra fuel) :
    Callee timing (envOf globals) extra
      (GuardedNamedBoundary.callLanguages gadgets globals fuel entry.name entry.values
        entry.start) :=
  GuardedNamedBoundary.named_call entry.named (fun trace allowed ↦ by
    obtain ⟨protocol, implementation, returned, children, source, receipt⟩ :=
      entry.family trace allowed
    exact ⟨protocol, implementation, returned⟩)

theorem Entry.contract (entry : Entry timing gadgets globals specs extra fuel)
    (locals : Bindings) (offset : Nat) (name : String) (args : List IdxExpr) (time : Time)
    (closed : (time.value :: args).all (exprClosed (locals ++ globals)) = true)
    (accepted : entry.accepts name (GuardedNamedTransport.values globals locals args)
      (SourceCompletion.start globals locals offset time) = true) :
    GuardedBoundaryHierarchy.Contract timing gadgets globals specs extra (fuel + 1)
      locals offset (.call name args time) := by
  obtain ⟨rfl, values, start⟩ := Entry.accepted accepted
  exact GuardedNamedTransport.caller_contract entry.named closed values.symm start.symm entry.family

def lookup (entries : List (Entry timing gadgets globals specs extra fuel))
    (name : String) (args : List Nat) (start : Nat) :
    Option {entry : Entry timing gadgets globals specs extra fuel //
      entry.accepts name args start = true} :=
  match entries with
  | [] => none
  | entry :: rest =>
      if accepted : entry.accepts name args start = true then some ⟨entry, accepted⟩
      else lookup rest name args start

def accepts (entries : List (Entry timing gadgets globals specs extra fuel))
    (name : String) (args : List Nat) (start : Nat) : Bool :=
  (lookup entries name args start).isSome

def calls (entries : List (Entry timing gadgets globals specs extra fuel)) :
    GuardedBoundarySource.Calls timing (envOf globals) extra
      (GuardedNamedBoundary.callLanguages gadgets globals fuel) := fun name args start ↦ do
  let hit ← lookup entries name args start
  return by
    rcases hit with ⟨entry, accepted⟩
    obtain ⟨rfl, rfl, rfl⟩ := Entry.accepted accepted
    exact entry.callee

theorem call_proofs (entries : List (Entry timing gadgets globals specs extra fuel)) :
    GuardedRegistryPlanning.CallProofs timing gadgets globals specs extra fuel
      (accepts entries) := by
  intro locals offset name args time closed accepted
  let hit := (lookup entries name (args.map (fun arg ↦ arg.eval (envOf (locals ++ globals))))
    (offset + time.toNs (envOf (locals ++ globals)))).get accepted
  exact hit.val.contract locals offset name args time closed hit.property

theorem registered (entry : Entry timing gadgets globals specs extra fuel) :
    accepts [entry] entry.name entry.values entry.start = true := by
  simp [accepts, lookup, Entry.accepts]

theorem empty_refused (name : String) (args : List Nat) (start : Nat) :
    accepts (timing := timing) (gadgets := gadgets) (globals := globals) (specs := specs)
      (extra := extra) (fuel := fuel) [] name args start = false := rfl

structure Result (entries : List (Entry timing gadgets globals specs extra fuel))
    (locals : Bindings) (offset : Nat) (program : SysProg) where
  plan : GuardedBoundarySource.Plan timing (envOf globals) extra
    (GuardedNamedBoundary.callLanguages gadgets globals fuel) (locals ++ globals) offset program
  checked : SystemInstrumentAudit.check (fun _ _ _ ↦ true) (accepts entries)
    (envOf (locals ++ globals)) offset program = true
  hierarchy : GuardedBoundaryHierarchy.Contract timing gadgets globals specs extra (fuel + 1)
    locals offset program

/-- Only registered call sites need proofs. Guards are audited conservatively and primitive
closure is supplied by the existing planner; neither pass enters a registered call body. -/
def assemble (entries : List (Entry timing gadgets globals specs extra fuel))
    (locals : Bindings) (offset : Nat) (program : SysProg) :
    Option (Result entries locals offset program) := do
  let plan ← GuardedBoundarySource.build (calls entries) (locals ++ globals) offset program
  if checked : SystemInstrumentAudit.check (fun _ _ _ ↦ true) (accepts entries)
      (envOf (locals ++ globals)) offset program = true then
    return ⟨plan, checked, GuardedRegistryPlanning.assemble (call_proofs entries) plan checked⟩
  else none

#verify_clean Entry.ofFamily
#verify_clean Entry.callee
#verify_clean Entry.contract
#verify_clean calls
#verify_clean call_proofs
#verify_clean registered
#verify_clean empty_refused
#verify_clean assemble
end FormalRV.QParamSpecSys.GuardedRecursiveRegistry
