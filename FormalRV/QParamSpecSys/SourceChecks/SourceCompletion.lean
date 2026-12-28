import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec

/-!
# Completion of the concrete source schedule

This module checks completion of the concrete source schedule, including call returns, even for
empty callees: `Event` is the source event relation, `check` with `check_sound` decides completion,
and `Certificate.all_events_finish` is the certificate's guarantee. The event relation keeps source
call boundaries that disappear from the primitive operation list; bindings and physical operation
instantiation use `Materialize`'s definitions. This supplements canonical primitive admission; it is
not a schedule-independent lower bound.
-/
namespace FormalRV.QParamSpecSys.SourceCompletion
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open FormalRV.QParamSys.Parser

def arguments (globals locals : Bindings) (gadget : SysGadget) (args : List IdxExpr) : Bindings :=
  gadget.formals.zip (args.map (IdxExpr.eval (envOf (locals ++ globals))))

def start (globals locals : Bindings) (offset : Nat) (time : Time) : Nat :=
  offset + time.toNs (envOf (locals ++ globals))

def span (globals locals : Bindings) (gadget : SysGadget) (args : List IdxExpr) : Nat :=
  gadget.span.toNs (envOf (arguments globals locals gadget args ++ globals))

def opEnd (timing : SysParams) (globals locals : Bindings) (offset : Nat) (op : SysOp) : Nat :=
  let actual := instantiateOp (locals ++ globals) offset op
  actual.startAt.toNs (envOf globals) + opHoldNsAt timing (envOf globals) actual.kind

/-- Every completion event in the source, including nested and zero-instruction calls. -/
inductive Event (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings) :
    Bindings → Nat → SysProg → Nat → Prop where
  | op {locals offset op} :
      Event timing gadgets globals locals offset (.op op) (opEnd timing globals locals offset op)
  | left {locals offset a b finish}
      (event : Event timing gadgets globals locals offset a finish) :
      Event timing gadgets globals locals offset (.seq a b) finish
  | right {locals offset a b finish}
      (event : Event timing gadgets globals locals offset b finish) :
      Event timing gadgets globals locals offset (.seq a b) finish
  | loop {locals offset binder lo hi period body j finish}
      (member : j ∈ List.range (hi.eval (envOf (locals ++ globals)) -
        lo.eval (envOf (locals ++ globals))))
      (event : Event timing gadgets globals
        ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals)
        (offset + j * period.toNs (envOf (locals ++ globals))) body finish) :
      Event timing gadgets globals locals offset (.forRange binder lo hi period body) finish
  | callReturn {locals offset name args time gadget}
      (found : gadgets.find? (fun g ↦ g.name == name) = some gadget) :
      Event timing gadgets globals locals offset (.call name args time)
        (start globals locals offset time + span globals locals gadget args)
  | callBody {locals offset name args time gadget finish}
      (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (event : Event timing gadgets globals (arguments globals locals gadget args)
        (start globals locals offset time) gadget.body finish) :
      Event timing gadgets globals locals offset (.call name args time) finish

/-- Check all loop trips and every source call against its own span and the enclosing deadline. -/
def check (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) : Nat → Bindings → List String → Nat → SysProg → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, locals, active, offset, program, deadline =>
      let bindings := locals ++ globals
      match program with
      | .skip => true
      | .op op => opClosed bindings op && decide (opEnd timing globals locals offset op ≤ deadline)
      | .seq a b => check timing gadgets globals fields fuel locals active offset a deadline &&
          check timing gadgets globals fields fuel locals active offset b deadline
      | .guard _ _ => false
      | .forRange binder lo hi period body =>
          exprClosed bindings lo && exprClosed bindings hi && exprClosed bindings period.value &&
          (List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings))).all (fun j ↦
            check timing gadgets globals fields fuel
              ((binder, lo.eval (envOf bindings) + j) :: locals)
              active (offset + j * period.toNs (envOf bindings)) body deadline)
      | .call name args time =>
          if active.contains name then false else
          match gadgets.find? (fun g ↦ g.name == name),
              AuthoredResourceSpec.readBudget fields (name ++ "_") with
          | some gadget, some budget =>
              let localArgs := arguments globals locals gadget args
              let begin := start globals locals offset time
              let duration := span globals locals gadget args
              let finish := begin + duration
              args.length == gadget.formals.length && args.all (exprClosed bindings) &&
                exprClosed bindings time.value &&
                exprClosed (localArgs ++ globals) gadget.span.value &&
                decide (finish ≤ deadline ∧ duration ≤ budget.runtimeNs) &&
                check timing gadgets globals fields fuel localArgs (name :: active) begin
                  gadget.body finish
          | _, _ => false

theorem check_sound {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {fuel : Nat} {locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg} {deadline : Nat}
    (accepted : check timing gadgets globals fields fuel locals active offset program deadline =
      true)
    {finish : Nat} (event : Event timing gadgets globals locals offset program finish) :
    finish ≤ deadline := by
  induction fuel generalizing locals active offset program deadline finish with
  | zero => simp [check] at accepted
  | succ fuel ih =>
      cases program with
      | skip => cases event
      | op op =>
          cases event
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
          exact accepted.2
      | guard records body => simp [check] at accepted
      | seq a b =>
          simp only [check, Bool.and_eq_true] at accepted
          cases event with
          | left event => exact ih accepted.1 event
          | right event => exact ih accepted.2 event
      | forRange binder lo hi period body =>
          simp only [check, Bool.and_eq_true, List.all_eq_true] at accepted
          cases event with
          | loop member event => exact ih (accepted.2 _ member) event
      | call name args time =>
          simp only [check] at accepted
          split at accepted
          · contradiction
          · split at accepted
            next gadget budget found budgetFound =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
              have limits := accepted.1.2
              cases event with
              | callReturn actualFound =>
                  have same := Option.some.inj (found.symm.trans actualFound)
                  subst_vars
                  exact limits.1
              | callBody actualFound event =>
                  have same := Option.some.inj (found.symm.trans actualFound)
                  subst_vars
                  exact (ih accepted.2 event).trans limits.1
            next => contradiction

/-- A source-bound companion to the existing primitive resource certificate. -/
structure Certificate (timing : SysParams) (fields : List (String × Nat))
    (file : SysFile) (deadline : Nat) where
  fuel : Nat
  accepted : check timing file.gadgets file.witness fields fuel [] [] 0 file.body deadline = true

theorem Certificate.all_events_finish {timing : SysParams} {fields : List (String × Nat)}
    {file : SysFile} {deadline : Nat} (certificate : Certificate timing fields file deadline)
    {finish : Nat} (event : Event timing file.gadgets file.witness [] 0 file.body finish) :
    finish ≤ deadline := check_sound certificate.accepted event

#verify_clean check_sound
#verify_clean Certificate.all_events_finish
end FormalRV.QParamSpecSys.SourceCompletion
