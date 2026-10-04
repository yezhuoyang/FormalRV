import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.Materialize.MaterializeDeterminism

/-! Construct a nested plan from the actual source, retaining call boundaries and loop trips.

This is a proof-producing traversal: every primitive erasure carries Materialize.Expands. It uses
the canonical argument substitution and time conversion. It does not take an expanded trace or
intermediate global execution as input. Physical/protocol execution of the resulting mixed events
is a separate obligation; erasure alone never establishes ownership or quantum correctness.
-/
namespace FormalRV.QParamSpecSys.MixedSourcePlan
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceCompletion
set_option autoImplicit false

inductive Tree where
  | empty
  | primitive (op : SysOp)
  | sequence (left right : Tree)
  | invoke (name : String) (start finish : Nat) (body : Tree)

def Tree.ops : Tree → List SysOp
  | .empty => []
  | .primitive op => [op]
  | .sequence left right => left.ops ++ right.ops
  | .invoke _ _ _ body => body.ops

mutual
  /-- Source correspondence retains the exact call name, entry, return, and every loop trip. -/
  inductive Layout (gadgets : List SysGadget) (globals : Bindings) :
      Bindings → List String → Nat → SysProg → Tree → Prop
    | skip {locals active offset} : Layout gadgets globals locals active offset .skip .empty
    | op {locals active offset op} (closed : opClosed (locals ++ globals) op = true) :
      Layout gadgets globals locals active offset (.op op)
        (.primitive (instantiateOp (locals ++ globals) offset op))
    | seq {locals active offset a b left right}
        (first : Layout gadgets globals locals active offset a left)
        (second : Layout gadgets globals locals active offset b right) :
      Layout gadgets globals locals active offset (.seq a b) (.sequence left right)
    | loop {locals active offset binder lo hi period body tree}
        (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
          exprClosed (locals ++ globals) period.value) = true)
        (trips : Trips gadgets globals locals active offset binder
          (lo.eval (envOf (locals ++ globals))) (period.toNs (envOf (locals ++ globals))) body
          (List.range (hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals))))
          tree) :
      Layout gadgets globals locals active offset (.forRange binder lo hi period body) tree
    | call {locals active offset name args time gadget tree}
        (fresh : active.contains name = false)
        (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
        (closed : (args.length == gadget.formals.length && args.all (exprClosed (locals ++ globals))
          && exprClosed (locals ++ globals) time.value) = true)
        (spanClosed : exprClosed (arguments globals locals gadget args ++ globals)
          gadget.span.value = true)
        (body : Layout gadgets globals (arguments globals locals gadget args) (name :: active)
          (start globals locals offset time) gadget.body tree) :
      Layout gadgets globals locals active offset (.call name args time)
        (.invoke name (start globals locals offset time)
          (start globals locals offset time + span globals locals gadget args) tree)

  inductive Trips (gadgets : List SysGadget) (globals : Bindings) :
      Bindings → List String → Nat → String → Nat → Nat → SysProg → List Nat → Tree → Prop
    | nil {locals active offset binder first step body} :
      Trips gadgets globals locals active offset binder first step body [] .empty
    | cons {locals active offset binder first step body j js head tail}
        (trip : Layout gadgets globals ((binder, first + j) :: locals) active
          (offset + j * step) body head)
        (rest : Trips gadgets globals locals active offset binder first step body js tail) :
      Trips gadgets globals locals active offset binder first step body (j :: js) (.sequence head tail)
end

theorem layout_erase {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg} {tree : Tree}
    (layout : Layout gadgets globals locals active offset program tree) :
    Materialize.Expands gadgets globals locals active offset program tree.ops := by
  induction layout using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices tree _ ↦
        Materialize.Trips gadgets globals locals active offset binder first step body indices
          tree.ops) with
  | skip => exact .skip
  | op closed => exact .op closed
  | seq _ _ left right => exact .seq left right
  | loop closed _ trips => exact .loop closed trips
  | call fresh found closed _ _ body => exact .call fresh found closed body
  | nil => exact .nil
  | cons _ _ head tail => exact .cons head tail

structure Block (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (program : SysProg) where
  tree : Tree
  layout : Layout gadgets globals locals active offset program tree

def Block.source {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg}
    (block : Block gadgets globals locals active offset program) :
    Expands gadgets globals locals active offset program block.tree.ops := layout_erase block.layout

private structure TripBlock (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (binder : String) (first step : Nat)
    (body : SysProg) (indices : List Nat) where
  tree : Tree
  source : Trips gadgets globals locals active offset binder first step body indices tree

private def collectPlans {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {binder : String} {first step : Nat} {body : SysProg}
    (get : (j : Nat) → Option (Block gadgets globals ((binder, first + j) :: locals) active
      (offset + j * step) body)) : (indices : List Nat) →
      Option (TripBlock gadgets globals locals active offset binder first step body indices)
  | [] => some ⟨.empty, .nil⟩
  | j :: js => do
    let head ← get j
    let tail ← collectPlans get js
    return ⟨.sequence head.tree tail.tree, .cons head.layout tail.source⟩

/-- Finite scalar witnesses only; unsupported guards, recursion, or open parameters are refused. -/
def build (gadgets : List SysGadget) (globals : Bindings) : (fuel : Nat) →
    (locals : Bindings) → (active : List String) → (offset : Nat) → (program : SysProg) →
      Option (Block gadgets globals locals active offset program)
  | 0, _, _, _, _ => none
  | fuel + 1, locals, active, offset, program => do
    let bindings := locals ++ globals
    match program with
    | .skip => return ⟨.empty, .skip⟩
    | .guard _ _ => none
    | .op op =>
      if closed : opClosed bindings op then
        return ⟨.primitive (instantiateOp bindings offset op), .op closed⟩
      else none
    | .seq a b =>
      let left ← build gadgets globals fuel locals active offset a
      let right ← build gadgets globals fuel locals active offset b
      return ⟨.sequence left.tree right.tree, .seq left.layout right.layout⟩
    | .forRange binder lo hi period body =>
      if closed : (exprClosed bindings lo && exprClosed bindings hi &&
          exprClosed bindings period.value) = true then
        let trips ← collectPlans (fun j ↦ build gadgets globals fuel
          ((binder, lo.eval (envOf bindings) + j) :: locals) active
          (offset + j * period.toNs (envOf bindings)) body)
          (List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings)))
        return ⟨trips.tree, .loop closed trips.source⟩
      else none
    | .call name args time =>
      if fresh : active.contains name = false then
        match found : gadgets.find? (fun g ↦ g.name == name) with
        | none => none
        | some gadget =>
          if closed : (args.length == gadget.formals.length &&
              args.all (exprClosed bindings) && exprClosed bindings time.value) = true then
            let localArgs := arguments globals locals gadget args
            if spanClosed : exprClosed (localArgs ++ globals) gadget.span.value = true then do
              let begin := start globals locals offset time
              let child ← build gadgets globals fuel localArgs (name :: active) begin gadget.body
              return ⟨.invoke name begin (begin + span globals locals gadget args) child.tree,
                .call fresh found closed spanClosed child.layout⟩
            else none
          else none
      else none

abbrev Scope := List Bool

inductive Event where
  | primitive (op : SysOp)
  | enter (scope : Scope) (name : String) (start finish : Nat)
  | leave (scope : Scope) (name : String) (start finish : Nat)

def Tree.eventsAt : Tree → Scope → List Event
  | .empty, _ => []
  | .primitive op, _ => [.primitive op]
  | .sequence left right, path => left.eventsAt (path ++ [false]) ++
      right.eventsAt (path ++ [true])
  | .invoke name start finish body, path =>
    [.enter path name start finish] ++ body.eventsAt (path ++ [false]) ++
      [.leave path name start finish]

def Tree.events (tree : Tree) : List Event := tree.eventsAt []

def Event.op : Event → Option SysOp
  | .primitive op => some op
  | .enter _ _ _ _ | .leave _ _ _ _ => none

def Event.time (env : String → Nat) : Event → Nat
  | .primitive op => op.startAt.toNs env
  | .enter _ _ start _ => start
  | .leave _ _ _ finish => finish

theorem eventsAt_erase (tree : Tree) (path : Scope) :
    (tree.eventsAt path).filterMap Event.op = tree.ops := by
  induction tree generalizing path with
  | empty => rfl
  | primitive op => rfl
  | sequence left right il ir =>
    simp only [Tree.eventsAt, List.filterMap_append, il, ir, Tree.ops]
  | invoke name start finish body ih =>
    simp only [Tree.eventsAt, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, Event.op, List.nil_append, List.append_nil]
    exact ih _

theorem events_erase (tree : Tree) : tree.events.filterMap Event.op = tree.ops :=
  eventsAt_erase tree []

/-- Rank is local to the immediate owning call. Its last internal event must precede its return;
then the whole completed call precedes unrelated caller reuse at that same timestamp. -/
def order (env : String → Nat) (a b : Nat × Event) : Prop :=
  a.2.time env < b.2.time env ∨ a.2.time env = b.2.time env ∧ a.1 ≤ b.1

instance (env : String → Nat) : DecidableRel (order env) := fun _ _ ↦ inferInstanceAs
  (Decidable (_ < _ ∨ _ = _ ∧ _ ≤ _))

def Tree.scheduleAt (env : String → Nat) : Tree → Scope → List (Nat × Event)
  | .empty, _ => []
  | .primitive op, _ => [(1, .primitive op)]
  | .sequence left right, path =>
    StableSort.byTimeRank (fun entry ↦ entry.2.time env) Prod.fst
      (left.scheduleAt env (path ++ [false]) ++ right.scheduleAt env (path ++ [true]))
  | .invoke name start finish body, path =>
    let events := [.enter path name start finish] ++
      (body.scheduleAt env (path ++ [false])).map Prod.snd ++ [.leave path name start finish]
    events.map fun event ↦ (if start < finish ∧ event.time env = finish then 0 else 1, event)

def Tree.schedule (tree : Tree) (env : String → Nat) : List Event :=
  (tree.scheduleAt env []).map Prod.snd

theorem scheduleAt_perm (env : String → Nat) (tree : Tree) (path : Scope) :
    ((tree.scheduleAt env path).map Prod.snd).Perm (tree.eventsAt path) := by
  induction tree generalizing path with
  | empty => exact List.Perm.refl _
  | primitive op => exact List.Perm.refl _
  | sequence left right il ir =>
    simp only [Tree.scheduleAt, StableSort.byTimeRank_eq]
    exact ((List.perm_insertionSort _ _).map Prod.snd).trans
      (by simpa only [List.map_append] using (il (path ++ [false])).append (ir (path ++ [true])))
  | invoke name start finish body ih =>
    simpa [Tree.scheduleAt, Tree.eventsAt, Function.comp_def]
      using ((ih (path ++ [false])).append_left [Event.enter path name start finish]).append_right
        [Event.leave path name start finish]

theorem schedule_perm (env : String → Nat) (tree : Tree) :
    (tree.schedule env).Perm tree.events := scheduleAt_perm env tree []

/-- The constructed event plan erases to exactly the declarative source expansion. -/
theorem source_events {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {program : SysProg}
    (block : Block gadgets globals locals active offset program) :
    Expands gadgets globals locals active offset program (block.tree.events.filterMap Event.op) :=
  events_erase block.tree ▸ block.source

/-- Reordering events cannot delete, invent, or duplicate any physical instruction occurrence. -/
theorem reordered_ops {tree : Tree} {events : List Event}
    (permutation : events.Perm tree.events) :
    (events.filterMap Event.op).Perm tree.ops := by
  simpa only [events_erase] using permutation.filterMap Event.op

theorem call_boundaries (name : String) (start finish : Nat) (body : Tree) (path : Scope) :
    (Tree.invoke name start finish body).eventsAt path =
      Event.enter path name start finish ::
        (body.eventsAt (path ++ [false]) ++ [Event.leave path name start finish]) := rfl

/-- Plans built independently from the same source agree with its admitted service certificate. -/
theorem matches_admission {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : MachineContract.Supply}
    {file : FormalRV.QParamSys.Parser.SysFile}
    (admitted : SourceServices.Certificate timing extra fields supply file)
    (plan : Block file.gadgets file.witness [] [] 0 file.body) :
    plan.tree.ops = admitted.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  expands_unique plan.source admitted.source

#verify_clean build
#verify_clean layout_erase
#verify_clean eventsAt_erase
#verify_clean events_erase
#verify_clean source_events
#verify_clean reordered_ops
#verify_clean scheduleAt_perm
#verify_clean schedule_perm
#verify_clean call_boundaries
#verify_clean matches_admission
end FormalRV.QParamSpecSys.MixedSourcePlan
