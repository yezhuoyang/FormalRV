import FormalRV.QParamSpecSys.Certificate.ParametricResourceSpec
import FormalRV.QParamSpecSys.CallExecution.CallPlanAssembly
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups

/-!
# Per-invocation resource clauses at opaque call boundaries

This module evaluates per-invocation resource clauses at opaque call boundaries (`Specifications`,
`namedExpressions`, `callFields`, `resourceClosed`, `itemOfProof`). Source expansion, service
reservations, local storage and memory contracts, and mixed ordering use the canonical definitions;
only the named-field environment changes at a call. Child contracts stay inside their parent's local
proof, and callers keep one complete reservation and memory item. A `Block` (`Block.seq`,
`Block.events`) assembles a program, with `Layout.expands`, `Layout.items_exact`,
`Block.schedule_exact` and `Block.machine_check` as results.

## Scope

This layer covers the finite scalar call and loop fragment of `Materialize.Expands`. Runtime guards
still require the separate event-language rules. Protocol admission is not inferred from a memory or
service certificate.
-/
namespace FormalRV.QParamSpecSys.ParametricCallAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open GadgetServices ReservationAdmission CallPlanAssembly CallContractAssembly
set_option autoImplicit false

abbrev Specifications := String → List (String × IdxExpr)

/-- Select exact canonical keys, so gadget names containing underscores cannot capture another
gadget's fields. The unit/name reader remains responsible for validating the complete file. -/
def namedExpressions (fields : List (String × IdxExpr)) (name : String) :=
  fields.filter (fun field ↦
    ["peak_qubits_max", "runtime_ns_max", "peak_qubits_min", "runtime_ns_min",
      "returned_ancilla_qubits", "pending_syndrome_bits", "reserved_gates", "reserved_factories",
      "reserved_decoders",
      "reserved_classical_data_bandwidth", "reserved_qubit_routing_bandwidth",
      "reserved_ancilla_bandwidth"].any (fun suffix ↦ field.1 == name ++ "_" ++ suffix))

def callFields (specs : Specifications) (globals locals : Bindings)
    (name : String) (gadget : SysGadget) (args : List IdxExpr) : List (String × Nat) :=
  ParametricResourceSpec.evaluate
    (envOf (SourceCompletion.arguments globals locals gadget args ++ globals)) (specs name)

def resourceClosed (specs : Specifications) (globals locals : Bindings)
    (name : String) (gadget : SysGadget) (args : List IdxExpr) : Bool :=
  (specs name).all (fun field ↦ exprClosed
    (SourceCompletion.arguments globals locals gadget args ++ globals) field.2)

/-- The canonical mixed-call item already permits different numeric fields at each call. -/
def itemOfProof {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}
    (proof : LocalProof timing env fields name start finish ops actions) : Item timing env :=
  .call ⟨fields, name, start, finish, ops, actions, proof.storage, proof.memory,
    proof.physicalBound⟩

mutual
  /-- Every source call is bound to its own evaluated clause and its complete local proof. -/
  inductive Layout (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
      (specs : Specifications) (extra : MachineContract.Axis → SysOp → Nat) :
      Bindings → List String → Nat → SysProg → Groups timing globals extra →
        List (Item timing (envOf globals)) → Prop
    | skip {locals active offset} :
        Layout timing gadgets globals specs extra locals active offset .skip [] []
    | op {locals active offset op}
        (closed : opClosed (locals ++ globals) op = true) :
        Layout timing gadgets globals specs extra locals active offset (.op op)
          [PrimitiveServiceGroups.group timing (envOf globals) extra
            (instantiateOp (locals ++ globals) offset op)]
          [.primitive (instantiateOp (locals ++ globals) offset op)]
    | seq {locals active offset a b left right leftItems rightItems}
        (first : Layout timing gadgets globals specs extra locals active offset a left leftItems)
        (second : Layout timing gadgets globals specs extra locals active offset b right
          rightItems) :
        Layout timing gadgets globals specs extra locals active offset (.seq a b)
          (left ++ right) (leftItems ++ rightItems)
    | loop {locals active offset binder lo hi period body groups items}
        (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
          exprClosed (locals ++ globals) period.value) = true)
        (trips : Trips timing gadgets globals specs extra locals active offset binder
          (lo.eval (envOf (locals ++ globals))) (period.toNs (envOf (locals ++ globals))) body
          (List.range (hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals))))
          groups items) :
        Layout timing gadgets globals specs extra locals active offset
          (.forRange binder lo hi period body) groups items
    | call {locals active offset name args time gadget children items profile}
        (fresh : active.contains name = false)
        (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
        (closed : (args.length == gadget.formals.length &&
          args.all (exprClosed (locals ++ globals)) &&
          exprClosed (locals ++ globals) time.value) = true)
        (spanClosed : exprClosed
          (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value =
          true)
        (fieldsClosed : resourceClosed specs globals locals name gadget args = true)
        (body : Layout timing gadgets globals specs extra
          (SourceCompletion.arguments globals locals gadget args) (name :: active)
          (SourceCompletion.start globals locals offset time) gadget.body children items)
        (named : GadgetServiceSpec.readProfile (callFields specs globals locals name gadget args)
          name = some profile)
        (admitted : parentFits children
          ⟨SourceCompletion.start globals locals offset time,
            SourceCompletion.start globals locals offset time +
              SourceCompletion.span globals locals gadget args, profile⟩ = true)
        (proof : LocalProof timing (envOf globals)
          (callFields specs globals locals name gadget args)
          name (SourceCompletion.start globals locals offset time)
          (SourceCompletion.start globals locals offset time +
            SourceCompletion.span globals locals gadget args)
          (children.flatMap CertifiedGroup.ops) (items.map Item.action)) :
        Layout timing gadgets globals specs extra locals active offset (.call name args time)
          [composed children _ admitted] [itemOfProof proof]

  inductive Trips (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
      (specs : Specifications) (extra : MachineContract.Axis → SysOp → Nat) :
      Bindings → List String → Nat → String → Nat → Nat → SysProg → List Nat →
        Groups timing globals extra → List (Item timing (envOf globals)) → Prop
    | nil {locals active offset binder first step body} :
        Trips timing gadgets globals specs extra locals active offset binder first step body
        [] [] []
    | cons {locals active offset binder first step body j js head tail headItems tailItems}
        (trip : Layout timing gadgets globals specs extra ((binder, first + j) :: locals) active
          (offset + j * step) body head headItems)
        (rest : Trips timing gadgets globals specs extra locals active offset binder first step
          body js tail tailItems) :
        Trips timing gadgets globals specs extra locals active offset binder first step body
          (j :: js) (head ++ tail) (headItems ++ tailItems)
end

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {specs : Specifications} {extra : MachineContract.Axis → SysOp → Nat}
  {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
  {groups : Groups timing globals extra} {items : List (Item timing (envOf globals))}

theorem Layout.expands
    (layout : Layout timing gadgets globals specs extra locals active offset program groups items) :
    Expands gadgets globals locals active offset program (groups.flatMap CertifiedGroup.ops) := by
  induction layout using Layout.rec
      (motive_2 := fun ls stack base binder first step body indices gs _ _ ↦
        Materialize.Trips gadgets globals ls stack base binder first step body indices
          (gs.flatMap CertifiedGroup.ops)) with
  | skip => exact .skip
  | op closed => exact .op closed
  | seq _ _ first second => simpa only [List.flatMap_append] using Expands.seq first second
  | loop closed _ trips => exact .loop closed trips
  | call fresh found closed _ _ _ _ _ _ body =>
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, composed] using!
        Expands.call fresh found closed body
  | nil => exact .nil
  | cons _ _ first rest =>
      simpa only [List.flatMap_append] using Materialize.Trips.cons first rest

theorem Layout.items_exact
    (layout : Layout timing gadgets globals specs extra locals active offset program groups items) :
    items.flatMap Item.ops = groups.flatMap CertifiedGroup.ops := by
  induction layout using Layout.rec
      (motive_2 := fun _ _ _ _ _ _ _ _ gs is _ ↦
        is.flatMap Item.ops = gs.flatMap CertifiedGroup.ops) with
  | skip | op => rfl
  | seq _ _ first second => simp only [List.flatMap_append, first, second]
  | loop _ _ trips => exact trips
  | call => rfl
  | nil => rfl
  | cons _ _ first rest => simp only [List.flatMap_append, first, rest]

structure Block (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : Specifications) (extra : MachineContract.Axis → SysOp → Nat)
    (locals : Bindings) (active : List String) (offset : Nat) (program : SysProg) where
  groups : Groups timing globals extra
  items : List (Item timing (envOf globals))
  layout : Layout timing gadgets globals specs extra locals active offset program groups items

def Block.seq {a b : SysProg}
    (left : Block timing gadgets globals specs extra locals active offset a)
    (right : Block timing gadgets globals specs extra locals active offset b) :
    Block timing gadgets globals specs extra locals active offset (.seq a b) :=
  ⟨left.groups ++ right.groups, left.items ++ right.items, .seq left.layout right.layout⟩

def Block.events (block : Block timing gadgets globals specs extra locals active offset program) :=
  CallPlanAssembly.schedule block.items

/-- The existing mixed ordering planner receives the exact payload of the original source. -/
theorem Block.schedule_exact
    (block : Block timing gadgets globals specs extra locals active offset program) :
    ((block.events).flatMap CallPlanAssembly.Event.ops).Perm
      (block.groups.flatMap CertifiedGroup.ops) := by
  rw [← block.layout.items_exact]
  exact CallPlanAssembly.schedule_exact block.items

/-- All six machine capacities are checked over complete opaque windows, independent of
which local environment produced each named specification. -/
theorem Block.machine_check
    (block : Block timing gadgets globals specs extra locals active offset program)
    (supply : MachineContract.Supply) (peak : Nat) (room : peak ≤ supply.qubits)
    (admitted : fits block.groups (MachineContract.capacity supply) = true)
    (timed : ((block.events).flatMap CallPlanAssembly.Event.ops).all
      (MachineContract.timed timing (envOf globals)) = true) :
    MachineContract.check timing (envOf globals) supply peak
      ((block.events).flatMap CallPlanAssembly.Event.ops) (extra := extra) = true := by
  apply machine_check_of_reservations block.groups block.schedule_exact supply
    (fits_sound admitted) peak room timed

#verify_clean Layout.expands
#verify_clean Layout.items_exact
#verify_clean Block.seq
#verify_clean Block.schedule_exact
#verify_clean Block.machine_check
end FormalRV.QParamSpecSys.ParametricCallAssembly
