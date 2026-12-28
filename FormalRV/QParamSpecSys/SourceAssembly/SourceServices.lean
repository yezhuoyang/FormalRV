import FormalRV.QParamSpecSys.Services.ReservationAdmission
import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion
import FormalRV.QParamSpecSys.CallMemory.CallMemory
import FormalRV.QParamSpecSys.CallMemory.LocalCallContract

/-!
# Source-bound service and private-memory admission

This module admits service profiles and opaque private-memory frames against the source. The same
traversal (`compile`, `compileUsing`) keeps every call and loop trip, binds local proofs to canonical
operations through the `Registry` (`Registry.localProof`, `Registry.localProof_eq`), and checks parent
reservations without using child idle gaps. `certify` and `certifyBlock` produce the `Certificate`, with
`Certificate.services_fit`, `Certificate.machine_check` and `Certificate.memory_prefix`. Physical
lifetime and protocol certificates stay shared.
-/
namespace FormalRV.QParamSpecSys.SourceServices
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSys.Parser
open Materialize GadgetServices MachineContract ReservationAdmission
set_option autoImplicit false

abbrev Groups (timing : SysParams) (globals : Bindings) (extra : Axis → SysOp → Nat) :=
  List (CertifiedGroup timing (envOf globals) extra)

def memorySummary {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops)) :
    CallMemory.Summary :=
  ⟨start, finish, localInputs env ops, (ops.flatMap (LifetimeFrame.opened env)).eraseDups,
    memory.final.peak - (localInputs env ops).length,
    CallLifetimeContract.retained (localInputs env ops) storage.ledger⟩

/-- Computational evidence retained at each immediate source occurrence. Nested reservations
remain inside `memory`; consumers must not replace them by a flattened primitive certificate. -/
inductive EntryEvidence (timing : SysParams) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) :
    CertifiedGroup timing (envOf globals) extra → CallMemory.Action → Type
  | primitive (group) (op) (actual : group.ops = [op]) :
      EntryEvidence timing globals fields extra group (.primitive op)
  | call (group) (name : String) (actions : List CallMemory.Action)
      (storage : CallLifetimeContract.Certificate timing (envOf globals) fields name
        group.reservation.startNs group.reservation.finishNs group.ops)
      (memory : CallMemory.Certificate timing (envOf globals) actions
        (localInputs (envOf globals) group.ops))
      (physicalBound : storage.ledger.peak ≤ memory.final.peak) :
      EntryEvidence timing globals fields extra group (.call (memorySummary storage memory))

/-- Unlike `List.Forall₂`, this registry lives in `Type`, so certified call data can be read
without classical choice or re-running a weaker checker. -/
inductive Registry (timing : SysParams) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) :
    Groups timing globals extra → List CallMemory.Action → Type
  | nil : Registry timing globals fields extra [] []
  | cons {group action groups actions}
      (entry : EntryEvidence timing globals fields extra group action)
      (tail : Registry timing globals fields extra groups actions) :
      Registry timing globals fields extra (group :: groups) (action :: actions)

def Registry.append {timing : SysParams} {globals : Bindings}
    {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}
    {a b : Groups timing globals extra} {as bs : List CallMemory.Action}
    (left : Registry timing globals fields extra a as)
    (right : Registry timing globals fields extra b bs) :
    Registry timing globals fields extra (a ++ b) (as ++ bs) :=
  match left with
  | .nil => right
  | .cons entry tail => .cons entry (tail.append right)

def Registry.isPrimitive {timing : SysParams} {globals : Bindings}
    {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action} :
    Registry timing globals fields extra groups actions → Bool
  | .nil => true
  | .cons (.primitive _ _ _) tail => tail.isPrimitive
  | .cons (.call _ _ _ _ _ _) _ => false

theorem Registry.primitive_actions {timing : SysParams} {globals : Bindings}
    {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (registry : Registry timing globals fields extra groups actions)
    (primitive : registry.isPrimitive = true) :
    actions = (groups.flatMap CertifiedGroup.ops).map CallMemory.Action.primitive := by
  induction registry with
  | nil => rfl
  | cons entry tail ih =>
      cases entry with
      | primitive op actual =>
          have rest := ih primitive
          simp [List.flatMap_cons, actual, List.map_append, ← rest]
      | call =>
          change false = true at primitive
          contradiction

/-- The registry proves that no opaque boundary is erased before storage-only reuse is selected. -/
def Registry.localProof {timing : SysParams} {globals : Bindings}
    {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (registry : Registry timing globals fields extra groups actions)
    {name : String} {start finish : Nat}
    (storage : CallLifetimeContract.Certificate timing (envOf globals) fields name start finish
      (groups.flatMap CertifiedGroup.ops)) :
    Option (CallContractAssembly.LocalProof timing (envOf globals) fields name start finish
      (groups.flatMap CertifiedGroup.ops) actions) :=
  if primitive : registry.isPrimitive = true then
    some ((registry.primitive_actions primitive).symm ▸
      CallContractAssembly.LocalProof.ofStorage storage)
  else CallContractAssembly.LocalProof.certify storage actions

theorem Registry.localProof_eq {timing : SysParams} {globals : Bindings}
    {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (registry : Registry timing globals fields extra groups actions)
    {name : String} {start finish : Nat}
    (storage : CallLifetimeContract.Certificate timing (envOf globals) fields name start finish
      (groups.flatMap CertifiedGroup.ops)) :
    registry.localProof storage = CallContractAssembly.LocalProof.certify storage actions := by
  unfold Registry.localProof
  split
  · rename_i primitive
    have same := registry.primitive_actions primitive
    cases same
    exact (CallContractAssembly.LocalProof.certify_eq
      (CallContractAssembly.LocalProof.ofStorage storage)).symm
  · rfl

mutual
  inductive Layout (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
      (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) :
      Bindings → List String → Nat → SysProg → Groups timing globals extra →
        List CallMemory.Action → Prop
    | skip {locals active offset} : Layout timing gadgets globals fields extra
        locals active offset .skip [] []
    | op {locals active offset op}
        {group : CertifiedGroup timing (envOf globals) extra}
        (closed : opClosed (locals ++ globals) op = true)
        (actual : group.ops = [instantiateOp (locals ++ globals) offset op]) :
        Layout timing gadgets globals fields extra locals active offset (.op op) [group]
          [.primitive (instantiateOp (locals ++ globals) offset op)]
    | seq {locals active offset a b left right leftActions rightActions}
        (first : Layout timing gadgets globals fields extra locals active offset a left leftActions)
        (second : Layout timing gadgets globals fields extra
          locals active offset b right rightActions) :
        Layout timing gadgets globals fields extra locals active offset (.seq a b) (left ++ right)
          (leftActions ++ rightActions)
    | loop {locals active offset binder lo hi period body groups actions}
        (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
          exprClosed (locals ++ globals) period.value) = true)
        (trips : Trips timing gadgets globals fields extra locals active offset binder
          (lo.eval (envOf (locals ++ globals))) (period.toNs (envOf (locals ++ globals))) body
          (List.range (hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals))))
          groups actions) :
        Layout timing gadgets globals fields extra locals active offset
          (.forRange binder lo hi period body) groups actions
    | call {locals active offset name args time gadget actions}
        {children : Groups timing globals extra}
        {group : CertifiedGroup timing (envOf globals) extra}
        (fresh : active.contains name = false)
        (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
        (closed : (args.length == gadget.formals.length &&
          args.all (exprClosed (locals ++ globals)) &&
          exprClosed (locals ++ globals) time.value) = true)
        (body : Layout timing gadgets globals fields extra
          (SourceCompletion.arguments globals locals gadget args) (name :: active)
          (SourceCompletion.start globals locals offset time) gadget.body children actions)
        (named : GadgetServiceSpec.readProfile fields name = some group.reservation.profile)
        (start : group.reservation.startNs = SourceCompletion.start globals locals offset time)
        (finish : group.reservation.finishNs = SourceCompletion.start globals locals offset time +
          SourceCompletion.span globals locals gadget args)
        (exactOps : group.ops = children.flatMap CertifiedGroup.ops)
        (childReservations : parentFits children group.reservation = true)
        (storage : CallLifetimeContract.Certificate timing (envOf globals) fields name
          (SourceCompletion.start globals locals offset time)
          (SourceCompletion.start globals locals offset time +
            SourceCompletion.span globals locals gadget args) group.ops)
        (memory : CallMemory.Certificate timing (envOf globals) actions
          (localInputs (envOf globals) group.ops))
        (memoryBound : memory.final.peak ≤ storage.budget.qubits)
        (physicalBound : storage.ledger.peak ≤ memory.final.peak)
        (memoryReturns : (memory.final.outside.live.map Lifetimes.Lease.key).Perm
          (storage.ledger.live.map Lifetimes.Lease.key)) :
        Layout timing gadgets globals fields extra locals active offset
          (.call name args time) [group] [.call (memorySummary storage memory)]

  inductive Trips (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
      (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) :
      Bindings → List String → Nat → String → Nat → Nat → SysProg → List Nat →
        Groups timing globals extra → List CallMemory.Action → Prop
    | nil {locals active offset binder first step body} :
        Trips timing gadgets globals fields extra
          locals active offset binder first step body [] [] []
    | cons {locals active offset binder first step body j js head tail headActions tailActions}
        (trip : Layout timing gadgets globals fields extra ((binder, first + j) :: locals) active
          (offset + j * step) body head headActions)
        (rest : Trips timing gadgets globals fields extra locals active offset binder first step
          body js tail tailActions) :
        Trips timing gadgets globals fields extra locals active offset binder first step body
          (j :: js) (head ++ tail) (headActions ++ tailActions)
end

/-- Local admission already binds every callee and trip to the exact source expansion.
Reusing this derivation avoids running a second whole-program materializer. -/
theorem Layout.expands {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {fields : List (String × Nat)}
    {extra : Axis → SysOp → Nat} {active : List String} {offset : Nat}
    {program : SysProg} {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (layout : Layout timing gadgets globals fields extra locals active offset
      program groups actions) :
    Expands gadgets globals locals active offset program (groups.flatMap CertifiedGroup.ops) := by
  induction layout using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        Materialize.Trips gadgets globals locals active offset binder first step body indices
          (groups.flatMap CertifiedGroup.ops)) with
  | skip => exact .skip
  | op closed actual => simpa [actual] using! Expands.op closed
  | seq _ _ first second => simpa only [List.flatMap_append] using! Expands.seq first second
  | loop closed trips ih => exact .loop closed ih
  | call fresh found closed body named start finish exactOps childReservations
      storage memory memoryBound physicalBound memoryReturns ih =>
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, exactOps] using!
      Expands.call fresh found closed ih
  | nil => exact .nil
  | cons _ _ first second =>
    simpa only [List.flatMap_append] using! Materialize.Trips.cons first second

structure Block (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat)
    (locals : Bindings) (active : List String) (offset : Nat) (program : SysProg) where
  groups : Groups timing globals extra
  actions : List CallMemory.Action
  layout : Layout timing gadgets globals fields extra locals active offset program groups actions
  registry : Registry timing globals fields extra groups actions

private structure TripBlock (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat)
    (locals : Bindings) (active : List String) (offset : Nat) (binder : String)
    (first step : Nat) (body : SysProg) (indices : List Nat) where
  groups : Groups timing globals extra
  actions : List CallMemory.Action
  trips : Trips timing gadgets globals fields extra locals active offset binder first step body
    indices groups actions
  registry : Registry timing globals fields extra groups actions

private def collectBlocks {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}
    {locals : Bindings} {active : List String} {offset : Nat} {binder : String}
    {first step : Nat} {body : SysProg}
    (get : (j : Nat) → Option (Block timing gadgets globals fields extra
      ((binder, first + j) :: locals) active (offset + j * step) body)) :
    (indices : List Nat) → Option (TripBlock timing gadgets globals fields extra
      locals active offset binder first step body indices)
  | [] => some ⟨[], [], .nil, .nil⟩
  | j :: rest => do
      let part ← get j
      let remaining ← collectBlocks get rest
      return ⟨part.groups ++ remaining.groups, part.actions ++ remaining.actions,
        .cons part.layout remaining.trips, part.registry.append remaining.registry⟩

/-- A proof registry is indexed by the actual caller scope, time and source region. It may
specialize a previously proved gadget or loop family; a name-only unchecked cache cannot fill it. -/
abbrev ProvenRegions (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) :=
  (locals : Bindings) → (active : List String) → (offset : Nat) → (program : SysProg) →
    Option (Block timing gadgets globals fields extra locals active offset program)

def instructionProfile (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (op : SysOp) : Profile :=
  ⟨weight timing env .gates op (extra := extra), weight timing env .factories op (extra := extra),
    weight timing env .decoders op (extra := extra),
    weight timing env .classical op (extra := extra),
    weight timing env .routing op (extra := extra),
    weight timing env .ancilla op (extra := extra)⟩

/-- Missing profiles fail; no zero reservations or implicit defaults are supplied. -/
def compile (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) :
    (fuel : Nat) → (locals : Bindings) → (active : List String) → (offset : Nat) →
    (program : SysProg) →
      Option (Block timing gadgets globals fields extra locals active offset program)
  | 0, _, _, _, _ => none
  | fuel + 1, locals, active, offset, program =>
      let bindings := locals ++ globals
      match program with
      | .skip => some ⟨[], [], .skip, .nil⟩
      | .guard _ _ => none
      | .op op => do
          if closed : opClosed bindings op then
            let actual := instantiateOp bindings offset op
            let start := actual.startAt.toNs (envOf globals)
            let reservation := ⟨start, start + opHoldNsAt timing (envOf globals) actual.kind,
              instructionProfile timing (envOf globals) extra actual⟩
            if checked : GadgetServices.check timing (envOf globals) extra reservation [actual] then
              return ⟨[⟨reservation, [actual], checked⟩], [.primitive actual], .op closed rfl,
                .cons (.primitive _ actual rfl) .nil⟩
            else none
          else none
      | .seq a b => do
          let left ← compile timing gadgets globals fields extra fuel locals active offset a
          let right ← compile timing gadgets globals fields extra fuel locals active offset b
          return ⟨left.groups ++ right.groups, left.actions ++ right.actions,
            .seq left.layout right.layout, left.registry.append right.registry⟩
      | .forRange binder lo hi period body => do
          if closed : (exprClosed bindings lo && exprClosed bindings hi &&
              exprClosed bindings period.value) = true then
            let groups ← collectBlocks (fun j ↦ compile timing gadgets globals fields extra fuel
              ((binder, lo.eval (envOf bindings) + j) :: locals) active
              (offset + j * period.toNs (envOf bindings)) body)
              (List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings)))
            return ⟨groups.groups, groups.actions, .loop closed groups.trips, groups.registry⟩
          else none
      | .call name args time => do
          if fresh : active.contains name = false then
            match found : gadgets.find? (fun g ↦ g.name == name) with
            | none => none
            | some gadget =>
                if closed : (args.length == gadget.formals.length &&
                    args.all (exprClosed bindings) && exprClosed bindings time.value) = true then
                  if !(exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals)
                      gadget.span.value) then none else do
                    let child ← compile timing gadgets globals fields extra fuel
                      (SourceCompletion.arguments globals locals gadget args) (name :: active)
                      (SourceCompletion.start globals locals offset time) gadget.body
                    match named : GadgetServiceSpec.readProfile fields name with
                    | none => none
                    | some profile =>
                        let start := SourceCompletion.start globals locals offset time
                        let parent : Reservation := ⟨start,
                          start + SourceCompletion.span globals locals gadget args, profile⟩
                        if admitted : parentFits child.groups parent then
                          let storage ← CallLifetimeContract.certify timing (envOf globals) fields
                            name parent.startNs parent.finishNs
                            (child.groups.flatMap CertifiedGroup.ops)
                          let proof ← child.registry.localProof storage
                          return ⟨[composed child.groups parent admitted],
                            [.call (memorySummary proof.storage proof.memory)],
                            .call (group := composed child.groups parent admitted)
                              fresh found closed child.layout named rfl rfl rfl admitted
                              proof.storage proof.memory proof.memoryBound proof.physicalBound
                              proof.returns,
                            .cons (.call (composed child.groups parent admitted) name child.actions
                              proof.storage proof.memory proof.physicalBound) .nil⟩
                        else none
                else none
          else none

/-- Assemble the caller using proved regions. A cache hit is returned without examining its
implementation. Missing calls fail instead of recursively re-proving the gadget. Symbolic loop
families can be supplied as whole regions; ordinary finite loops reuse proofs on each trip. -/
def compileUsing (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat)
    (proved : ProvenRegions timing gadgets globals fields extra) :
    (fuel : Nat) → (locals : Bindings) → (active : List String) → (offset : Nat) →
    (program : SysProg) →
      Option (Block timing gadgets globals fields extra locals active offset program)
  | 0, _, _, _, _ => none
  | fuel + 1, locals, active, offset, program =>
      match proved locals active offset program with
      | some block => some block
      | none =>
        match program with
        | .call _ _ _ => none
        | .guard _ _ => none
        | .skip =>
            compile timing gadgets globals fields extra 1 locals active offset .skip
        | .op op =>
            compile timing gadgets globals fields extra 1 locals active offset (.op op)
        | .seq a b => do
            let left ← compileUsing timing gadgets globals fields extra proved fuel
              locals active offset a
            let right ← compileUsing timing gadgets globals fields extra proved fuel
              locals active offset b
            return ⟨left.groups ++ right.groups, left.actions ++ right.actions,
              .seq left.layout right.layout, left.registry.append right.registry⟩
        | .forRange binder lo hi period body => do
            let bindings := locals ++ globals
            if closed : (exprClosed bindings lo && exprClosed bindings hi &&
                exprClosed bindings period.value) then
              let trips ← collectBlocks (fun j ↦
                compileUsing timing gadgets globals fields extra proved fuel
                  ((binder, lo.eval (envOf bindings) + j) :: locals) active
                  (offset + j * period.toNs (envOf bindings)) body)
                (List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings)))
              return ⟨trips.groups, trips.actions, .loop closed trips.trips, trips.registry⟩
            else none

/-- Reusing a proved region needs no fuel proportional to its call tree or loop extent. -/
theorem compileUsing_hit {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}
    {proved : ProvenRegions timing gadgets globals fields extra}
    {locals : Bindings} {active : List String} {offset fuel : Nat} {program : SysProg}
    {block : Block timing gadgets globals fields extra locals active offset program}
    (hit : proved locals active offset program = some block) :
    compileUsing timing gadgets globals fields extra proved (fuel + 1)
      locals active offset program = some block := by
  simp only [compileUsing, hit]

structure Certificate (timing : SysParams) (extra : Axis → SysOp → Nat)
    (fields : List (String × Nat)) (supply : Supply) (file : SysFile) where
  block : Block timing file.gadgets file.witness fields extra [] [] 0 file.body
  declarations : declarationsOK file.witness file.gadgets = true
  source : Expands file.gadgets file.witness [] [] 0 file.body
    (block.groups.flatMap CertifiedGroup.ops)
  accepted : fits block.groups (capacity supply) = true
  totals : Totals
  totalsBound : file.totals = some totals
  totalsClosed : exprClosed file.witness totals.data = true
  budget : AuthoredResourceSpec.Budget
  budgetBound : AuthoredResourceSpec.readBudget fields = some budget
  memory : CallMemory.Certificate timing file.env block.actions
    (VerifiedResources.dataInputs (totals.data.eval file.env))
  memoryCapacity : memory.final.peak ≤ supply.qubits
  memoryBudget : memory.final.peak ≤ budget.qubits

/-- Admit a caller from already certified local blocks. The remaining executable work is over
immediate reservations and memory boundaries, never a replay of callee instructions. -/
def certifyBlock (timing : SysParams) (extra : Axis → SysOp → Nat)
    (fields : List (String × Nat)) (supply : Supply) (file : SysFile)
    (block : Block timing file.gadgets file.witness fields extra [] [] 0 file.body) :
    Option (Certificate timing extra fields supply file) := do
      if declarations : declarationsOK file.witness file.gadgets then
        if accepted : fits block.groups (capacity supply) then
          match totalsBound : file.totals, budgetBound : AuthoredResourceSpec.readBudget fields with
          | some totals, some budget =>
            if totalsClosed : exprClosed file.witness totals.data then
              let memory ← CallMemory.certify timing file.env block.actions
                (VerifiedResources.dataInputs (totals.data.eval file.env))
              if memoryCapacity : memory.final.peak ≤ supply.qubits then
                if memoryBudget : memory.final.peak ≤ budget.qubits then
                  return ⟨block, declarations, block.layout.expands, accepted, totals, totalsBound,
                    totalsClosed, budget, budgetBound, memory, memoryCapacity, memoryBudget⟩
                else none
              else none
            else none
          | _, _ => none
        else none
      else none

def certify (fuel : Nat) (timing : SysParams) (extra : Axis → SysOp → Nat)
    (fields : List (String × Nat)) (supply : Supply) (file : SysFile) :
    Option (Certificate timing extra fields supply file) := do
  let block ← compile timing file.gadgets file.witness fields extra fuel [] [] 0 file.body
  certifyBlock timing extra fields supply file block

theorem Certificate.services_fit {timing : SysParams} {extra : Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : Supply} {file : SysFile}
    (certificate : Certificate timing extra fields supply file) (axis : Axis) (time : Nat) :
    load certificate.block.groups axis time ≤ capacity supply axis :=
  fits_sound certificate.accepted axis time

/-- The same canonical machine checker consumes the exact admitted source operations. -/
theorem Certificate.machine_check {timing : SysParams} {extra : Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : Supply} {file : SysFile}
    (certificate : Certificate timing extra fields supply file) {ops : List SysOp}
    (accounted : ops.Perm (certificate.block.groups.flatMap CertifiedGroup.ops))
    (peak : Nat) (qubits : peak ≤ supply.qubits)
    (durations : ops.all (timed timing file.env) = true) :
    MachineContract.check timing file.env supply peak ops extra = true :=
  machine_check_of_reservations certificate.block.groups accounted supply certificate.services_fit
    peak qubits durations

theorem Certificate.memory_prefix {timing : SysParams} {extra : Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : Supply} {file : SysFile}
    (certificate : Certificate timing extra fields supply file)
    {front rest : List CallMemory.Event} {middle : CallMemory.State}
    (partition : CallMemory.events file.env certificate.block.actions = front ++ rest)
    (ran : CallMemory.run timing file.env front
      (CallMemory.initial (VerifiedResources.dataInputs
        (certificate.totals.data.eval file.env))) = some middle) :
    CallMemory.demand middle ≤ supply.qubits ∧
      CallMemory.demand middle ≤ certificate.budget.qubits := by
  have bound := certificate.memory.prefix_bound partition ran
  exact ⟨bound.trans certificate.memoryCapacity, bound.trans certificate.memoryBudget⟩

#verify_clean Certificate.services_fit
#verify_clean Registry.primitive_actions
#verify_clean Registry.localProof_eq
#verify_clean Layout.expands
#verify_clean certifyBlock
#verify_clean compileUsing
#verify_clean compileUsing_hit
#verify_clean Certificate.machine_check
#verify_clean Certificate.memory_prefix
end FormalRV.QParamSpecSys.SourceServices
