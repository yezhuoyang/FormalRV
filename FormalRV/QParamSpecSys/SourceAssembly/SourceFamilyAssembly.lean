import FormalRV.QParamSpecSys.SourceAssembly.SourceLoopAssembly
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups
import FormalRV.QParamSpecSys.SourceAssembly.LocalCallCompletion
import FormalRV.QParamSpecSys.Materialize.MaterializeDeterminism

/-! Assemble source admission from local call families. Recursion follows caller syntax only:
callee bodies are supplied by their saved contracts. Loop assembly uses one quantified body
rule, including shadowed binders and nonzero lower bounds. This constructs the canonical layout
and registry, not global memory or machine admission. -/
namespace FormalRV.QParamSpecSys.SourceFamilyAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
set_option autoImplicit false

def HasSource (gadgets : List SysGadget) (globals locals : Bindings) (active : List String)
    (offset : Nat) (program : SysProg) : Prop :=
  ∃ ops, Expands gadgets globals locals active offset program ops

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat}

theorem op_closed {op : SysOp}
    (source : HasSource gadgets globals locals active offset (.op op)) :
    opClosed (locals ++ globals) op = true := by
  obtain ⟨_, source⟩ := source
  cases source with | op closed => exact closed

theorem seq_sources {a b : SysProg}
    (source : HasSource gadgets globals locals active offset (.seq a b)) :
    HasSource gadgets globals locals active offset a ∧
      HasSource gadgets globals locals active offset b := by
  obtain ⟨_, source⟩ := source
  cases source with | seq first second => exact ⟨⟨_, first⟩, ⟨_, second⟩⟩

theorem trip_source {binder : String} {first step : Nat} {body : SysProg}
    {indices : List Nat} {ops : List SysOp}
    (trips : Materialize.Trips gadgets globals locals active offset binder first step
      body indices ops) {j : Nat} (member : j ∈ indices) :
    HasSource gadgets globals ((binder, first+j) :: locals) active (offset+j*step) body := by
  induction indices generalizing ops with
  | nil => simp at member
  | cons first rest ih =>
    cases trips with
    | cons head tail =>
      rcases List.mem_cons.mp member with rfl | rest
      · exact ⟨_, head⟩
      · exact ih tail rest

theorem loop_source {binder : String} {lo hi : IdxExpr} {period : Time} {body : SysProg}
    (source : HasSource gadgets globals locals active offset
      (.forRange binder lo hi period body)) :
    (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
      exprClosed (locals ++ globals) period.value) = true ∧
    ∀ j, j < hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals)) →
      HasSource gadgets globals ((binder, lo.eval (envOf (locals ++ globals))+j) :: locals)
        active (offset+j*period.toNs (envOf (locals ++ globals))) body := by
  obtain ⟨_, source⟩ := source
  cases source with
  | loop closed trips => exact ⟨closed, fun _ legal ↦ trip_source trips (List.mem_range.mpr legal)⟩

theorem no_guard {reads : List RecordBand} {body : SysProg}
    (source : HasSource gadgets globals locals active offset (.guard reads body)) : False := by
  obtain ⟨_, source⟩ := source
  cases source

def Family (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : MachineContract.Axis → SysOp → Nat)
    (allowed : String → Bool) :=
  ∀ locals active offset name args time, allowed name = true →
    HasSource gadgets globals locals active offset (.call name args time) →
    Block timing gadgets globals fields extra locals active offset (.call name args time)

variable {allowed : String → Bool}

def sequence {a b : SysProg}
    (left : Block timing gadgets globals fields extra locals active offset a)
    (right : Block timing gadgets globals fields extra locals active offset b) :
    Block timing gadgets globals fields extra locals active offset (.seq a b) :=
  ⟨left.groups ++ right.groups, left.actions ++ right.actions,
    .seq left.layout right.layout, left.registry.append right.registry⟩

def collect {binder : String} {first step : Nat} {body : SysProg} (count : Nat)
    (family : ∀ j, j < count → Block timing gadgets globals fields extra
      ((binder, first+j) :: locals) active (offset+j*step) body) :
    (indices : List Nat) → (∀ j ∈ indices, j < count) →
      SourceLoopAssembly.Collection (timing := timing) (gadgets := gadgets) (globals := globals)
        (fields := fields) (extra := extra) (locals := locals) (active := active) (offset := offset)
        (binder := binder) (first := first) (step := step) (body := body) indices
  | [], _ => ⟨[], [], .nil, .nil⟩
  | j :: rest, legal =>
      let head := family j (legal j List.mem_cons_self)
      let tail := collect count family rest (fun k member ↦ legal k (List.mem_cons_of_mem _ member))
      ⟨head.groups ++ tail.groups, head.actions ++ tail.actions,
        .cons head.layout tail.trips, head.registry.append tail.registry⟩

theorem collect_actions {binder : String} {first step : Nat} {body : SysProg} (count : Nat)
    (family : ∀ j, j < count → Block timing gadgets globals fields extra
      ((binder, first+j) :: locals) active (offset+j*step) body)
    (indices : List Nat) (legal : ∀ j ∈ indices, j < count) :
    (collect count family indices legal).actions = indices.flatMap
      (fun j ↦ if h : j < count then (family j h).actions else []) := by
  induction indices with
  | nil => rfl
  | cons j rest ih =>
      simp only [collect, List.flatMap_cons, dif_pos (legal j List.mem_cons_self)]
      rw [ih]

def assemble (calls : Family timing gadgets globals fields extra allowed) :
    (program : SysProg) → (locals : Bindings) → (active : List String) → (offset : Nat) →
    LocalCallCompletion.usesOnly allowed program = true →
    HasSource gadgets globals locals active offset program →
    Block timing gadgets globals fields extra locals active offset program
  | .skip, _, _, _, _, _ => ⟨[], [], .skip, .nil⟩
  | .op op, locals, _, offset, _, source =>
      let actual := instantiateOp (locals ++ globals) offset op
      let group := PrimitiveServiceGroups.group timing (envOf globals) extra actual
      ⟨[group], [.primitive actual], .op (op_closed source) rfl,
        .cons (.primitive group actual rfl) .nil⟩
  | .seq a b, locals, active, offset, allowed, source =>
      sequence
        (assemble calls a locals active offset (Bool.and_eq_true_iff.mp allowed).1
          (seq_sources source).1)
        (assemble calls b locals active offset (Bool.and_eq_true_iff.mp allowed).2
          (seq_sources source).2)
  | .forRange binder lo hi period body, locals, active, offset, allowed, source =>
      let count := hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals))
      let trips := collect count (fun j legal ↦ assemble calls body
        ((binder, lo.eval (envOf (locals ++ globals))+j) :: locals) active
        (offset+j*period.toNs (envOf (locals ++ globals))) allowed
        ((loop_source source).2 j legal)) (List.range count)
        (fun _ member ↦ List.mem_range.mp member)
      ⟨trips.groups, trips.actions, .loop (loop_source source).1 trips.trips, trips.registry⟩
  | .call name args time, locals, active, offset, allowed, source =>
      calls locals active offset name args time allowed source
  | .guard _ _, _, _, _, _, source => (no_guard source).elim

theorem exact_ops (calls : Family timing gadgets globals fields extra allowed)
    {program : SysProg} {ops : List SysOp}
    (selected : LocalCallCompletion.usesOnly allowed program = true)
    (source : Expands gadgets globals locals active offset program ops) :
    (assemble calls program locals active offset selected ⟨ops, source⟩).groups.flatMap
      GadgetServices.CertifiedGroup.ops = ops :=
  (assemble calls program locals active offset selected ⟨ops, source⟩).layout.expands.unique source

#verify_clean op_closed
#verify_clean seq_sources
#verify_clean trip_source
#verify_clean loop_source
#verify_clean no_guard
#verify_clean sequence
#verify_clean collect
#verify_clean collect_actions
#verify_clean assemble
#verify_clean exact_ops
end FormalRV.QParamSpecSys.SourceFamilyAssembly
