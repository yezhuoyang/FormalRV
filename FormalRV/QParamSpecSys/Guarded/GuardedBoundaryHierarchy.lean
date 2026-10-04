import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryParents
import FormalRV.QParamSpecSys.Guarded.GuardedNamedBoundary

/-! Source-linked recursive evidence for guarded opaque calls. This relation decorates the
existing source path language with the existing boundary blocks; it introduces no new physical,
protocol, memory or service semantics. Every call retains its exact named local implementation,
its immediate-parent receipt, and recursively the same evidence for its actual source body.
In particular, erasing a nested call into caller primitives cannot construct a call case.
-/
namespace FormalRV.QParamSpecSys.GuardedBoundaryHierarchy
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface GuardedBoundaryAssembly
set_option autoImplicit false

mutual
  inductive Layout (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
      (specs : ParametricCallAssembly.Specifications)
      (extra : MachineContract.Axis → SysOp → Nat) :
      Nat → Bindings → Nat → SysProg → List Event →
        List (Entry timing (envOf globals) extra) → Prop
    | skip {fuel locals offset} :
        Layout timing gadgets globals specs extra fuel locals offset .skip [] []
    | primitive {fuel locals offset op} (closed : opClosed (locals ++ globals) op = true) :
        Layout timing gadgets globals specs extra fuel locals offset (.op op)
          [⟨envOf (locals ++ globals), offset, op⟩]
          [.primitive (instantiateOp (locals ++ globals) offset op)]
    | sequence {fuel locals offset a b left right leftEntries rightEntries}
        (first : Layout timing gadgets globals specs extra fuel locals offset a left leftEntries)
        (second : Layout timing gadgets globals specs extra fuel locals offset b
          right rightEntries) :
        Layout timing gadgets globals specs extra fuel locals offset (.seq a b)
          (left ++ right) (leftEntries ++ rightEntries)
    | skipped {fuel locals offset bands body}
        (closed : (bands.flatMap recordExprs).all (exprClosed (locals ++ globals)) = true) :
        Layout timing gadgets globals specs extra fuel locals offset (.guard bands body) [] []
    | taken {fuel locals offset bands body trace entries}
        (closed : (bands.flatMap recordExprs).all (exprClosed (locals ++ globals)) = true)
        (child : Layout timing gadgets globals specs extra fuel locals offset body trace entries) :
        Layout timing gadgets globals specs extra fuel locals offset
          (.guard bands body) trace entries
    | loop {fuel locals offset binder lo hi period body trace entries}
        (closed : [lo, hi, period.value].all (exprClosed (locals ++ globals)) = true)
        (children : Trips timing gadgets globals specs extra fuel locals offset binder
          (lo.eval (envOf (locals ++ globals))) (period.toNs (envOf (locals ++ globals))) body
          (List.range (hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals))))
          trace entries) :
        Layout timing gadgets globals specs extra fuel locals offset
          (.forRange binder lo hi period body) trace entries
    | call {fuel locals offset name args time trace protocol}
        (named : GuardedNamedInterface.Certificate gadgets globals locals specs
          fuel offset name args time)
        (implementation : Implementation timing (envOf globals) extra
          named.inferred.interface protocol trace)
        (returned : implementation.summary.outputs.length = named.returned)
        (children : Block timing (envOf globals) extra trace)
        (source : Layout timing gadgets globals specs extra fuel
          (SourceCompletion.arguments globals locals named.gadget args)
          (SourceCompletion.start globals locals offset time) named.gadget.body
          trace children.entries)
        (receipt : GuardedBoundaryParents.Receipt children implementation) :
        Layout timing gadgets globals specs extra (fuel + 1) locals offset
          (.call name args time) trace [.call implementation]

  inductive Trips (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
      (specs : ParametricCallAssembly.Specifications)
      (extra : MachineContract.Axis → SysOp → Nat) :
      Nat → Bindings → Nat → String → Nat → Nat → SysProg → List Nat → List Event →
        List (Entry timing (envOf globals) extra) → Prop
    | nil {fuel locals offset binder first step body} :
        Trips timing gadgets globals specs extra fuel locals offset binder first step body [] [] []
    | cons {fuel locals offset binder first step body j js head tail headEntries tailEntries}
        (child : Layout timing gadgets globals specs extra fuel ((binder, first + j) :: locals)
          (offset + j * step) body head headEntries)
        (rest : Trips timing gadgets globals specs extra fuel locals offset binder first step body
          js tail tailEntries) :
        Trips timing gadgets globals specs extra fuel locals offset binder first step body
          (j :: js) (head ++ tail) (headEntries ++ tailEntries)
end

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {specs : ParametricCallAssembly.Specifications} {extra : MachineContract.Axis → SysOp → Nat}
  {fuel offset : Nat} {program : SysProg} {trace : List Event}
  {entries : List (Entry timing (envOf globals) extra)}

theorem Layout.reifies
    (layout : Layout timing gadgets globals specs extra fuel locals offset program trace entries) :
    Reifies trace (entries.flatMap (fun entry ↦ entry.group.ops)) := by
  induction layout using Layout.rec
      (motive_2 := fun _ _ _ _ _ _ _ _ events items _ ↦
        Reifies events (items.flatMap
          (fun entry : Entry timing (envOf globals) extra ↦ entry.group.ops))) with
  | skip | skipped | nil => exact .nil
  | primitive closed => exact .cons closed .nil
  | sequence _ _ first second | cons _ _ first second =>
      simpa only [List.flatMap_append] using reifies_append first second
  | taken _ _ child | loop _ _ child => exact child
  | call named implementation returned children source receipt child =>
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Entry.group,
        Implementation.group] using implementation.body.reifies

def Layout.block
    (layout : Layout timing gadgets globals specs extra fuel locals offset program trace entries) :
    Block timing (envOf globals) extra trace := ⟨entries, layout.reifies⟩

private def table (gadgets : List SysGadget) (globals : Bindings) : Nat → CallLanguages
  | 0 => fun _ _ _ _ ↦ False
  | fuel + 1 => GuardedNamedBoundary.callLanguages gadgets globals fuel

private theorem language_table (gadgets : List SysGadget) (globals : Bindings) (fuel : Nat)
    (env : String → Nat) (offset : Nat) (program : SysProg) :
    SystemExecutionPaths.language gadgets globals fuel env offset program =
      paths (table gadgets globals fuel) env offset program := by cases fuel <;> rfl

/-- Recursive receipts are linked to an actual conservative source path, including the
executor's real argument snapshots, loop offsets and decreasing call fuel. -/
theorem Layout.permitted
    (layout : Layout timing gadgets globals specs extra fuel locals offset program trace entries) :
    SystemExecutionPaths.language gadgets globals fuel (envOf (locals ++ globals))
      offset program trace := by
  induction layout using Layout.rec
      (motive_2 := fun fuel locals offset binder first step body indices events _ _ ↦
        trips (fun j ↦ SystemExecutionPaths.language gadgets globals fuel
          (envOf (((binder, first + j) :: locals) ++ globals)) (offset + j * step) body)
          indices events) with
  | skip | primitive => rw [language_table]; exact rfl
  | sequence _ _ first second =>
      simp only [language_table] at first second ⊢
      exact ⟨_, _, first, second, rfl⟩
  | skipped => rw [language_table]; exact Or.inl rfl
  | taken _ _ child =>
      simp only [language_table] at child ⊢
      exact Or.inr child
  | loop _ _ children =>
      simpa only [language_table, paths, PotentialInventoryAssembly.bind_environment,
        List.cons_append] using children
  | call named implementation returned children source receipt child =>
      rw [GuardedNamedBoundary.source_table]
      simp only [paths]
      have same := GuardedNamedBoundary.named_language named
      simp only [SourceCompletion.start] at same
      rw [same]
      exact child
  | nil => rfl
  | cons _ _ child rest => exact ⟨_, _, child, rest, rfl⟩

/-- A family is proved locally over every source path, without enumerating branch choices.
The same named contract and same chosen trace bind its physical and recursive boundary proofs. -/
abbrev Contract (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : ParametricCallAssembly.Specifications) (extra : MachineContract.Axis → SysOp → Nat)
    (fuel : Nat) (locals : Bindings) (offset : Nat) (program : SysProg) : Prop :=
  ∀ trace, SystemExecutionPaths.language gadgets globals fuel (envOf (locals ++ globals))
    offset program trace → ∃ entries,
      Layout timing gadgets globals specs extra fuel locals offset program trace entries

theorem call_contract {name : String} {args : List IdxExpr} {time : Time}
    (named : GuardedNamedInterface.Certificate gadgets globals locals specs fuel offset
      name args time)
    (proof : ∀ trace, named.allowed trace → ∃ protocol,
      ∃ implementation : Implementation timing (envOf globals) extra
          named.inferred.interface protocol trace,
        implementation.summary.outputs.length = named.returned ∧
        ∃ children : Block timing (envOf globals) extra trace,
          Layout timing gadgets globals specs extra fuel
            (SourceCompletion.arguments globals locals named.gadget args)
            (SourceCompletion.start globals locals offset time) named.gadget.body
            trace children.entries ∧
          Nonempty (GuardedBoundaryParents.Receipt children implementation)) :
    Contract timing gadgets globals specs extra (fuel + 1) locals offset
      (.call name args time) := by
  intro events permitted
  rw [GuardedNamedBoundary.source_table] at permitted
  simp only [paths] at permitted
  have same := GuardedNamedBoundary.named_language named
  simp only [SourceCompletion.start] at same
  rw [same] at permitted
  obtain ⟨protocol, implementation, returned, children, source, ⟨receipt⟩⟩ := proof events permitted
  exact ⟨_, .call named implementation returned children source receipt⟩

#verify_clean Layout.reifies
#verify_clean Layout.block
#verify_clean Layout.permitted
#verify_clean call_contract
end FormalRV.QParamSpecSys.GuardedBoundaryHierarchy
