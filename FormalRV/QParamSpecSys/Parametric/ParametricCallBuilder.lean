import FormalRV.QParamSpecSys.Parametric.ParametricCallAssembly

/-! Automatic scalar source traversal with per-call field evaluation. Saved region proofs
are tried first. A caller can supply universally proved local families; the explicit checked
fallback constructs a local proof once. Missing clauses, unresolved parameters, recursion,
insufficient spans and undersized reservations fail instead of substituting empty bodies.
-/
namespace FormalRV.QParamSpecSys.ParametricCallAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open GadgetServices ReservationAdmission CallPlanAssembly CallContractAssembly
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {specs : Specifications} {extra : MachineContract.Axis → SysOp → Nat}

abbrev Regions (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : Specifications) (extra : MachineContract.Axis → SysOp → Nat) :=
  (locals : Bindings) → (active : List String) → (offset : Nat) → (program : SysProg) →
    Option (Block timing gadgets globals specs extra locals active offset program)

abbrev LocalFamilies (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : Specifications) (extra : MachineContract.Axis → SysOp → Nat) :=
  (locals : Bindings) → (active : List String) → (offset : Nat) →
    (name : String) → (args : List IdxExpr) → (time : Time) → (gadget : SysGadget) →
    (child : Block timing gadgets globals specs extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body) →
    Option (LocalProof timing (envOf globals) (callFields specs globals locals name gadget args)
      name (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args)
      (child.groups.flatMap CertifiedGroup.ops) (child.items.map Item.action))

/-- Optional construction-time fallback. It uses both canonical local interpreters; callers
with existing proofs should pass their family instead, or register a complete region. -/
def checkedLocal : LocalFamilies timing gadgets globals specs extra :=
  fun locals _ offset name args time gadget child ↦ do
    let storage ← CallLifetimeContract.certify timing (envOf globals)
      (callFields specs globals locals name gadget args) name
      (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args) (child.groups.flatMap CertifiedGroup.ops)
    LocalProof.certify storage (child.items.map Item.action)

def closeBody {locals : Bindings} {active : List String} {offset : Nat}
    {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (spanClosed : exprClosed
      (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value = true)
    (fieldsClosed : resourceClosed specs globals locals name gadget args = true)
    (child : Block timing gadgets globals specs extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body)
    (proof : LocalProof timing (envOf globals) (callFields specs globals locals name gadget args)
      name (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args)
      (child.groups.flatMap CertifiedGroup.ops) (child.items.map Item.action)) :
    Option (Block timing gadgets globals specs extra locals active offset (.call name args time)) := do
  match named : GadgetServiceSpec.readProfile (callFields specs globals locals name gadget args) name with
  | none => none
  | some profile =>
    if admitted : parentFits child.groups
        ⟨SourceCompletion.start globals locals offset time,
          SourceCompletion.start globals locals offset time +
            SourceCompletion.span globals locals gadget args, profile⟩ = true then
      some ⟨[composed child.groups _ admitted], [itemOfProof proof],
        .call fresh found closed spanClosed fieldsClosed child.layout named admitted proof⟩
    else none

private structure TripBlock (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : Specifications) (extra : MachineContract.Axis → SysOp → Nat)
    (locals : Bindings) (active : List String) (offset : Nat) (binder : String)
    (first step : Nat) (body : SysProg) (indices : List Nat) where
  groups : Groups timing globals extra
  items : List (Item timing (envOf globals))
  trips : Trips timing gadgets globals specs extra locals active offset binder first step body
    indices groups items

private def collectTrips {locals : Bindings} {active : List String} {offset : Nat}
    {binder : String} {first step : Nat} {body : SysProg}
    (get : (j : Nat) → Option (Block timing gadgets globals specs extra
      ((binder, first + j) :: locals) active (offset + j * step) body)) :
    (indices : List Nat) → Option (TripBlock timing gadgets globals specs extra
      locals active offset binder first step body indices)
  | [] => some ⟨[], [], .nil⟩
  | j :: js => do
      let head ← get j
      let tail ← collectTrips get js
      return ⟨head.groups ++ tail.groups, head.items ++ tail.items, .cons head.layout tail.trips⟩

def assemble (proved : Regions timing gadgets globals specs extra)
    (families : LocalFamilies timing gadgets globals specs extra) :
    Nat → Regions timing gadgets globals specs extra
  | 0 => fun _ _ _ _ ↦ none
  | fuel + 1 => fun locals active offset program ↦
    (proved locals active offset program).orElse (fun _ ↦ do
      match program with
      | .skip => return ⟨[], [], .skip⟩
      | .guard _ _ => none
      | .op op =>
          if closed : opClosed (locals ++ globals) op = true then
            return ⟨[PrimitiveServiceGroups.group timing (envOf globals) extra
              (instantiateOp (locals ++ globals) offset op)],
              [.primitive (instantiateOp (locals ++ globals) offset op)], .op closed⟩
          else none
      | .seq a b =>
          return (← assemble proved families fuel locals active offset a).seq
            (← assemble proved families fuel locals active offset b)
      | .forRange binder lo hi period body =>
          if closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
              exprClosed (locals ++ globals) period.value) = true then do
            let trips ← collectTrips (fun j ↦ assemble proved families fuel
              ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals) active
              (offset + j * period.toNs (envOf (locals ++ globals))) body)
              (List.range (hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals))))
            return ⟨trips.groups, trips.items, .loop closed trips.trips⟩
          else none
      | .call name args time =>
          if fresh : active.contains name = false then
            match found : gadgets.find? (fun g ↦ g.name == name) with
            | none => none
            | some gadget =>
              if closed : (args.length == gadget.formals.length &&
                  args.all (exprClosed (locals ++ globals)) &&
                  exprClosed (locals ++ globals) time.value) = true then
                if spanClosed : exprClosed
                    (SourceCompletion.arguments globals locals gadget args ++ globals)
                    gadget.span.value = true then
                  if fieldsClosed : resourceClosed specs globals locals name gadget args = true then do
                    let child ← assemble proved families fuel
                      (SourceCompletion.arguments globals locals gadget args) (name :: active)
                      (SourceCompletion.start globals locals offset time) gadget.body
                    let proof ← families locals active offset name args time gadget child
                    closeBody fresh found closed spanClosed fieldsClosed child proof
                  else none
                else none
              else none
          else none)

/-- Reuse does not inspect or execute the local body, even if the fallback family refuses. -/
theorem assemble_hit (proved : Regions timing gadgets globals specs extra)
    (families : LocalFamilies timing gadgets globals specs extra)
    {locals : Bindings} {active : List String} {offset fuel : Nat} {program : SysProg}
    {block : Block timing gadgets globals specs extra locals active offset program}
    (hit : proved locals active offset program = some block) :
    assemble proved families (fuel + 1) locals active offset program = some block := by
  simp only [assemble, hit, Option.orElse_some]

#verify_clean checkedLocal
#verify_clean closeBody
#verify_clean assemble
#verify_clean assemble_hit
end FormalRV.QParamSpecSys.ParametricCallAssembly
