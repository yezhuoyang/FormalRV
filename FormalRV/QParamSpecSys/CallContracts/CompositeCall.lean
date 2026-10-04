import FormalRV.QParamSpecSys.CallContracts.CallProofFamilies

/-! Assemble composite calls from separately proved children. All admission is delegated to
the canonical checkers and Layout.call; supplied leaf implementations are never reopened.
The fallback still checks the composite's flattened lifetime trace once at construction.
-/
namespace FormalRV.QParamSpecSys.CompositeCall
open FormalRV.System.SysProg FormalRV.QEC.Parametric SourceServices Materialize
open GadgetServices ReservationAdmission
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {locals : Bindings} {active : List String} {offset : Nat}
  {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}

/-- Seal an already assembled body using the same full-call obligations as source admission. -/
def closeBody
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body) :
    Option (Block timing gadgets globals fields extra locals active offset (.call name args time)) := do
  if !(exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals)
      gadget.span.value) then none else
    match named : GadgetServiceSpec.readProfile fields name with
    | none => none
    | some profile =>
      let start := SourceCompletion.start globals locals offset time
      let parent : Reservation :=
        ⟨start, start + SourceCompletion.span globals locals gadget args, profile⟩
      if admitted : parentFits child.groups parent then
        let storage ← CallLifetimeContract.certify timing (envOf globals) fields
          name parent.startNs parent.finishNs (child.groups.flatMap CertifiedGroup.ops)
        let memory ← CallMemory.certify timing (envOf globals) child.actions
          (localInputs (envOf globals) (child.groups.flatMap CertifiedGroup.ops))
        if memoryBound : memory.final.peak ≤ storage.budget.qubits then
          if physicalBound : storage.ledger.peak ≤ memory.final.peak then
            if memoryReturns : (memory.final.outside.live.map Lifetimes.Lease.key).Perm
                (storage.ledger.live.map Lifetimes.Lease.key) then
              return ⟨[composed child.groups parent admitted], [.call (memorySummary storage memory)],
                .call (group := composed child.groups parent admitted)
                  fresh found closed child.layout named rfl rfl rfl admitted
                  storage memory memoryBound physicalBound memoryReturns,
                .cons (.call (composed child.groups parent admitted) name child.actions
                  storage memory physicalBound) .nil⟩
            else none
          else none
        else none
      else none

/-- Resolve a call in its exact caller scope, and request only its body from the supplied builder. -/
def certify (buildBody : ProvenRegions timing gadgets globals fields extra)
    (locals : Bindings) (active : List String) (offset : Nat)
    (name : String) (args : List IdxExpr) (time : Time) :
    Option (Block timing gadgets globals fields extra locals active offset (.call name args time)) := do
  if fresh : active.contains name = false then
    match found : gadgets.find? (fun g ↦ g.name == name) with
    | none => none
    | some gadget =>
      if closed : (args.length == gadget.formals.length &&
          args.all (exprClosed (locals ++ globals)) &&
          exprClosed (locals ++ globals) time.value) = true then
        let child ← buildBody (SourceCompletion.arguments globals locals gadget args)
          (name :: active) (SourceCompletion.start globals locals offset time) gadget.body
        closeBody fresh found closed child
      else none
  else none

/-- Finite mixed nesting reuses supplied proofs first, then composes unknown parents.
Fuel limits source/call depth; a hit never evaluates the fallback builder. -/
def assemble (proved : ProvenRegions timing gadgets globals fields extra) :
    Nat → ProvenRegions timing gadgets globals fields extra
  | 0 => fun _ _ _ _ ↦ none
  | fuel + 1 => fun locals active offset program ↦
    compileUsing timing gadgets globals fields extra
      (fun ls stack base node ↦ (proved ls stack base node).orElse (fun _ ↦
        match node with
        | .call name args time => certify (assemble proved fuel) ls stack base name args time
        | _ => none))
      (fuel + 1) locals active offset program

/-- Leaf or parent registration bypasses every fallback admission check at reuse sites. -/
theorem assemble_hit (proved : ProvenRegions timing gadgets globals fields extra)
    {locals : Bindings} {active : List String} {offset fuel : Nat} {program : SysProg}
    {block : Block timing gadgets globals fields extra locals active offset program}
    (hit : proved locals active offset program = some block) :
    assemble proved (fuel + 1) locals active offset program = some block := by
  unfold assemble
  apply compileUsing_hit
  simp [hit]

theorem source_exact (proved : ProvenRegions timing gadgets globals fields extra)
    {fuel : Nat} {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    {block : Block timing gadgets globals fields extra locals active offset program}
    (_accepted : assemble proved fuel locals active offset program = some block) :
    Expands gadgets globals locals active offset program (block.groups.flatMap CertifiedGroup.ops) :=
  block.layout.expands

#verify_clean closeBody
#verify_clean certify
#verify_clean assemble
#verify_clean assemble_hit
#verify_clean source_exact
end FormalRV.QParamSpecSys.CompositeCall
