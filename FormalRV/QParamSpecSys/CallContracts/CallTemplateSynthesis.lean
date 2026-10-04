import FormalRV.QParamSpecSys.CallContracts.IdentityInference

/-! Automatically specialize supplied local gadget proofs at actual caller parameters.
Finite source assembly supplies the target body; checked identity inference supplies all
renaming equations. Unsupported work or time changes are refused, not silently re-proved.
-/
namespace FormalRV.QParamSpecSys.CallTemplateSynthesis
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open CallContractAssembly GadgetServices
set_option autoImplicit false

structure Template (timing : SysParams) (fields : List (String × Nat)) where
  name : String
  env : String → Nat
  start : Nat
  finish : Nat
  ops : List SysOp
  actions : List CallMemory.Action
  proof : LocalProof timing env fields name start finish ops actions

/-- Register a previously proved local contract with all its indexed inputs intact. -/
def Template.ofProof {timing : SysParams} {fields : List (String × Nat)}
    {env : String → Nat} {name : String} {start finish : Nat}
    {ops : List SysOp} {actions : List CallMemory.Action}
    (proof : LocalProof timing env fields name start finish ops actions) : Template timing fields :=
  ⟨name, env, start, finish, ops, actions, proof⟩

/-- Check one seed implementation using the canonical interpreters. Later specializations
use `instantiate` and transport this proof instead of checking their own lifetime executions. -/
def seed (timing : SysParams) (fields : List (String × Nat)) (env : String → Nat)
    (name : String) (start finish : Nat) (ops : List SysOp) (actions : List CallMemory.Action) :
    Option (Template timing fields) := do
  let storage ← CallLifetimeContract.certify timing env fields name start finish ops
  return Template.ofProof (← LocalProof.certify storage actions)

/-- Registration reuses exactly the template that canonical seed admission would produce. -/
theorem seed_eq {timing : SysParams} {fields : List (String × Nat)}
    (template : Template timing fields) :
    seed timing fields template.env template.name template.start template.finish
      template.ops template.actions = some template := by
  unfold seed
  rw [CallLifetimeContract.certify_eq template.proof.storage]
  change (LocalProof.certify template.proof.storage template.actions).bind
    (fun proof ↦ some (Template.ofProof proof)) = some template
  rw [LocalProof.certify_eq template.proof]
  cases template
  rfl

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}

def instantiate (template : Template timing fields)
    (buildBody : ProvenRegions timing gadgets globals fields extra)
    (locals : Bindings) (active : List String) (offset : Nat)
    (args : List IdxExpr) (time : Time) :
    Option (Block timing gadgets globals fields extra locals active offset
      (.call template.name args time)) := do
  if fresh : active.contains template.name = false then
    match found : gadgets.find? (fun g ↦ g.name == template.name) with
    | none => none
    | some gadget =>
      if closed : (args.length == gadget.formals.length &&
          args.all (exprClosed (locals ++ globals)) &&
          exprClosed (locals ++ globals) time.value) = true then
        let child ← buildBody (SourceCompletion.arguments globals locals gadget args)
          (template.name :: active) (SourceCompletion.start globals locals offset time) gadget.body
        let proof ← IdentityInference.reuse template.proof (envOf globals)
          (child.groups.flatMap CertifiedGroup.ops) child.actions
        if begins : template.start = SourceCompletion.start globals locals offset time then
          if ends : template.finish = SourceCompletion.start globals locals offset time +
              SourceCompletion.span globals locals gadget args then
            CallContractAssembly.closeBody fresh found closed child
              (by simpa only [begins, ends] using proof)
          else none
        else none
      else none
  else none

def regions (templates : List (Template timing fields))
    (buildBody : ProvenRegions timing gadgets globals fields extra) :
    ProvenRegions timing gadgets globals fields extra :=
  fun locals active offset program ↦ match templates, program with
  | [], _ => none
  | template :: rest, .call name args time =>
    if equal : name = template.name then
      (equal.symm ▸ instantiate template buildBody locals active offset args time).orElse
        (fun _ ↦ regions rest buildBody locals active offset (.call name args time))
    else regions rest buildBody locals active offset (.call name args time)
  | _ :: _, _ => none

/-- Finite mixed nesting specializes matching templates and assembles primitive/loop bodies.
There is no fallback to a callee lifetime or opaque-memory interpreter. -/
def assemble (templates : List (Template timing fields)) :
    Nat → ProvenRegions timing gadgets globals fields extra
  | 0 => fun _ _ _ _ ↦ none
  | fuel + 1 => fun locals active offset program ↦
    compileUsing timing gadgets globals fields extra
      (regions templates (assemble templates fuel)) (fuel + 1) locals active offset program

theorem source_exact (templates : List (Template timing fields))
    {fuel : Nat} {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    {block : Block timing gadgets globals fields extra locals active offset program}
    (_accepted : assemble templates fuel locals active offset program = some block) :
    Expands gadgets globals locals active offset program
      (block.groups.flatMap CertifiedGroup.ops) :=
  block.layout.expands

#verify_clean seed
#verify_clean Template.ofProof
#verify_clean seed_eq
#verify_clean instantiate
#verify_clean regions
#verify_clean assemble
#verify_clean source_exact
end FormalRV.QParamSpecSys.CallTemplateSynthesis
