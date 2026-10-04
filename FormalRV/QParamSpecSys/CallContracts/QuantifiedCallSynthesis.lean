import FormalRV.QParamSpecSys.CallContracts.SymbolicCallContract

/-!
Automatic mixed source assembly using universally quantified local gadget contracts. Unlike
fixed-trace transport, a provider may change work, private memory, instructions and time with
the actual call parameters. Failed recognition/admission refuses the call; there is no fallback
to a physical or opaque-memory interpreter. Providers remain responsible for their local proofs.
-/
namespace FormalRV.QParamSpecSys.QuantifiedCallSynthesis
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open SymbolicCallContract
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}

structure Request (gadgets : List SysGadget) (globals : Bindings) (name : String)
    (locals : Bindings) (active : List String) (offset : Nat) (args : List IdxExpr) (time : Time)
    where
  gadget : SysGadget
  fresh : active.contains name = false
  found : gadgets.find? (fun g ↦ g.name == name) = some gadget
  closed : (args.length == gadget.formals.length &&
    args.all (exprClosed (locals ++ globals)) &&
    exprClosed (locals ++ globals) time.value) = true
  spanClosed : exprClosed
    (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value = true

structure Family (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : MachineContract.Axis → SysOp → Nat) where
  name : String
  prove : (locals : Bindings) → (active : List String) → (offset : Nat) →
    (args : List IdxExpr) → (time : Time) →
    (request : Request gadgets globals name locals active offset args time) →
    (child : Block timing gadgets globals fields extra
      (SourceCompletion.arguments globals locals request.gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) request.gadget.body) →
    Option (Contract child)

def Family.instantiate (family : Family timing gadgets globals fields extra)
    (buildBody : ProvenRegions timing gadgets globals fields extra)
    (locals : Bindings) (active : List String) (offset : Nat)
    (args : List IdxExpr) (time : Time) :
    Option (Block timing gadgets globals fields extra locals active offset
      (.call family.name args time)) := do
  if fresh : active.contains family.name = false then
    match found : gadgets.find? (fun g ↦ g.name == family.name) with
    | none => none
    | some gadget =>
      if closed : (args.length == gadget.formals.length &&
          args.all (exprClosed (locals ++ globals)) &&
          exprClosed (locals ++ globals) time.value) = true then
        if spanClosed : exprClosed
            (SourceCompletion.arguments globals locals gadget args ++ globals)
            gadget.span.value = true then
          let child ← buildBody (SourceCompletion.arguments globals locals gadget args)
            (family.name :: active) (SourceCompletion.start globals locals offset time) gadget.body
          let contract ← family.prove locals active offset args time
            ⟨gadget, fresh, found, closed, spanClosed⟩ child
          return closeProved fresh found closed spanClosed child contract
        else none
      else none
  else none

def regions (families : List (Family timing gadgets globals fields extra))
    (buildBody : ProvenRegions timing gadgets globals fields extra) :
    ProvenRegions timing gadgets globals fields extra :=
  fun locals active offset program ↦ match families, program with
  | [], _ => none
  | family :: rest, .call name args time =>
    if equal : name = family.name then
      (equal.symm ▸ family.instantiate buildBody locals active offset args time).orElse
        (fun _ ↦ regions rest buildBody locals active offset (.call name args time))
    else regions rest buildBody locals active offset (.call name args time)
  | _ :: _, _ => none

/-- Supplied regions may assemble a symbolic loop by theorem instead of enumerating its trips. -/
def assemble (families : List (Family timing gadgets globals fields extra))
    (proved : ProvenRegions timing gadgets globals fields extra) :
    Nat → ProvenRegions timing gadgets globals fields extra
  | 0 => fun _ _ _ _ ↦ none
  | fuel + 1 => fun locals active offset program ↦
    compileUsing timing gadgets globals fields extra
      (fun ls stack base node ↦ (proved ls stack base node).orElse (fun _ ↦
        regions families (assemble families proved fuel) ls stack base node))
      (fuel + 1) locals active offset program

theorem assemble_hit (families : List (Family timing gadgets globals fields extra))
    (proved : ProvenRegions timing gadgets globals fields extra)
    {locals : Bindings} {active : List String} {offset fuel : Nat} {program : SysProg}
    {block : Block timing gadgets globals fields extra locals active offset program}
    (hit : proved locals active offset program = some block) :
    assemble families proved (fuel + 1) locals active offset program = some block := by
  unfold assemble
  apply compileUsing_hit
  simp [hit]

#verify_clean Family.instantiate
#verify_clean regions
#verify_clean assemble
#verify_clean assemble_hit
end FormalRV.QParamSpecSys.QuantifiedCallSynthesis
