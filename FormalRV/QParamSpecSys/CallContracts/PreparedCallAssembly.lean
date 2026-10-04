import FormalRV.QParamSpecSys.CallContracts.StaticCallSafety
import FormalRV.QParamSpecSys.CallContracts.ResolvedCallFamily
import FormalRV.QParamSpecSys.CallContracts.PreparedSummary

/-! Use a gadget's prepared body and proved service envelope directly at a call site.
The caller neither constructs a second child body nor evaluates parentFits on its children.
Stack admission traverses source definitions, checking each loop body once regardless of count.
-/
namespace FormalRV.QParamSpecSys.PreparedCallAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open ResolvedCallFamily GadgetServices SymbolicCallContract
set_option autoImplicit false

structure Prepared (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : MachineContract.Axis → SysOp → Nat)
    (gadget : SysGadget) (arguments : Bindings) (start : Nat) where
  implementation : Implementation timing gadgets globals fields extra gadget arguments start
  profile : Profile
  named : GadgetServiceSpec.readProfile fields gadget.name = some profile
  admitted : ReservationAdmission.parentFits implementation.block.groups
    ⟨start, start + gadget.span.toNs (envOf (arguments ++ globals)), profile⟩ = true
  summary : CallMemory.Summary
  exactSummary : summary = memorySummary implementation.proof.storage implementation.proof.memory

structure Provider (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : MachineContract.Axis → SysOp → Nat) where
  gadget : SysGadget
  found : gadgets.find? (fun g ↦ g.name == gadget.name) = some gadget
  prepare : (arguments : Bindings) → (start : Nat) →
    Option (Prepared timing gadgets globals fields extra gadget arguments start)

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}

def Provider.instantiate (provider : Provider timing gadgets globals fields extra)
    (stackFuel : Nat) (locals : Bindings) (active : List String) (offset : Nat)
    (args : List IdxExpr) (time : Time) :
    Option (Block timing gadgets globals fields extra locals active offset
      (.call provider.gadget.name args time)) := do
  if fresh : active.contains provider.gadget.name = false then
    if closed : (args.length == provider.gadget.formals.length &&
        args.all (exprClosed (locals ++ globals)) &&
        exprClosed (locals ++ globals) time.value) = true then
      if _spanClosed : exprClosed
          (SourceCompletion.arguments globals locals provider.gadget args ++ globals)
          provider.gadget.span.value = true then
        if safe : StaticCallSafety.check gadgets stackFuel
            (provider.gadget.name :: active) provider.gadget.body = true then
          let ready ← provider.prepare
            (SourceCompletion.arguments globals locals provider.gadget args)
            (SourceCompletion.start globals locals offset time)
          let child := StaticCallSafety.rebase ready.implementation.block
            (StaticCallSafety.check_sound safe)
          return closeSummary fresh provider.found closed child
            ⟨ready.implementation.proof, ready.profile, ready.named, ready.admitted⟩
            ready.summary ready.exactSummary
        else none
      else none
    else none
  else none

def regions (providers : List (Provider timing gadgets globals fields extra)) (stackFuel : Nat) :
    ProvenRegions timing gadgets globals fields extra :=
  fun locals active offset program ↦ match providers, program with
    | [], _ => none
    | provider :: rest, .call name args time =>
        if equal : name = provider.gadget.name then
          (equal.symm ▸ provider.instantiate stackFuel locals active offset args time).orElse
            (fun _ ↦ regions rest stackFuel locals active offset (.call name args time))
        else regions rest stackFuel locals active offset (.call name args time)
    | _ :: _, _ => none

def assemble (providers : List (Provider timing gadgets globals fields extra)) (stackFuel : Nat)
    (proved : ProvenRegions timing gadgets globals fields extra) (sourceFuel : Nat) :
    ProvenRegions timing gadgets globals fields extra :=
  compileUsing timing gadgets globals fields extra
    (fun locals active offset program ↦ (proved locals active offset program).orElse
      (fun _ ↦ regions providers stackFuel locals active offset program)) sourceFuel

#verify_clean Provider.instantiate
#verify_clean regions
#verify_clean assemble
end FormalRV.QParamSpecSys.PreparedCallAssembly
