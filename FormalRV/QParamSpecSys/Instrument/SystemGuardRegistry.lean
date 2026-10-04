import FormalRV.QParamSpecSys.Instrument.SystemGuardProgram

/-! Bind each opaque guard contract to the actual gadget lookup, arity and lexical environment.
Nesting fuel decreases only at calls. The general source builder can consume a saved family
instead of this finite inference routine; both produce the same indexed contract type.
-/
namespace FormalRV.QParamSpecSys.SystemGuardRegistry
open FormalRV.System.SysProg FormalRV.QParamSys.Parser
open SystemInstrument SystemInstrumentTrace SystemGuardProgram
set_option autoImplicit false

def Admitted (timing : SysParams) (gadgets : List SysGadget) (globals : Materialize.Bindings) :
    Nat → Callees
  | 0 => fun _ _ _ ↦ False
  | fuel + 1 => fun name args start ↦
    ∃ gadget, gadgets.find? (fun entry ↦ entry.name == name) = some gadget ∧
      args.length = gadget.formals.length ∧
      ∃ after, Nonempty (Plan timing (Admitted timing gadgets globals fuel)
        (Materialize.envOf (gadget.formals.zip args ++ globals)) start [] gadget.body after)

def infer (timing : SysParams) (gadgets : List SysGadget) (globals : Materialize.Bindings) :
    (fuel : Nat) → (name : String) → (args : List Nat) → (start : Nat) →
      Option (PLift (Admitted timing gadgets globals fuel name args start))
  | 0, _, _, _ => none
  | fuel + 1, name, args, start =>
    match found : gadgets.find? (fun entry ↦ entry.name == name) with
    | none => none
    | some gadget =>
      if arity : args.length = gadget.formals.length then do
        let ⟨after, localProof⟩ ← SystemGuardProgram.build timing
          (Admitted timing gadgets globals fuel) (infer timing gadgets globals fuel)
          (Materialize.envOf (gadget.formals.zip args ++ globals)) start [] gadget.body
        return ⟨⟨gadget, found, arity, after, ⟨localProof⟩⟩⟩
      else none

def file (timing : SysParams) (input : SysFile) (fuel : Nat) :=
  SystemGuardProgram.build timing (Admitted timing input.gadgets input.witness fuel)
    (infer timing input.gadgets input.witness fuel) input.env 0 [] input.body

/-- The dispatcher receives a checked body at the exact argument valuation and absolute start.
Caller-local loop variables cannot leak into the callee environment.
-/
theorem local_body {timing : SysParams} {gadgets : List SysGadget}
    {globals : Materialize.Bindings} {fuel : Nat} {name : String} {args : List Nat} {start : Nat}
    (proved : Admitted timing gadgets globals (fuel + 1) name args start) :
    ∃ gadget, gadgets.find? (fun entry ↦ entry.name == name) = some gadget ∧
      args.length = gadget.formals.length ∧
      ∃ after, Nonempty (Plan timing (Admitted timing gadgets globals fuel)
        (Materialize.envOf (gadget.formals.zip args ++ globals)) start [] gadget.body after) :=
  proved

theorem no_fuel {timing : SysParams} {gadgets : List SysGadget}
    {globals : Materialize.Bindings} {name : String} {args : List Nat} {start : Nat} :
    ¬ Admitted timing gadgets globals 0 name args start := id

theorem missing_refused (timing : SysParams) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (name : String) (args : List Nat) (start : Nat)
    (missing : gadgets.find? (fun entry ↦ entry.name == name) = none) :
    infer timing gadgets globals fuel name args start = none := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    unfold infer
    split <;> simp_all

#verify_clean infer
#verify_clean file
#verify_clean local_body
#verify_clean no_fuel
#verify_clean missing_refused
end FormalRV.QParamSpecSys.SystemGuardRegistry
