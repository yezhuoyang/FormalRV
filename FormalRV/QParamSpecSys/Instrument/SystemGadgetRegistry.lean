import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSummary

/-! Proof-carrying opaque gadget lookup. Entries may describe arbitrary argument families;
their accept predicate is accompanied by a successful contract for every accepted instance.
The existing source audit checks call occurrences without traversing callee implementations. -/
namespace FormalRV.QParamSpecSys.SystemGadgetRegistry

set_option autoImplicit false

open FormalRV.QParamPPM.Instrument FormalRV.System.SysProg SystemInstrument
open SystemInstrumentTransport SystemInstrumentSummary SystemInstrumentConservation

variable {α : Type*} {leaf : Leaf α} {gadgets : List SysGadget}
  {globals : Materialize.Bindings} {fuel : Nat}

structure Entry (leaf : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) where
  name : String
  accepts : List Nat → Nat → Bool
  summary : List Nat → Nat → Summary α
  sound : ∀ args offset, accepts args offset = true →
    Realizes (dispatch leaf gadgets globals fuel name args offset) (summary args offset)

def lookup : List (Entry leaf gadgets globals fuel) → String → List Nat → Nat → Option (Summary α)
  | [], _, _, _ => none
  | entry :: rest, name, args, offset =>
      if entry.name == name && entry.accepts args offset then some (entry.summary args offset)
      else lookup rest name args offset

theorem lookup_sound (entries : List (Entry leaf gadgets globals fuel))
    (name : String) (args : List Nat) (offset : Nat) (summary : Summary α)
    (found : lookup entries name args offset = some summary) :
    Realizes (dispatch leaf gadgets globals fuel name args offset) summary := by
  induction entries with
  | nil => cases found
  | cons entry rest ih =>
    simp only [lookup] at found
    split at found
    next accepted =>
      simp only [Bool.and_eq_true, beq_iff_eq] at accepted
      cases Option.some.inj found
      rw [← accepted.1]
      exact entry.sound args offset accepted.2
    next rejected => exact ih found

def calls (entries : List (Entry leaf gadgets globals fuel)) : Calls α := fun name args offset ↦
  match lookup entries name args offset with
  | none => fun _ ↦ .error (.missingGadget name)
  | some summary => asStep summary

def check (entries : List (Entry leaf gadgets globals fuel)) (env : Environment)
    (offset : Nat) (program : SysProg) : Bool :=
  SystemInstrumentAudit.check (fun _ _ _ ↦ true)
    (fun name args start ↦ (lookup entries name args start).isSome) env offset program

theorem requirements (entries : List (Entry leaf gadgets globals fuel))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : check entries env offset program = true) :
    SystemInstrumentTransport.Requirements id leaf leaf (dispatch leaf gadgets globals fuel)
      (calls entries) env offset program := by
  apply SystemInstrumentAudit.requirements id leaf leaf _ _ (fun _ _ _ ↦ true)
    (fun name args start ↦ (lookup entries name args start).isSome)
    (fun _ _ _ _ ↦ FormalRV.Compile.SystemNativeAgreement.self_transport _)
    _ env offset program accepted
  intro name args start good
  have found := (Option.some_get good).symm
  unfold calls
  rw [found]
  exact transports (lookup_sound entries name args start _ found)

theorem execute (entries : List (Entry leaf gadgets globals fuel))
    (env : Environment) (offset : Nat) (program : SysProg)
    (accepted : check entries env offset program = true) :
    SystemInstrument.execute leaf gadgets globals fuel env offset program =
      run leaf (calls entries) env offset program := by
  rw [execute_eq_run_dispatch]
  funext state
  have proof := run_scoped id leaf leaf _ _ env offset program
    (requirements entries env offset program accepted) state
  rw [FormalRV.Compile.SystemNativeAgreement.result_id] at proof
  exact proof

#verify_clean lookup_sound
#verify_clean requirements
#verify_clean execute

end FormalRV.QParamSpecSys.SystemGadgetRegistry
