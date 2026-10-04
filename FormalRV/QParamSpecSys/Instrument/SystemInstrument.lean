import FormalRV.QParamSpecSys.Instrument.RecordChannelSchedule
import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
Branch-sensitive execution of the existing SysProg syntax. Instrument.State, Result, collect,
follow and runIndices are reused. Guards evaluate grouped XOR selectors once, before entering
the body; a skipped body contributes exactly one unchanged branch. Calls receive evaluated
actuals and an absolute start, so local gadget proofs can remain opaque to their callers.

This is quantum/control semantics, not resource admission. The leaf algebra must interpret
actual physical instructions, including record writes. Scope, machine, ownership, decoding
readiness and guard-read costs remain separate obligations; no resource checker is bypassed.
-/

namespace FormalRV.QParamSpecSys.SystemInstrument

open FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument

abbrev Environment := String → Nat
abbrev Leaf (α : Type*) := Environment → Nat → SysOp → Step α
abbrev Calls (α : Type*) := String → List Nat → Nat → Step α

def parity (env : Environment) (records : RecordChannelSchedule.Records)
    (band : RecordBand) : Bool :=
  (Protocol.bandKeys env band).foldl
    (fun bit key ↦ Bool.xor bit (RecordChannelSchedule.read records key)) false

/-- A band is an XOR; multiple bands are a conjunction of those separate parities. -/
def selected (env : Environment) (bands : List RecordBand)
    (records : RecordChannelSchedule.Records) : Bool :=
  bands.all (parity env records)

def bind (env : Environment) (name : String) (value : Nat) : Environment :=
  fun other ↦ if other = name then value else env other

def run (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat) : SysProg → Step α
  | .skip, state => pureStep state
  | .op op, state => leaf env offset op state
  | .seq first second, state =>
      follow (run leaf calls env offset first state) (run leaf calls env offset second)
  | .guard bands body, state =>
      if selected env bands state.records then run leaf calls env offset body state
      else pureStep state
  | .forRange name lo hi period body, state =>
      let first := lo.eval env
      runIndices (fun j ↦ run leaf calls (bind env name (first + j))
        (offset + j * period.toNs env) body) (List.range (hi.eval env - first)) state
  | .call name args startAt, state =>
      calls name (args.map (fun arg ↦ arg.eval env)) (offset + startAt.toNs env) state

theorem guard_false (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (bands : List RecordBand) (body : SysProg) (state : State α)
    (skipped : selected env bands state.records = false) :
    run leaf calls env offset (.guard bands body) state = .ok [state] := by
  simp [run, skipped, pureStep]

theorem guard_true (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (bands : List RecordBand) (body : SysProg) (state : State α)
    (taken : selected env bands state.records = true) :
    run leaf calls env offset (.guard bands body) state = run leaf calls env offset body state := by
  simp [run, taken]

/-- Writes in the first child do not re-evaluate the enclosing guard before the second child. -/
theorem guard_entry_snapshot (leaf : Leaf α) (calls : Calls α) (env : Environment) (offset : Nat)
    (bands : List RecordBand) (first second : SysProg) (state : State α) :
    run leaf calls env offset (.guard bands (.seq first second)) state =
      if selected env bands state.records then
        follow (run leaf calls env offset first state) (run leaf calls env offset second)
      else .ok [state] := rfl

/-- Local instruction and opaque-call simulation contracts lift through every SysProg
constructor. -/
theorem run_contract (inv : State α → Prop) (left right : Leaf α) (ca cb : Calls α)
    (leaves : ∀ env offset op,
      StepContract inv (left env offset op) (right env offset op))
    (calls : ∀ name args offset, StepContract inv (ca name args offset) (cb name args offset))
    (env : Environment) (offset : Nat) (program : SysProg) :
    StepContract inv (run left ca env offset program) (run right cb env offset program) := by
  induction program generalizing env offset with
  | skip => exact pureStep_contract inv
  | op op => exact leaves env offset op
  | seq first second ihFirst ihSecond =>
    intro state valid
    exact follow_contract inv _ _ _ _ (ihFirst env offset state valid) (ihSecond env offset)
  | guard bands body ih =>
    intro state valid
    simp only [run]
    split
    · exact ih env offset state valid
    · exact pureStep_contract inv state valid
  | forRange name lo hi period body ih =>
    exact runIndices_contract inv _ _
      (fun j ↦ ih (bind env name (lo.eval env + j)) (offset + j * period.toNs env)) _
  | call name args startAt => exact calls name _ _

/-- Call fuel bounds nesting only. Formals shadow globals; caller-local loop names do not leak. -/
def execute (leaf : Leaf α) (gadgets : List SysGadget) (globals : Materialize.Bindings) :
    Nat → Environment → Nat → SysProg → Step α
  | 0, env, offset, program =>
      run leaf (fun name _ _ _ ↦ .error (.callFuel name)) env offset program
  | fuel + 1, env, offset, program =>
      run leaf (fun name args start state ↦
        match gadgets.find? (fun gadget ↦ gadget.name == name) with
        | none => .error (.missingGadget name)
        | some gadget =>
          if args.length = gadget.formals.length then
            execute leaf gadgets globals fuel
              (Materialize.envOf (gadget.formals.zip args ++ globals)) start gadget.body state
          else .error (.callArity name gadget.formals.length args.length)) env offset program

theorem execute_contract (inv : State α → Prop) (left right : Leaf α)
    (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (leaves : ∀ env offset op, StepContract inv (left env offset op) (right env offset op))
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg) :
    StepContract inv (execute left gadgets globals fuel env offset program)
      (execute right gadgets globals fuel env offset program) := by
  induction fuel generalizing env offset program with
  | zero =>
    apply run_contract inv left right _ _ leaves
    intro name args start state valid
    exact ⟨rfl, trivial⟩
  | succ fuel ih =>
    apply run_contract inv left right _ _ leaves
    intro name args start state valid
    split
    · exact ⟨rfl, trivial⟩
    · split
      · exact ih _ _ _ state valid
      · exact ⟨rfl, trivial⟩

#verify_clean guard_false
#verify_clean guard_true
#verify_clean guard_entry_snapshot
#verify_clean run_contract
#verify_clean execute_contract

end FormalRV.QParamSpecSys.SystemInstrument
