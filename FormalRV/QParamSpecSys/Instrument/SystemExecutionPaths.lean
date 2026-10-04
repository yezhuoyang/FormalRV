import FormalRV.QParamSpecSys.Instrument.SystemPotentialSSA

/-! Infer the guarded call-language table from the actual gadget declarations and executor
fuel. Languages are predicates, so loops and independent branch choices are not enumerated.
Unknown, arity-invalid and exhausted calls have no successful paths. The existing executor
and potential-inventory theorems remain the semantic references.
-/
namespace FormalRV.QParamSpecSys.SystemExecutionPaths
open List
open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentPaths SystemInstrumentTrace SystemInstrumentConservation
set_option autoImplicit false

def language (gadgets : List SysGadget) (globals : Materialize.Bindings) :
    Nat → Environment → Nat → SysProg → Language
  | 0, env, offset, program => paths (fun _ _ _ _ ↦ False) env offset program
  | fuel + 1, env, offset, program =>
      paths (fun name args start ↦
        match gadgets.find? (fun gadget ↦ gadget.name == name) with
        | none => fun _ ↦ False
        | some gadget =>
          if args.length = gadget.formals.length then
            language gadgets globals fuel
              (Materialize.envOf (gadget.formals.zip args ++ globals)) start gadget.body
          else fun _ ↦ False) env offset program

/-- Actual successful execution outputs belong to the inferred source language, with no
caller-supplied call table or successful-execution assumption built into its definition. -/
theorem produces {α : Type*} (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) :
    Produces (language gadgets globals fuel env offset program)
      (execute (leaf original) gadgets globals fuel env offset program) := by
  induction fuel generalizing env offset program with
  | zero =>
      apply run_produces
      intro name args start state outputs success
      cases success
  | succ fuel ih =>
      apply run_produces
      intro name args start
      cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
      | none => intro state outputs success; cases success
      | some gadget =>
          by_cases arity : args.length = gadget.formals.length
          · simpa only [found, if_pos arity] using ih
              (Materialize.envOf (gadget.formals.zip args ++ globals)) start gadget.body
          · intro state outputs success
            simp only [if_neg arity] at success
            cases success

/-- The linear potential inventory covers every inferred guarded path. It is not an
executable branch union and cannot supply a lifetime or protocol return state. -/
theorem sublist_inventory (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg)
    (events : List Event) (permitted : language gadgets globals fuel env offset program events) :
    events <+ SystemPotentialSSA.executionInventory gadgets globals fuel env offset program := by
  induction fuel generalizing env offset program events with
  | zero =>
      exact SystemPotentialSSA.paths_sublist _ _ (fun _ _ _ _ h ↦ False.elim h)
        env offset program events permitted
  | succ fuel ih =>
      apply SystemPotentialSSA.paths_sublist _ _ _ env offset program events permitted
      intro name args start trace allowed
      cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
      | none => simp only [found] at allowed
      | some gadget =>
          by_cases arity : args.length = gadget.formals.length
          · simp only [found, if_pos arity] at allowed ⊢
            exact ih _ _ _ trace allowed
          · simp only [found, if_neg arity] at allowed

/-- Exact reification and historical SSA can be proved once for the potential inventory. -/
theorem reified_path (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (fuel : Nat) (env later : Environment) (offset : Nat) (program : SysProg)
    (raw : List SysOp)
    (inventory : Reifies
      (SystemPotentialSSA.executionInventory gadgets globals fuel env offset program) raw)
    (checked : WholeTraceSSA.check later raw = true)
    (events : List Event) (permitted : language gadgets globals fuel env offset program events) :
    ∃ ops, Reifies events ops ∧ ops <+ raw ∧ WholeTraceSSA.check later ops = true := by
  obtain ⟨ops, reified, selected⟩ := SystemPotentialSSA.reifies_sublist inventory
    (sublist_inventory gadgets globals fuel env offset program events permitted)
  exact ⟨ops, reified, selected, SystemPotentialSSA.subtrace_checked later selected checked⟩

#verify_clean produces
#verify_clean sublist_inventory
#verify_clean reified_path
end FormalRV.QParamSpecSys.SystemExecutionPaths
