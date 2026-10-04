import FormalRV.QParamSpecSys.Instrument.SystemPotentialSSA

/-! Exact automatic reification of the potential source inventory. It visits a guard body
once and never enumerates Boolean paths. The resulting operations are for interface/SSA
analysis only: they are not a physical execution certificate or a union of return states.
-/
namespace FormalRV.QParamSpecSys.PotentialInventoryAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentPaths SystemInstrumentTrace SystemPotentialSSA
set_option autoImplicit false

structure Reified (events : List Event) where
  ops : List SysOp
  exact : Reifies events ops

def Reified.append {a b : List Event} (first : Reified a) (second : Reified b) :
    Reified (a ++ b) := ⟨first.ops ++ second.ops, reifies_append first.exact second.exact⟩

theorem bind_environment (bindings : Bindings) (name : String) (value : Nat) :
    SystemInstrument.bind (envOf bindings) name value = envOf ((name, value) :: bindings) := by
  funext key
  by_cases same : key = name
  · subst key; simp [SystemInstrument.bind, envOf]
  · have other : name ≠ key := Ne.symm same
    have distinct : (name == key) = false := beq_eq_false_iff_ne.mpr other
    simp [SystemInstrument.bind, envOf, List.find?, same, distinct]

private def collect {α : Type} (events : α → List Event)
    (get : (index : α) → Option (Reified (events index))) :
    (indices : List α) → Option (Reified (indices.flatMap events))
  | [] => some ⟨[], .nil⟩
  | i :: indices => do return (← get i).append (← collect events get indices)

def walk (calls : CallInventory)
    (children : (name : String) → (args : List Nat) → (start : Nat) →
      Option (Reified (calls name args start))) (bindings : Bindings) (offset : Nat) :
    (program : SysProg) → Option (Reified (inventory calls (envOf bindings) offset program))
  | .skip => some ⟨[], .nil⟩
  | .op op =>
      if closed : opClosed bindings op = true then
        some ⟨[instantiateOp bindings offset op], .cons closed .nil⟩
      else none
  | .seq a b => do
      return (← walk calls children bindings offset a).append
        (← walk calls children bindings offset b)
  | .guard bands body =>
      if (bands.flatMap recordExprs).all (exprClosed bindings) then
        walk calls children bindings offset body
      else none
  | .forRange name lo hi period body =>
      if [lo, hi, period.value].all (exprClosed bindings) then
        collect (fun j ↦ inventory calls
          (SystemInstrument.bind (envOf bindings) name (lo.eval (envOf bindings) + j))
          (offset + j * period.toNs (envOf bindings)) body)
          (fun j ↦ by
            dsimp only
            rw [bind_environment]
            exact walk calls children ((name, lo.eval (envOf bindings) + j) :: bindings)
              (offset + j * period.toNs (envOf bindings)) body)
          (List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings)))
      else none
  | .call name args start =>
      if (start.value :: args).all (exprClosed bindings) then
        children name (args.map (fun arg ↦ arg.eval (envOf bindings)))
          (offset + start.toNs (envOf bindings))
      else none
termination_by program => sizeOf program

/-- The same call fuel and lexical argument snapshot as the instrument executor. Failed
calls are refused, even though their potential inventory contains no successful events. -/
def build (gadgets : List SysGadget) (globals : Bindings) :
    (fuel : Nat) → (bindings : Bindings) → (offset : Nat) → (program : SysProg) →
      Option (Reified (executionInventory gadgets globals fuel (envOf bindings) offset program))
  | 0, bindings, offset, program => walk (fun _ _ _ ↦ []) (fun _ _ _ ↦ none) bindings offset program
  | fuel + 1, bindings, offset, program =>
      walk (fun name args start ↦
        match gadgets.find? (fun gadget ↦ gadget.name == name) with
        | none => []
        | some gadget =>
          if args.length = gadget.formals.length then
            executionInventory gadgets globals fuel (envOf (gadget.formals.zip args ++ globals))
              start gadget.body
          else [])
        (fun name args start ↦ by
          cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
          | none => exact none
          | some gadget =>
              by_cases arity : args.length = gadget.formals.length
              · simp only [found, if_pos arity]
                exact build gadgets globals fuel (gadget.formals.zip args ++ globals) start gadget.body
              · exact none)
        bindings offset program

#verify_clean Reified.append
#verify_clean bind_environment
#verify_clean walk
#verify_clean build
end FormalRV.QParamSpecSys.PotentialInventoryAssembly
