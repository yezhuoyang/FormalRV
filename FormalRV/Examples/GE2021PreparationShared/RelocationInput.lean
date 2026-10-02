import FormalRV.Examples.GE2021PreparationShared.RetainedRelocation

/-! Parse the readable parametric preparation control and check its exact syntax.
This source check preserves loops and the extraction library. It does not itself
establish expansion of the new caller into the transported implementation contract. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocationInput
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

sys_contract_text resource_source_text from
  "FormalRV/Examples/GE2021PreparationShared/relocated.sysprog"
sys_def_shared program from "FormalRV/Examples/GE2021PreparationShared/relocated.sysprog"
sys_public_resource_expressions expressions from
  "FormalRV/Examples/GE2021PreparationShared/relocated.sysprog"
sys_gadget_interfaces interfaces from
  "FormalRV/Examples/GE2021PreparationShared/relocated.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GE2021PreparationShared/relocated.sysprog"

def gadget := (program.gadgets.find? (fun g ↦ g.name == "prepareYReturn")).get (by rfl)
def declaration := (interfaces.find? (fun item ↦ item.1 == "prepareYReturn")).get (by rfl) |>.2
def fields := ParametricResourceSpec.evaluate EncoderInput.env expressions

def site (value : Site) : Site :=
  if value.reg == .anc then
    { value with
      idx := .add value.idx (.var "prep_abase")
      hi := value.hi.map (fun index ↦ .add index (.var "prep_abase")) }
  else value

def band (value : RecordBand) : RecordBand :=
  if value.reg == .syndrome then
    { value with
      base := .add value.base (.var "prep_sbase")
      hi := .add value.hi (.var "prep_sbase") }
  else value

def operation (op : SysOp) : SysOp :=
  { op with
    qubits := op.qubits.map site
    work := op.work.map site
    consumes := op.consumes.map site
    reads := op.reads.map band
    writes := op.writes.map band }

/-- Explicit transformation used only for this wrapper's one typed helper call.
Scalar counts, loop bounds/periods and operation timestamps are unchanged. -/
def body : SysProg → SysProg
  | .skip => .skip
  | .op op => .op (operation op)
  | .seq a b => .seq (body a) (body b)
  | .forRange binder lo hi period child => .forRange binder lo hi period (body child)
  | .guard reads child => .guard (reads.map band) (body child)
  | .call name args time =>
      if name == "surfaceRoundLogicalAncilla" then
        .call name (args.mapIdx (fun i arg ↦
          .add arg (.var (if i = 2 then "prep_sbase" else "prep_abase")))) time
      else .call name args time

theorem exact_body : gadget.body = body RetainedInput.gadget.body := by rfl

theorem helpers_unchanged : program.gadgets = Input.program.gadgets ++ [gadget] := by rfl

theorem same_machine : machineFields = Input.machineFields := by rfl

theorem formals : gadget.formals = ["prep_abase", "prep_sbase"] := by rfl

theorem public_interface (abase sbase : Nat) :
    declaration.instantiate (envOf [("prep_abase", abase), ("prep_sbase", sbase)]) =
      RetainedRelocation.declaration abase sbase := by
  change (⟨[], [⟨.anc, .lit abase, some (.lit (abase + 20384)), none⟩],
    [⟨.anc, .lit abase, some (.lit (abase + 728)), none⟩], .lit 1358, [], [],
    [{reg := .syndrome, base := .lit sbase, hi := .lit (sbase + 19655)}], [],
    [{reg := .syndrome, base := .lit sbase, hi := .lit (sbase + 19655)}]⟩ : GadgetInterfaceSpec.Declaration) =
    ⟨[], [⟨.anc, .lit (0 + abase), some (.lit (20384 + abase)), none⟩],
      [⟨.anc, .lit (0 + abase), some (.lit (728 + abase)), none⟩], .lit 1358, [], [],
      [{reg := .syndrome, base := .lit (0 + sbase), hi := .lit (19655 + sbase)}], [],
      [{reg := .syndrome, base := .lit (0 + sbase), hi := .lit (19655 + sbase)}]⟩
  simp only [Nat.zero_add, Nat.add_zero, Nat.add_comm]

theorem gadget_budget : AuthoredResourceSpec.readBudget fields "prepareYReturn_" =
    some (⟨1358, 11396320⟩ : AuthoredResourceSpec.Budget) := by rfl

theorem program_budget : AuthoredResourceSpec.readBudget fields =
    some (⟨1358, 22792727⟩ : AuthoredResourceSpec.Budget) := by rfl

theorem declared_lower :
    AuthoredResourceSpec.required fields "peak_qubits_min" = some 729 ∧
    AuthoredResourceSpec.required fields "runtime_ns_min" = some 19487000 := by
  exact ⟨rfl, rfl⟩

#verify_clean exact_body
#verify_clean helpers_unchanged
#verify_clean same_machine
#verify_clean formals
#verify_clean public_interface
#verify_clean gadget_budget
#verify_clean program_budget
#verify_clean declared_lower
end FormalRV.Examples.GE2021PreparationShared.RelocationInput
