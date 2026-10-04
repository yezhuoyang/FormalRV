import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Bind compact caller data to the canonical memory summary using saved local facts. Equality
transport preserves the original source layout and computational registry; no weaker summary
validator or separate caller semantics is introduced. -/
namespace FormalRV.QParamSpecSys.CallSummaryAssembly
open FormalRV.System.SysProg SourceServices Materialize
set_option autoImplicit false

theorem summary_eq {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (inputs privateKeys : List Lifetimes.Key) (peak : Nat) (outputs : List Lifetimes.Lease)
    (ports : localInputs env ops = inputs)
    (opened : (ops.flatMap (LifetimeFrame.opened env)).eraseDups = privateKeys)
    (memoryPeak : memory.final.peak = peak)
    (returned : CallLifetimeContract.retained (localInputs env ops) storage.ledger = outputs) :
    memorySummary storage memory = ⟨start, finish, inputs, privateKeys, peak - inputs.length,
      outputs⟩ := by
  unfold memorySummary
  rw [returned, memoryPeak, ports, opened]

def withActions {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {active : List String} {offset : Nat} {program : SysProg}
    (block : Block timing gadgets globals fields extra locals active offset program)
    (actions : List CallMemory.Action) (same : block.actions = actions) :
    Block timing gadgets globals fields extra locals active offset program :=
  ⟨block.groups, actions, same ▸ block.layout, same ▸ block.registry⟩

theorem withActions_eq {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {fields : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat} {active : List String}
    {offset : Nat} {program : SysProg}
    (block : Block timing gadgets globals fields extra locals active offset program)
    (actions : List CallMemory.Action) (same : block.actions = actions) :
    withActions block actions same = block := by
  cases same
  rfl

def withMemoryActions {timing : SysParams} {env : String → Nat}
    {original : List CallMemory.Action} {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env original inputs)
    (actions : List CallMemory.Action) (same : original = actions) :
    CallMemory.Certificate timing env actions inputs := same ▸ memory

theorem withMemoryActions_final {timing : SysParams} {env : String → Nat}
    {original : List CallMemory.Action} {inputs : List Lifetimes.Key}
    (memory : CallMemory.Certificate timing env original inputs)
    (actions : List CallMemory.Action) (same : original = actions) :
    (withMemoryActions memory actions same).final = memory.final := by
  cases same
  rfl

#verify_clean summary_eq
#verify_clean withActions
#verify_clean withActions_eq
#verify_clean withMemoryActions
#verify_clean withMemoryActions_final
end FormalRV.QParamSpecSys.CallSummaryAssembly
