import FormalRV.QParamSpecSys.Parametric.ParametricCallBuilder
import FormalRV.QParamSpecSys.CallContracts.CallProofRegistry

/-! Reuse the canonical complete call key for the per-invocation specification assembler.
Machine timing, source gadgets, globals and symbolic clauses are fixed type indices. A hit
transports a saved complete block and bypasses local proof construction and body traversal.
-/
namespace FormalRV.QParamSpecSys.ParametricCallAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open CallProofRegistry (Key)
set_option autoImplicit false

structure Entry (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (specs : Specifications) (extra : MachineContract.Axis → SysOp → Nat) where
  key : Key
  block : Block timing gadgets globals specs extra
    key.locals key.active key.offset key.program

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {specs : Specifications} {extra : MachineContract.Axis → SysOp → Nat}

def Entry.ofBlock {locals : Bindings} {active : List String} {offset : Nat}
    {name : String} {args : List IdxExpr} {time : Time}
    (block : Block timing gadgets globals specs extra locals active offset (.call name args time)) :
    Entry timing gadgets globals specs extra :=
  ⟨⟨locals, active, offset, name, args, time.value, time.unit⟩, block⟩

def Entry.lookup (entry : Entry timing gadgets globals specs extra) (key : Key) :
    Option (Block timing gadgets globals specs extra
      key.locals key.active key.offset key.program) :=
  if same : entry.key = key then some (same ▸ entry.block) else none

def Entry.regions (entry : Entry timing gadgets globals specs extra) :
    Regions timing gadgets globals specs extra
  | locals, active, offset, .call name args time =>
    entry.lookup ⟨locals, active, offset, name, args, time.value, time.unit⟩
  | _, _, _, _ => none

theorem Entry.registered (entry : Entry timing gadgets globals specs extra) :
    entry.lookup entry.key = some entry.block := by simp [Entry.lookup]

/-- Positive fuel is sufficient regardless of nested source depth or the local fallback. -/
theorem Entry.reused (entry : Entry timing gadgets globals specs extra)
    (families : LocalFamilies timing gadgets globals specs extra) (fuel : Nat) :
    assemble entry.regions families (fuel + 1) entry.key.locals entry.key.active entry.key.offset
      entry.key.program = some entry.block := by
  apply assemble_hit
  exact entry.registered

#verify_clean Entry.ofBlock
#verify_clean Entry.registered
#verify_clean Entry.reused
end FormalRV.QParamSpecSys.ParametricCallAssembly
