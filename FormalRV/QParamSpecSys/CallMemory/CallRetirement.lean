import FormalRV.QParamSpecSys.SSA.LifetimeRetirement
import FormalRV.QParamSpecSys.CallMemory.CallLifetimeContract

/-! Local gadget contracts supply private/borrowed separation for historical SSA retirement.
No caller-side inspection of the gadget implementation is needed to recover this boundary. -/

namespace FormalRV.QParamSpecSys.CallRetirement

open FormalRV.System.SysProg Lifetimes CallLifetimeContract

theorem retired {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (contract : Certificate timing env fields name start finish ops)
    (ssa : WholeTraceSSA.check env (ordered env ops) = true)
    {front tail : List SysOp} {release : SysOp} {key : Key}
    (partition : ordered env ops = front ++ release :: tail)
    (returned : key ∈ releasedKeys env release) :
    (∀ op ∈ tail, key ∉ LifetimeFrame.touched env op) ∧
      key ∉ PoolRealization.liveKeys contract.ledger := by
  have member : release ∈ ordered env ops := partition ▸ List.mem_append_right _ (by simp)
  have privateName := contract.no_borrowed_release member returned
  apply LifetimeRetirement.released_private (partition ▸ contract.lifetime)
    (partition ▸ ssa) _ returned
  simpa [PoolRealization.liveKeys, initial, partition] using privateName

/-- Occurrence-based local interface, including arbitrary borrowed inputs and returned outputs. -/
theorem retired_at {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (contract : Certificate timing env fields name start finish ops)
    (ssa : WholeTraceSSA.check env (ordered env ops) = true)
    (position : Fin (ordered env ops).length) (key : Key)
    (returned : key ∈ releasedKeys env ((ordered env ops).get position)) :
    (∀ op ∈ (ordered env ops).drop (position.val + 1), key ∉ LifetimeFrame.touched env op) ∧
      key ∉ PoolRealization.liveKeys contract.ledger := by
  apply retired contract ssa (front := (ordered env ops).take position.val) _ returned
  change ordered env ops = (ordered env ops).take position.val ++
    (ordered env ops)[position.val] :: (ordered env ops).drop (position.val + 1)
  rw [← List.drop_eq_getElem_cons position.isLt, List.take_append_drop]

#verify_clean retired
#verify_clean retired_at

end FormalRV.QParamSpecSys.CallRetirement
