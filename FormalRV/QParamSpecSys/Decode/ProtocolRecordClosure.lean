import FormalRV.QParamSpecSys.Decode.ProtocolRecordBoundary

/-! Producing only classical records preserves closure of all pending syndrome obligations.
Decoding can only add closure; other operations retain the old records unchanged. -/
namespace FormalRV.QParamSpecSys.ProtocolRecordClosure
open FormalRV.System.SysProg Protocol ProtocolRecordBoundary
set_option autoImplicit false

theorem advance (timing : SysParams) (env : String → Nat) (state : State) (op : SysOp)
    (complete : Protocol.complete state = true)
    (classical : ∀ key ∈ recordKeys env op.writes, key.1 ≠ .syndrome) :
    Protocol.complete (Protocol.advance timing env state op) = true := by
  apply (complete_iff _).mpr
  have old := (complete_iff state).mp complete
  cases kind : op.kind <;> simp only [Protocol.advance, kind]
  all_goals first
    | intro record member
      obtain ⟨prior, present, rfl⟩ := List.mem_map.mp member
      split
      · exact Or.inr rfl
      · exact old prior present
    | intro record member
      rcases List.mem_append.mp member with prior | added
      · exact old record prior
      · obtain ⟨key, present, rfl⟩ := List.mem_map.mp added
        exact Or.inl (classical key present)

#verify_clean advance

theorem cons {timing : SysParams} {env : String → Nat} {op : SysOp} {ops : List SysOp}
    {before middle after : State}
    (first : Protocol.step timing env before op = some middle)
    (rest : Protocol.run timing env ops middle = some after) :
    Protocol.run timing env (op :: ops) before = some after := by
  simp only [Protocol.run, first, Option.bind_some]
  exact rest

#verify_clean cons
end FormalRV.QParamSpecSys.ProtocolRecordClosure
