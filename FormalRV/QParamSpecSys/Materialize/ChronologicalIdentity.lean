import FormalRV.QParamSpecSys.Materialize.IndexedSchedule

/-! Reuse an already chronological emitted trace without a quadratic pairwise decision
or dependent-ID permutation test. Adjacent timestamps and the general transitivity theorem
prove the same indexed witness. This does not serialize or alter any instruction. -/
namespace FormalRV.QParamSpecSys.ChronologicalIdentity
open FormalRV.System.SysProg
set_option autoImplicit false

def witness (env : String → Nat) (raw : List SysOp)
    (adjacent : (raw.map (fun op ↦ op.startAt.toNs env)).IsChain (· ≤ ·)) :
    IndexedSchedule.Witness env raw where
  order := List.finRange raw.length
  complete := List.Perm.refl _
  chronological := by
    simpa only [IndexedSchedule.select, List.map_get_finRange, List.pairwise_map] using
      (List.isChain_iff_pairwise.mp adjacent)

theorem selected (env : String → Nat) (raw : List SysOp)
    (adjacent : (raw.map (fun op ↦ op.startAt.toNs env)).IsChain (· ≤ ·)) :
    IndexedSchedule.select raw (witness env raw adjacent).order = raw := by
  exact List.map_get_finRange raw

theorem same_ids (env : String → Nat) (raw : List SysOp)
    (adjacent : (raw.map (fun op ↦ op.startAt.toNs env)).IsChain (· ≤ ·)) :
    (witness env raw adjacent).order = List.finRange raw.length := rfl

#verify_clean witness
#verify_clean selected
#verify_clean same_ids
end FormalRV.QParamSpecSys.ChronologicalIdentity
