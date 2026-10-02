import FormalRV.Examples.PaperExtraction.One

/-! The actual compiled extraction gadget has fresh allocation and record histories at every
frame base. A single local proof composes for arbitrarily many calls; no global trace is sorted
or expanded during this proof. Resource and quantum certificates remain separate obligations.
-/
namespace FormalRV.Examples.PaperExtraction.Families
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open WholeTraceSSA
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def helper := One.program.gadgets[0]'(by decide +kernel)
def localOps := (Lifetimes.flatten helper.body).get (by decide +kernel)
def instanceOps (dataBase base time : Nat) := localOps.map
  (Materialize.instantiateOp [("dbase", dataBase), ("abase", base), ("cbase", base)] time)

theorem instance_expands (dataBase base time : Nat) :
    Materialize.expand [] [] 150 [("dbase", dataBase), ("abase", base), ("cbase", base)] []
      time helper.body = some (instanceOps dataBase base time) := by
  simp [helper, One.program, instanceOps, localOps, Lifetimes.flatten,
    Materialize.expand, Materialize.opClosed, Materialize.opExprs, Materialize.kindExprs,
    Materialize.siteExprs, Materialize.recordExprs, Materialize.exprClosed, Materialize.bound]

theorem exact_histories (dataBase base time : Nat) :
    allocations (fun _ ↦ 0) (instanceOps dataBase base time) =
        (List.range 8).map (fun j ↦ (.anc, base + j)) ∧
      ProtocolSSA.writes (fun _ ↦ 0) (instanceOps dataBase base time) =
        (List.range 8).map (fun j ↦ (.syndrome, base + j)) := by
  simp [instanceOps, localOps, helper, One.program, Lifetimes.flatten,
    Materialize.instantiateOp, Materialize.literalBindings,
    substOp, substIdx, allocations, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    ProtocolSSA.writes, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, Time.toNs, List.range_succ]

theorem local_ssa (dataBase base time : Nat) :
    check (fun _ ↦ 0) (instanceOps dataBase base time) = true := by
  apply of_histories
  · rw [(exact_histories dataBase base time).1]
    exact FormalRV.Compile.ExtractionStorage.range_unique _ _ _
  · rw [(exact_histories dataBase base time).2]
    exact FormalRV.Compile.ExtractionStorage.range_unique _ _ _

theorem local_frame (dataBase base time : Nat) :
    Bounded (fun _ ↦ 0) (instanceOps dataBase base time) (fun _ ↦ base) (fun _ ↦ 8) := by
  intro key member
  simp only [identities, (exact_histories dataBase base time).1,
    (exact_histories dataBase base time).2,
    List.mem_append, List.mem_map] at member
  rcases member with ⟨q, ⟨j, hj, rfl⟩, rfl⟩ | ⟨q, ⟨j, hj, rfl⟩, rfl⟩ <;>
    simp only [List.mem_range] at hj <;> dsimp [Inside, quantum, classical] <;> omega

theorem all_counts (count : Nat) (dataBases starts : Nat → Nat) :
    check (fun _ ↦ 0)
      ((List.range count).flatMap (fun i ↦ instanceOps (dataBases i) (i * 8) (starts i))) =
        true := by
  apply loop_checked (fun _ ↦ 0) count _ (fun _ ↦ 0) (fun _ ↦ 8)
    (fun i _ ↦ local_ssa _ _ _)
  intro i _
  simpa using local_frame (dataBases i) (i * 8) (starts i)

#verify_clean instance_expands
#verify_clean exact_histories
#verify_clean local_ssa
#verify_clean local_frame
#verify_clean all_counts
end FormalRV.Examples.PaperExtraction.Families
