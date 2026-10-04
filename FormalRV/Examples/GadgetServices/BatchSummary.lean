import FormalRV.Examples.GadgetServices.ResolvedBatch
import FormalRV.Compile.Extraction.ExtractionStorage

/-! A linear-size canonical batch interface, proved without executing the growing ledger. -/
namespace FormalRV.Examples.GadgetServices.BatchSummary
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open SourceServices IdentityTransport
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def summary (count q abase epoch : Nat) : CallMemory.Summary :=
  ⟨epoch, epoch + count * 1000, if count = 0 then [] else [(.data, q)],
    (List.range count).map (fun i ↦ (.anc, abase + i)), if count = 0 then 0 else 1, []⟩

theorem distinct_erase {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    (distinct : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
      rw [List.eraseDups_cons]
      have unchanged : xs.filter (fun b ↦ !b == a) = xs := by
        apply List.filter_eq_self.mpr
        intro b member
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro same
        exact fresh (same ▸ member)
      rw [unchanged, ih tail]

theorem private_keys (env : String → Nat) (abase epoch n : Nat) :
    ((MachineBatchFamily.trace BatchLocalContract.context abase epoch n).flatMap
      (LifetimeFrame.opened env)).eraseDups =
        (List.range n).map (fun i ↦ (Reg.anc, abase + i)) := by
  have exactKeys : (MachineBatchFamily.trace BatchLocalContract.context abase epoch n).flatMap
      (LifetimeFrame.opened env) = (List.range n).map (fun i ↦ (Reg.anc, abase + i)) := by
    have leaf (i : Nat) : (MachineBatchFamily.body BatchLocalContract.context abase epoch i).flatMap
        (LifetimeFrame.opened env) = [(Reg.anc, abase + i)] := by
      simp [MachineBatchFamily.body, BatchMemoryFamily.operation, SingleGateCall.operation,
        LifetimeFrame.opened, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.keysOf,
        Lifetimes.siteKeys, siteKeysAt, nexpr_eval]
    simp only [MachineBatchFamily.trace, List.flatMap_assoc, leaf]
    exact List.map_eq_flatMap.symm
  rw [exactKeys]
  exact distinct_erase _ (FormalRV.Compile.ExtractionStorage.range_unique _ _ _)

theorem original (env : String → Nat) (abase epoch n : Nat)
    (time : n * 1000 ≤ 1000000000) :
    let proof := BatchLocalContract.proof env abase epoch n QuantifiedNested.specFields "batch"
      ⟨2, 1000000000⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) time
    memorySummary proof.storage proof.memory = summary n 0 abase epoch := by
  dsimp only
  simp only [memorySummary, private_keys, BatchLocalContract.inputs]
  cases n <;>
    simp [BatchLocalContract.proof, BatchLocalContract.memoryProof, BatchStorageFamily.storage,
      BatchStorageFamily.ledger, BatchMemoryFamily.boundary, MachineBatchFamily.memory,
      CallMemory.initial, Lifetimes.initial, CallLifetimeContract.retained, summary]

theorem transported (env : String → Nat) (q abase epoch n : Nat)
    (time : n * 1000 ≤ 1000000000) :
    let proof := BatchIdentityFamily.proof env q abase epoch n QuantifiedNested.specFields "batch"
      ⟨2, 1000000000⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) time
    memorySummary proof.storage proof.memory = summary n q abase epoch := by
  let proof := BatchLocalContract.proof env abase epoch n QuantifiedNested.specFields "batch"
    ⟨2, 1000000000⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) time
  have ops : List.Forall₂ (OpImage (BatchIdentityFamily.shift q) env env)
      (MachineBatchFamily.trace BatchLocalContract.context abase epoch n)
      (BatchIdentityFamily.trace q abase epoch n) := by
    rw [BatchLocalContract.trace_eq]
    exact BatchIdentityFamily.operation_images env q abase epoch n
  have image := IdentityTransport.memorySummary_image (BatchIdentityFamily.shift q) env env
    ops (BatchIdentityFamily.action_images env q abase epoch n) proof.storage proof.memory
  calc
    _ = frameSummary (BatchIdentityFamily.shift q) (memorySummary proof.storage proof.memory) :=
      image
    _ = _ := ?_
  rw [original]
  cases n <;> simp [summary, frameSummary, BatchIdentityFamily.shift, Renaming.ofIndices,
    List.map_map, Function.comp_def]

theorem implementation (count q abase epoch : Nat) (time : count * 1000 ≤ 1000000000) :
    let proof := (ResolvedBatch.implementationAt count q abase epoch time).proof
    summary count q abase epoch = memorySummary proof.storage proof.memory := by
  let actual := (ResolvedBatch.implementationAt count q abase epoch time).proof
  let canonical := BatchIdentityFamily.proof (Materialize.envOf QuantifiedNested.program.witness)
    q abase epoch count QuantifiedNested.specFields "batch" ⟨2, 1000000000⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) time
  have equal := memorySummary_unique actual.storage actual.memory canonical.storage canonical.memory
    (BatchIdentityFamily.block_ops count q abase epoch)
    (BatchSourceFamily.block_actions count q abase epoch)
  exact (equal.trans (transported _ q abase epoch count time)).symm

#verify_clean private_keys
#verify_clean original
#verify_clean transported
#verify_clean implementation
end FormalRV.Examples.GadgetServices.BatchSummary
