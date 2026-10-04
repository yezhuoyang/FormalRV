import FormalRV.Examples.MixedSystemCalls.IdentityProofs
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! Reuse local SSA evidence on an actual nested-call/factory example, and prove freshness
for every repetition count of its complete probe gadget. No leaf allocation/write is sampled.
Resource and quantum claims remain the existing, separate certificates.
-/
namespace FormalRV.Examples.MixedSystemCalls.CompositionalSSA
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open IdentityProofs WholeTraceSSA
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem original_ssa : WholeTraceSSA.check mixed_two.program.env mixed_two.ops = true := by cbv

/-- This includes the factory workspace and returned records in the actual relocated program. -/
theorem relocated_ssa : WholeTraceSSA.check Relocated.program.env Relocated.ops = true :=
  transported_checked actual_instruction_images original_ssa

def probe := mixed_two.program.gadgets[0]'(by decide +kernel)
def localOps := (Lifetimes.flatten probe.body).get (by decide +kernel)

theorem complete_local_source : Lifetimes.flatten probe.body = some localOps := by decide +kernel

def iteration (i : Nat) : List SysOp :=
  localOps.map (Materialize.instantiateOp [("d", 0), ("a", i), ("s", i)] (i * 5200))

/-- Every instance expands the entire parsed gadget under the canonical source semantics. -/
theorem iteration_expands (i : Nat) :
    Materialize.expand [] [] 20 [("d", 0), ("a", i), ("s", i)] [] (i * 5200) probe.body =
      some (iteration i) := by
  simp [probe, mixed_two.program, iteration, localOps, Lifetimes.flatten,
    Materialize.expand, Materialize.opClosed, Materialize.opExprs, Materialize.kindExprs,
    Materialize.siteExprs, Materialize.recordExprs, Materialize.exprClosed, Materialize.bound]

theorem exact_histories (i : Nat) :
    WholeTraceSSA.allocations (fun _ ↦ 0) (iteration i) = [(.anc, i)] ∧
      ProtocolSSA.writes (fun _ ↦ 0) (iteration i) = [(.syndrome, i)] := by
  simp [iteration, localOps, probe, mixed_two.program, Lifetimes.flatten,
    Materialize.instantiateOp, Materialize.literalBindings, Materialize.envOf,
    substOp, substIdx, WholeTraceSSA.allocations, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    ProtocolSSA.writes, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, Time.toNs]

theorem local_ssa (i : Nat) : WholeTraceSSA.check (fun _ ↦ 0) (iteration i) = true :=
  of_histories (by rw [(exact_histories i).1]; simp)
    (by rw [(exact_histories i).2]; simp)

theorem local_frame (i : Nat) :
    Bounded (fun _ ↦ 0) (iteration i) (fun _ ↦ i) (fun _ ↦ 1) := by
  intro key member
  simp only [identities, (exact_histories i).1, (exact_histories i).2,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [Inside, quantum, classical]

/-- One proof covers zero, one, a hundred thousand, or any other number of calls. -/
theorem all_counts (count : Nat) :
    WholeTraceSSA.check (fun _ ↦ 0) ((List.range count).flatMap iteration) = true := by
  apply loop_checked (fun _ ↦ 0) count iteration (fun _ ↦ 0) (fun _ ↦ 1)
    (fun i _ ↦ local_ssa i)
  intro i _
  simpa using local_frame i

theorem reused_frame_refused :
    WholeTraceSSA.check (fun _ ↦ 0) (iteration 0 ++ iteration 0) = false := by cbv

def batch (size index : Nat) := (List.range size).flatMap (fun j ↦ iteration (index * size + j))

theorem batch_frame (size index : Nat) :
    Bounded (fun _ ↦ 0) (batch size index) (fun _ ↦ index * size) (fun _ ↦ size) := by
  simpa [batch] using loop_bounded (fun _ ↦ 0) size
    (fun j ↦ iteration (index * size + j)) (fun _ ↦ index * size) (fun _ ↦ 1)
    (fun j _ ↦ by simpa using local_frame (index * size + j))

theorem batch_ssa (size index : Nat) :
    WholeTraceSSA.check (fun _ ↦ 0) (batch size index) = true := by
  apply loop_checked (fun _ ↦ 0) size (fun j ↦ iteration (index * size + j))
    (fun _ ↦ index * size) (fun _ ↦ 1) (fun j _ ↦ local_ssa _)
  intro j _
  simpa using local_frame (index * size + j)

/-- The parent uses each child's exported interval and SSA theorem. -/
theorem nested_counts (count size : Nat) :
    WholeTraceSSA.check (fun _ ↦ 0) ((List.range count).flatMap (batch size)) = true := by
  apply loop_checked (fun _ ↦ 0) count (batch size) (fun _ ↦ 0) (fun _ ↦ size)
    (fun i _ ↦ batch_ssa size i)
  intro i _
  simpa using batch_frame size i

#verify_clean original_ssa
#verify_clean relocated_ssa
#verify_clean complete_local_source
#verify_clean iteration_expands
#verify_clean exact_histories
#verify_clean local_ssa
#verify_clean local_frame
#verify_clean all_counts
#verify_clean reused_frame_refused
#verify_clean batch_frame
#verify_clean batch_ssa
#verify_clean nested_counts
end FormalRV.Examples.MixedSystemCalls.CompositionalSSA
