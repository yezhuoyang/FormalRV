import FormalRV.QParamSpecSys.SSA.CursorSSA
import FormalRV.Examples.MixedSystemCalls.CompositionalSSA

/-! Arbitrarily changing nested batch sizes, using the complete parsed probe gadget.
The theorem is about historical SSA. The existing mixed-system program separately supplies
machine admission; this theorem does not infer time/resource admission for arbitrary sizes.
-/
namespace FormalRV.Examples.CursorSSA.Parametric
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open FormalRV.Examples.MixedSystemCalls
open CompositionalSSA
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def probeWidth : CursorSSA.Cursor := fun space ↦ if space = 2 ∨ space = 5 then 1 else 0

def probeAt (base : CursorSSA.Cursor) : List SysOp :=
  localOps.map (Materialize.instantiateOp
    [("d", 0), ("a", base 2), ("s", base 5)] (base 2 * 5200))

theorem source_expands (base : CursorSSA.Cursor) :
    Materialize.expand [] [] 20 [("d", 0), ("a", base 2), ("s", base 5)] []
      (base 2 * 5200) probe.body = some (probeAt base) := by
  simp [probe, mixed_two.program, probeAt, localOps, Lifetimes.flatten,
    Materialize.expand, Materialize.opClosed, Materialize.opExprs, Materialize.kindExprs,
    Materialize.siteExprs, Materialize.recordExprs, Materialize.exprClosed, Materialize.bound]

theorem histories (base : CursorSSA.Cursor) :
    WholeTraceSSA.allocations (fun _ ↦ 0) (probeAt base) = [(.anc, base 2)] ∧
      ProtocolSSA.writes (fun _ ↦ 0) (probeAt base) = [(.syndrome, base 5)] := by
  simp [probeAt, localOps, probe, mixed_two.program, Lifetimes.flatten,
    Materialize.instantiateOp, Materialize.literalBindings, Materialize.envOf,
    substOp, substIdx, WholeTraceSSA.allocations, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    ProtocolSSA.writes, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, Time.toNs]

theorem local_certificate (base : CursorSSA.Cursor) :
    CursorSSA.Certificate (fun _ ↦ 0) base probeWidth (probeAt base) := by
  constructor
  · exact WholeTraceSSA.of_histories (by rw [(histories base).1]; simp)
      (by rw [(histories base).2]; simp)
  · intro key member
    simp only [WholeTraceSSA.identities, (histories base).1, (histories base).2,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp [WholeTraceSSA.Inside, WholeTraceSSA.quantum, WholeTraceSSA.classical, probeWidth]

def batchWidth (count : Nat) : CursorSSA.Cursor := (List.replicate count probeWidth).sum
def batch (base : CursorSSA.Cursor) (count : Nat) : List SysOp :=
  CursorSSA.trace (CursorSSA.assemble (fun _ : Unit ↦ probeWidth)
    (fun cursor _ ↦ probeAt cursor) base (List.replicate count ()))

theorem batch_certificate (base : CursorSSA.Cursor) (count : Nat) :
    CursorSSA.Certificate (fun _ ↦ 0) base (batchWidth count) (batch base count) := by
  simpa [batch, batchWidth] using
    (CursorSSA.assembled_certificate (width := fun _ : Unit ↦ probeWidth)
      (body := fun cursor _ ↦ probeAt cursor) (clients := List.replicate count ()) base
      (fun _ _ cursor ↦ local_certificate cursor))

/-- Every list of child sizes is supported, including zero and unequal neighboring sizes. -/
theorem varying_nested_families (base : CursorSSA.Cursor) (sizes : List Nat) :
    CursorSSA.Certificate (fun _ ↦ 0) base (sizes.map batchWidth).sum
      (CursorSSA.trace (CursorSSA.assemble batchWidth batch base sizes)) :=
  CursorSSA.assembled_certificate base (fun count _ cursor ↦ batch_certificate cursor count)

theorem zero_width (base : CursorSSA.Cursor) : batch base 0 = [] ∧ batchWidth 0 = 0 := by
  simp [batch, batchWidth, CursorSSA.trace, CursorSSA.assemble]

theorem unequal_sizes : (List.map batchWidth [3, 1, 0, 2]).sum 2 = 6 ∧
    (List.map batchWidth [3, 1, 0, 2]).sum 5 = 6 := by decide +kernel

theorem no_other_namespace_reserved (count : Nat) {space : Fin 6}
    (ancilla : space ≠ 2) (syndrome : space ≠ 5) : batchWidth count space = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simpa [batchWidth, List.replicate_succ, probeWidth, ancilla, syndrome]
      using ih

#verify_clean source_expands
#verify_clean histories
#verify_clean local_certificate
#verify_clean batch_certificate
#verify_clean varying_nested_families
#verify_clean zero_width
#verify_clean unequal_sizes
#verify_clean no_other_namespace_reserved
end FormalRV.Examples.CursorSSA.Parametric
