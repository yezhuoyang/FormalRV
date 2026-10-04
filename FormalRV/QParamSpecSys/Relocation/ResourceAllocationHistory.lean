import FormalRV.QParamSpecSys.SSA.CompositionalSSA
import FormalRV.QParamSpecSys.Composition.ClockTranslation

/-! Historical allocations survive physical register relocation and retiming.
These are identities ever allocated, including released workspace, not peak slots. -/
namespace FormalRV.QParamSpecSys.ResourceAllocationHistory
open FormalRV.System.SysProg WholeTraceSSA ResourceTransport
set_option autoImplicit false

theorem image {rename : Renaming} {left right : String → Nat}
    {source target : List SysOp}
    (images : List.Forall₂ (OpImage rename left right) source target) :
    allocations right target = (allocations left source).map rename.qubit := by
  induction images with
  | nil => rfl
  | cons op tail ih =>
      simp only [allocations, List.flatMap_cons, List.map_append] at ih ⊢
      rw [op.allocation, op.work, ih]

theorem clock (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    allocations env (ops.map (ClockTranslation.operation env delta)) = allocations env ops := by
  simp only [allocations, List.flatMap_map, ClockTranslation.allocation, ClockTranslation.workspace]

/-- Uniform fresh identity bands compose for arbitrary repetition counts. -/
theorem bands (base width count : Nat) :
    (List.range count).flatMap (fun i ↦
      (List.range width).map (fun j ↦ ((Reg.anc, base + i*width+j) : Lifetimes.Key))) =
      (List.range (count*width)).map (fun j ↦ (Reg.anc, base+j)) := by
  induction count with
  | zero => simp only [Nat.zero_mul, List.range_zero, List.flatMap_nil, List.map_nil]
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
        Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.map_map]
      simp only [Function.comp_def, Nat.add_assoc]

#verify_clean image
#verify_clean clock
#verify_clean bands
end FormalRV.QParamSpecSys.ResourceAllocationHistory
