import FormalRV.QParamSpecSys.SSA.ProtocolSSA
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

/-!
# Branch-independent SSA validation of emitted traces

This module validates SSA for every emitted allocation and record write, independently of branches.
`Identity` codes quantum and classical keys (`quantum`, `classical`, `Identity.code_injective`), and
`check` sorts the `identities` and runs an adjacent strict-order test (`ascending`) to avoid
pairwise duplicate searches. Factory workspace and retired identities are kept. `checked`,
`all_allocations_unique`, `complete` and `all_records_unique` prove soundness of this output
validation for arbitrary traces and parameter valuations, not universal acceptance of the OCaml
lowering implementation.
-/
namespace FormalRV.QParamSpecSys.WholeTraceSSA
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false

structure Identity where
  space : Fin 6
  index : Nat
  deriving DecidableEq, Repr

def Identity.code (key : Identity) : Nat := 6 * key.index + key.space.val

theorem Identity.code_injective : Function.Injective Identity.code := by
  intro ⟨s, i⟩ ⟨t, j⟩ equal
  have hs := s.isLt
  have ht := t.isLt
  have indices : i = j := by dsimp [Identity.code] at equal; omega
  have spaces : s = t := by
    apply Fin.ext
    dsimp [Identity.code] at equal
    omega
  cases indices
  cases spaces
  rfl

def quantum (key : Lifetimes.Key) : Identity :=
  ⟨match key.1 with | .patch => 0 | .data => 1 | .anc => 2 | .syn => 3, key.2⟩

def classical (key : Protocol.RecordKey) : Identity :=
  ⟨match key.1 with | .c => 4 | .syndrome => 5, key.2⟩

def allocations (env : String → Nat) (ops : List SysOp) : List Lifetimes.Key :=
  ops.flatMap fun op ↦ Lifetimes.allocationKeys env op ++ Lifetimes.workspaceKeys env op

def identities (env : String → Nat) (ops : List SysOp) : List Identity :=
  (allocations env ops).map quantum ++ (ProtocolSSA.writes env ops).map classical

def ascending : List Nat → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a < b) && ascending (b :: rest)

theorem ascending_correct (values : List Nat) :
    ascending values = true ↔ values.IsChain (· < ·) := by
  induction values with
  | nil => simp [ascending]
  | cons a tail ih =>
    cases tail with
    | nil => simp [ascending]
    | cons b tail =>
      change (decide (a < b) && ascending (b :: tail)) = true ↔ _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons]
      exact and_congr Iff.rfl ih

def check (env : String → Nat) (ops : List SysOp) : Bool :=
  ascending (((identities env ops).map Identity.code).mergeSort (· ≤ ·))

theorem checked {env : String → Nat} {ops : List SysOp}
    (accepted : check env ops = true) : (identities env ops).Nodup := by
  have chain := (ascending_correct _).mp accepted
  have pairwise := List.isChain_iff_pairwise.mp chain
  have distinct := pairwise.imp (fun h ↦ Nat.ne_of_lt h)
  have original := List.nodup_mergeSort.mp distinct
  exact List.Nodup.of_map Identity.code original

theorem all_allocations_unique {env : String → Nat} {ops : List SysOp}
    (accepted : check env ops = true) : (allocations env ops).Nodup := by
  exact List.Nodup.of_map quantum (List.nodup_append.mp (checked accepted)).1

theorem complete {env : String → Nat} {ops : List SysOp}
    (unique : (identities env ops).Nodup) : check env ops = true := by
  apply (ascending_correct _).mpr
  have sorted : (((identities env ops).map Identity.code).mergeSort (· ≤ ·)).SortedLE :=
    List.sortedLE_mergeSort
  exact (sorted.sortedLT_of_nodup
    (List.Nodup.mergeSort (unique.map Identity.code_injective))).isChain

theorem all_records_unique {env : String → Nat} {ops : List SysOp}
    (accepted : check env ops = true) : (ProtocolSSA.writes env ops).Nodup := by
  exact List.Nodup.of_map classical (List.nodup_append.mp (checked accepted)).2.1

theorem allocations_append (env : String → Nat) (left right : List SysOp) :
    allocations env (left ++ right) = allocations env left ++ allocations env right :=
  List.flatMap_append

/-- Scheduling may reorder occurrences, but cannot repair or introduce an SSA duplicate. -/
theorem identities_permutation {env : String → Nat} {left right : List SysOp}
    (reordered : left.Perm right) : (identities env left).Perm (identities env right) := by
  have quantumHistory : (allocations env left).Perm (allocations env right) :=
    reordered.flatMap_right (fun op : SysOp ↦ Lifetimes.allocationKeys env op ++
      Lifetimes.workspaceKeys env op)
  have recordHistory : (ProtocolSSA.writes env left).Perm (ProtocolSSA.writes env right) :=
    reordered.flatMap_right (fun op : SysOp ↦ Protocol.recordKeys env op.writes)
  exact (quantumHistory.map quantum).append (recordHistory.map classical)

theorem reordered_checked {env : String → Nat} {left right : List SysOp}
    (reordered : left.Perm right) (accepted : check env left = true) :
    check env right = true :=
  complete ((identities_permutation reordered).nodup_iff.mp (checked accepted))

theorem retimed_identities (env : String → Nat) (ops : List SysOp) (time : SysOp → Time) :
    identities env (ops.map (fun op ↦ { op with startAt := time op })) =
      identities env ops := by
  simp only [identities, allocations, ProtocolSSA.writes, List.flatMap_map]
  rfl

theorem retimed_checked {env : String → Nat} {ops : List SysOp}
    (time : SysOp → Time) (accepted : check env ops = true) :
    check env (ops.map (fun op ↦ { op with startAt := time op })) = true := by
  unfold check at *
  rw [retimed_identities]
  exact accepted

theorem compose_allocations {env : String → Nat} {left right : List SysOp}
    (a : (allocations env left).Nodup) (b : (allocations env right).Nodup)
    (fresh : List.Disjoint (allocations env left) (allocations env right)) :
    (allocations env (left ++ right)).Nodup := by
  rw [allocations_append]
  exact List.nodup_append.mpr ⟨a, b, fun _ ha _ hb same ↦ fresh ha (same ▸ hb)⟩

theorem source_linked {globals : Materialize.Bindings} {gadgets : List SysGadget}
    {source : SysProg} {fuel : Nat} {ops : List SysOp}
    (expanded : Materialize.materialize fuel globals gadgets source = some ops)
    (accepted : check (Materialize.envOf globals) ops = true) :
    Materialize.Expands gadgets globals [] [] 0 source ops ∧
      (allocations (Materialize.envOf globals) ops).Nodup ∧
      (ProtocolSSA.writes (Materialize.envOf globals) ops).Nodup :=
  ⟨(Materialize.materialize_sound expanded).2, all_allocations_unique accepted,
    all_records_unique accepted⟩

#verify_clean Identity.code_injective
#verify_clean ascending_correct
#verify_clean checked
#verify_clean complete
#verify_clean all_allocations_unique
#verify_clean all_records_unique
#verify_clean compose_allocations
#verify_clean identities_permutation
#verify_clean reordered_checked
#verify_clean retimed_identities
#verify_clean retimed_checked
#verify_clean source_linked
end FormalRV.QParamSpecSys.WholeTraceSSA
