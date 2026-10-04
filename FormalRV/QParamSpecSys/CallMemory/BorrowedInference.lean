import FormalRV.QParamSpecSys.CallMemory.CallLifetimeContract

/-! Exact compositional inference for the existing borrowed-input scanner. A summary keeps
opened identities and un-deduplicated external uses; callers combine summaries without replaying
instructions. Final deduplication is exactly CallLifetimeContract.borrowed, preserving order.
-/
namespace FormalRV.QParamSpecSys.BorrowedInference
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

abbrev Summary := List Key × List Key

def join (a b : Summary) : Summary :=
  ⟨a.1 ++ b.1, a.2 ++ b.2.filter (fun key ↦ !a.1.contains key)⟩

def leaf (env : String → Nat) (op : SysOp) : Summary :=
  ⟨LifetimeFrame.opened env op, usedKeys env op ++ releasedKeys env op⟩

def scan (env : String → Nat) (ops : List SysOp) (seed : Summary) : Summary :=
  ops.foldl (fun state op ↦ join state (leaf env op)) seed

def infer (env : String → Nat) (ops : List SysOp) : Summary := scan env ops ([], [])

theorem join_assoc (a b c : Summary) : join (join a b) c = join a (join b c) := by
  simp [join, List.append_assoc, List.filter_append, List.filter_filter,
    Bool.not_or]

@[simp] theorem join_empty (a : Summary) : join a ([], []) = a := by cases a; simp [join]
@[simp] theorem empty_join (a : Summary) : join ([], []) a = a := by cases a; simp [join]

theorem scan_join (env : String → Nat) (ops : List SysOp) (a b : Summary) :
    scan env ops (join a b) = join a (scan env ops b) := by
  induction ops generalizing b with
  | nil => rfl
  | cons op rest ih =>
      simp only [scan, List.foldl_cons] at *
      rw [join_assoc, ih]

theorem scan_infer (env : String → Nat) (ops : List SysOp) (seed : Summary) :
    scan env ops seed = join seed (infer env ops) := by
  simpa only [join_empty, infer] using scan_join env ops seed ([], [])

theorem infer_append (env : String → Nat) (left right : List SysOp) :
    infer env (left ++ right) = join (infer env left) (infer env right) := by
  change scan env (left ++ right) ([], []) = _
  rw [show scan env (left ++ right) ([], []) = scan env right (infer env left) by
    simp only [scan, infer, List.foldl_append]]
  exact scan_infer env right _

theorem borrowed_exact (env : String → Nat) (ops : List SysOp) :
    CallLifetimeContract.borrowed env ops = (infer env ops).2.eraseDups := rfl

def summaries (parts : List Summary) : Summary := parts.foldr join ([], [])

theorem infer_regions (env : String → Nat) (regions : List (List SysOp)) :
    infer env regions.flatten = summaries (regions.map (infer env)) := by
  induction regions with
  | nil => rfl
  | cons part rest ih => simp [List.flatten_cons, infer_append, summaries, ih]

theorem borrowed_regions (env : String → Nat) (regions : List (List SysOp)) :
    CallLifetimeContract.borrowed env regions.flatten =
      (summaries (regions.map (infer env))).2.eraseDups := by
  rw [borrowed_exact, infer_regions]

/-- Return inference is the canonical retained-lease filter applied to inferred input identities. -/
def returns (env : String → Nat) (ops : List SysOp) (ledger : Ledger) : List Lease :=
  CallLifetimeContract.retained ((infer env ops).2.eraseDups) ledger

theorem returns_exact (env : String → Nat) (ops : List SysOp) (ledger : Ledger) :
    returns env ops ledger =
      CallLifetimeContract.retained (CallLifetimeContract.borrowed env ops) ledger := by
  rw [borrowed_exact]
  rfl

#verify_clean join_assoc
#verify_clean infer_append
#verify_clean borrowed_exact
#verify_clean borrowed_regions
#verify_clean returns_exact
end FormalRV.QParamSpecSys.BorrowedInference
