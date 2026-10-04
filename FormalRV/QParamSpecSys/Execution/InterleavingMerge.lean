import FormalRV.QParamSpecSys.Execution.LifetimeInterleaving
import FormalRV.QParamSpecSys.Core.StableSort

/-! The existing executable stable merge constructs a legal interleaving of two local plans.
This automates occurrence-order assembly. It neither changes timestamps nor proves independence,
capacity, or quantum commutation; those remain the local/caller composition obligations. -/
namespace FormalRV.QParamSpecSys.InterleavingMerge
open FormalRV.System.SysProg LifetimeInterleaving
set_option autoImplicit false

theorem left_only (ops : List SysOp) : Weave ops [] ops := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih => exact .left op ih

theorem right_only (ops : List SysOp) : Weave [] ops ops := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih => exact .right op ih

theorem appended (left right : List SysOp) : Weave left right (left ++ right) := by
  induction left with
  | nil => exact right_only right
  | cons op ops ih => exact .left op ih

/-- Even the fuel fallback preserves each component's occurrence order. -/
theorem mergeFuel_weave (le : SysOp → SysOp → Bool) (fuel : Nat) (left right : List SysOp) :
    Weave left right (StableSort.mergeFuel le fuel left right) := by
  induction fuel generalizing left right with
  | zero => exact appended left right
  | succ fuel ih =>
      cases left with
      | nil => exact right_only right
      | cons a left =>
          cases right with
          | nil => exact left_only (a :: left)
          | cons b right =>
              simp only [StableSort.mergeFuel]
              split
              · exact .left a (ih left (b :: right))
              · exact .right b (ih (a :: left) right)

def earlier (env : String → Nat) (a b : SysOp) : Bool :=
  decide (a.startAt.toNs env ≤ b.startAt.toNs env)

theorem mergeFuel_chronological (env : String → Nat) (fuel : Nat)
    (left right : List SysOp) (clock : Nat) (enough : left.length + right.length ≤ fuel)
    (first : chronological env left clock) (second : chronological env right clock) :
    chronological env (StableSort.mergeFuel (earlier env) fuel left right) clock := by
  induction fuel generalizing left right clock with
  | zero =>
      have empty : left = [] ∧ right = [] := by simpa using enough
      rcases empty with ⟨rfl, rfl⟩
      trivial
  | succ fuel ih =>
      cases left with
      | nil => exact second
      | cons a left =>
          cases right with
          | nil => exact first
          | cons b right =>
              simp only [StableSort.mergeFuel, earlier, decide_eq_true_eq]
              split
              · rename_i before
                exact ⟨first.1, ih left (b :: right) _
                  (by simp only [List.length_cons] at enough ⊢; omega)
                  first.2 ⟨before, second.2⟩⟩
              · rename_i after
                exact ⟨second.1, ih (a :: left) right _
                  (by simp only [List.length_cons] at enough ⊢; omega)
                  ⟨Nat.le_of_lt (Nat.lt_of_not_ge after), first.2⟩ second.2⟩

/-- Linear merge of already chronological local plans; ties select the left occurrence first. -/
def merge (env : String → Nat) (left right : List SysOp) : List SysOp :=
  StableSort.mergeFuel (earlier env) (left.length + right.length) left right

theorem merge_weave (env : String → Nat) (left right : List SysOp) :
    Weave left right (merge env left right) := mergeFuel_weave _ _ _ _

theorem merge_chronological (env : String → Nat) (left right : List SysOp) (clock : Nat)
    (first : chronological env left clock) (second : chronological env right clock) :
    chronological env (merge env left right) clock :=
  mergeFuel_chronological env _ left right clock (Nat.le_refl _) first second

theorem merge_permutation (env : String → Nat) (left right : List SysOp) :
    (merge env left right).Perm (left ++ right) := (merge_weave env left right).perm.symm

#verify_clean left_only
#verify_clean right_only
#verify_clean appended
#verify_clean mergeFuel_weave
#verify_clean mergeFuel_chronological
#verify_clean merge_weave
#verify_clean merge_chronological
#verify_clean merge_permutation
end FormalRV.QParamSpecSys.InterleavingMerge
