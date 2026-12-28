import FormalRV.Compile.Lowering.Resources.ReservationTraversal

/-!
# Uniform resource envelopes for recursive calls

This module defines the envelope `width cost children depth` of a recursive call: a level reserves
its own storage followed by disjoint child regions, and the number of children includes
retained-loop multiplicity. `step` gives the recurrence
`width (depth + 1) = cost + children * width depth`, and `local_before_child`, `child_inside` and
`children_disjoint` place the child regions (`childBase`). `underestimated_binary_child` shows that
charging a binary recursion only `cost * 2` underestimates it. These arithmetic laws apply
independently to every virtual resource namespace. `levels` is the node count of a unary or binary
recursion at a symbolic rank, as an index expression.
-/

namespace FormalRV.Compile.RecursiveResourceEnvelope

open FormalRV.QEC.Parametric (IdxExpr)

def nodes (children : Nat) : Nat → Nat
  | 0 => 1
  | depth + 1 => 1 + children * nodes children depth

/-- The number of levels of a recursion of rank `rank` with `children` self-calls per level:
`rank + 1` for one child, `2 ^ (rank + 1) - 1` otherwise. -/
def levels (children : Nat) (rank : String) : IdxExpr :=
  if children = 1 then .add (.var rank) (.lit 1)
  else .sub (.pow (.lit 2) (.add (.var rank) (.lit 1))) (.lit 1)

def width (cost children depth : Nat) : Nat := cost * nodes children depth

theorem unary (depth : Nat) : nodes 1 depth = depth + 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [nodes, ih, Nat.add_comm]

theorem binary (depth : Nat) : nodes 2 depth = 2 ^ (depth + 1) - 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [nodes, ih, pow_succ]
      have positive : 0 < 2 ^ (depth + 1) := pow_pos (by decide) _
      omega

theorem step (cost children depth : Nat) :
    width cost children (depth + 1) = cost + children * width cost children depth := by
  simp only [width, nodes, Nat.mul_add, Nat.mul_one]
  congr 1
  ac_rfl

def childBase (base cost children depth child : Nat) : Nat :=
  base + cost + child * width cost children depth

theorem local_before_child (base cost children depth child : Nat) :
    base + cost ≤ childBase base cost children depth child := Nat.le_add_right _ _

theorem child_inside (base cost children depth child : Nat) (present : child < children) :
    childBase base cost children depth child + width cost children depth ≤
      base + width cost children (depth + 1) := by
  have bound := Nat.mul_le_mul_right (width cost children depth)
    (show child + 1 ≤ children by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  rw [step]
  unfold childBase
  omega

theorem children_disjoint (base cost children depth first second : Nat)
    (order : first < second) :
    childBase base cost children depth first + width cost children depth ≤
      childBase base cost children depth second := by
  have bound := Nat.mul_le_mul_right (width cost children depth)
    (show first + 1 ≤ second by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  unfold childBase
  omega

theorem underestimated_binary_child (cost : Nat) (positive : 0 < cost) :
    cost * (1 + 1) < width cost 2 1 := by
  simp [width, nodes]
  omega

#verify_clean unary
#verify_clean binary
#verify_clean step
#verify_clean local_before_child
#verify_clean child_inside
#verify_clean children_disjoint
#verify_clean underestimated_binary_child

end FormalRV.Compile.RecursiveResourceEnvelope
