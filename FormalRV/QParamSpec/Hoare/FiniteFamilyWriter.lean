import FormalRV.QParamSpec.Basis.Rail

/-!
# Finite coherent writer envelopes

This module expresses finite coherent writer envelopes through the shared `Ket.toVec` and `basisOf`
semantics. `sum_toVec` writes the meaning of a source sum as a finite set sum, and `fourSum`, `indices4`
and `fourSum_toVec` do the same for a four-index family. Bounds and coefficients may depend on
enclosing source binders; their evaluated values are explicit premises rather than a second evaluator.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

open scoped BigOperators
open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail

/-- The maintained sum meaning, expressed as a finite set sum. -/
theorem sum_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String)
    (bound : SExpr) (body : Ket) (n : Nat)
    (hn : SExpr.evalF de fuel c bound = (n : ℂ)) :
    Ket.toVec de fuel c dim (.sum v bound body) =
      ∑ i ∈ Finset.range n, Ket.toVec de fuel (c.withVar v (i : ℂ)) dim body := by
  rw [toVec_sum, valN_toN hn, finset_range_sum_eq_list]
  simp only [List.bind_eq_flatMap, List.pure_def, map_flatMap_singleton]

def context4 (c : Ctx) (v0 v1 v2 v3 : String) (i0 i1 i2 i3 : Nat) : Ctx :=
  (((c.withVar v0 (i0 : ℂ)).withVar v1 (i1 : ℂ)).withVar v2 (i2 : ℂ)).withVar v3 (i3 : ℂ)

def fourSum (v0 v1 v2 v3 : String) (B0 B1 B2 B3 A : SExpr) (writer : Writer) : Ket :=
  .sum v0 B0 (.sum v1 B1 (.sum v2 B2 (.sum v3 B3 (.smul A (.w writer)))))

abbrev Index4 := Nat × Nat × Nat × Nat

def indices4 (n0 n1 n2 n3 : Nat) : Finset Index4 :=
  (Finset.range n0).product ((Finset.range n1).product
    ((Finset.range n2).product (Finset.range n3)))

/-- A shared four-binder envelope. The writer retains all its source-defined
spectator slices and arbitrary complex coefficient correlations. -/
theorem fourSum_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (v0 v1 v2 v3 : String) (B0 B1 B2 B3 A : SExpr) (writer : Writer)
    (n0 n1 n2 n3 : Nat) (α : Nat → Nat → Nat → Nat → ℂ)
    (hw : isBasisWriter writer = true)
    (h0 : SExpr.evalF de fuel c B0 = (n0 : ℂ))
    (h1 : ∀ i0, i0 < n0 → SExpr.evalF de fuel (c.withVar v0 (i0 : ℂ)) B1 = (n1 : ℂ))
    (h2 : ∀ i0, i0 < n0 → ∀ i1, i1 < n1 → SExpr.evalF de fuel
      ((c.withVar v0 (i0 : ℂ)).withVar v1 (i1 : ℂ)) B2 = (n2 : ℂ))
    (h3 : ∀ i0, i0 < n0 → ∀ i1, i1 < n1 → ∀ i2, i2 < n2 → SExpr.evalF de fuel
      (((c.withVar v0 (i0 : ℂ)).withVar v1 (i1 : ℂ)).withVar v2 (i2 : ℂ)) B3 = (n3 : ℂ))
    (hA : ∀ i0, i0 < n0 → ∀ i1, i1 < n1 → ∀ i2, i2 < n2 → ∀ i3, i3 < n3 →
      SExpr.evalF de fuel (context4 c v0 v1 v2 v3 i0 i1 i2 i3) A = α i0 i1 i2 i3) :
    Ket.toVec de fuel c dim (fourSum v0 v1 v2 v3 B0 B1 B2 B3 A writer) =
      ∑ i0 ∈ Finset.range n0, ∑ i1 ∈ Finset.range n1,
        ∑ i2 ∈ Finset.range n2, ∑ i3 ∈ Finset.range n3,
          α i0 i1 i2 i3 • f_to_vec dim
            (basisOf de fuel (context4 c v0 v1 v2 v3 i0 i1 i2 i3) writer (fun _ => false)) := by
  rw [fourSum, sum_toVec _ _ _ _ _ _ _ _ h0]
  apply Finset.sum_congr rfl
  intro i0 hi0
  have hi0' := Finset.mem_range.mp hi0
  rw [sum_toVec _ _ _ _ _ _ _ _ (h1 i0 hi0')]
  apply Finset.sum_congr rfl
  intro i1 hi1
  have hi1' := Finset.mem_range.mp hi1
  rw [sum_toVec _ _ _ _ _ _ _ _ (h2 i0 hi0' i1 hi1')]
  apply Finset.sum_congr rfl
  intro i2 hi2
  have hi2' := Finset.mem_range.mp hi2
  rw [sum_toVec _ _ _ _ _ _ _ _ (h3 i0 hi0' i1 hi1' i2 hi2')]
  apply Finset.sum_congr rfl
  intro i3 hi3
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  exact congrArg (fun a : ℂ => a • f_to_vec dim
    (basisOf de fuel (context4 c v0 v1 v2 v3 i0 i1 i2 i3) writer (fun _ => false)))
      (hA i0 hi0' i1 hi1' i2 hi2' i3 (Finset.mem_range.mp hi3))

#verify_clean sum_toVec
#verify_clean fourSum_toVec

end FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
