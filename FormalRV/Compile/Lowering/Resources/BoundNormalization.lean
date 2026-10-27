import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.Compile.Index.IndexScope

/-!
# Index folding preserves binder freedom

This module proves that the index folder preserves the lexical condition required by a loop bound:
`coefficient_free`, `append_free`, `combine_free` and `fold_free` show that `foldIndex` and its helpers keep
an expression free of a binder that it was free of.
-/

namespace FormalRV.Compile.BoundNormalization

open FormalRV.QEC.Parametric (IdxExpr)
open ArtifactSurface IndexScope

theorem coefficient_free (v : String) (e : IdxExpr) (h : absent v e = true) :
    absent v (coefficient e).1 = true := by
  unfold coefficient
  split <;> simp_all [absent]

theorem append_free (v : String) (a b : IdxExpr)
    (ha : absent v a = true) (hb : absent v b = true) :
    absent v (appendSum a b) = true := by
  induction b generalizing a <;> simp_all [appendSum, absent]

theorem combine_free (v : String) (a b : IdxExpr)
    (ha : absent v a = true) (hb : absent v b = true) :
    absent v (combineSum a b) = true := by
  simp only [combineSum]
  split
  · simp [absent, coefficient_free v a ha]
  · exact append_free v a b ha hb

set_option maxHeartbeats 1000000 in
theorem fold_free (v : String) (e : IdxExpr) (h : absent v e = true) :
    absent v (foldIndex e) = true := by
  induction e <;> simp only [foldIndex]
  all_goals repeat' split
  all_goals simp_all [absent, combine_free]

#verify_clean coefficient_free
#verify_clean append_free
#verify_clean combine_free
#verify_clean fold_free

end FormalRV.Compile.BoundNormalization
