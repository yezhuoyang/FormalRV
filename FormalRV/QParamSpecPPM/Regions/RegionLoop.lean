import FormalRV.QParamSpecPPM.Regions.RegionComposition

/-! Iteration of interval certificates without unrolling a program parameter. -/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpecPPM.Junk

theorem junk_append {dim : Nat} (J : Nat → DensityMat dim → DensityMat dim)
    (xs ys : List Nat) (J0 : DensityMat dim → DensityMat dim) :
    junkFoldL J (xs++ys) J0 = junkFoldL J ys (junkFoldL J xs J0) := by
  induction xs generalizing J0 with
  | nil => rfl
  | cons x xs ih => exact ih (J x ∘ J0)

theorem fold (dim D M r p n : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim)
    (hr : D≤r) (hb : r+p*n≤M) (hM : M<dim)
    (hc : ∀ k<n, Capsule dim D M (r+p*k) (r+p*(k+1)) (F k) (S k) (J k)) :
    Capsule dim D M r (r+p*n)
      ((List.range n).foldl (fun C k => Com.useq C (F k)) Com.cskip)
      ((List.range n).foldl (fun C k => Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range n) id) := by
  induction n with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.foldl_nil, junkFoldL] using
      exact_operation dim D M r hr (by simpa using hb) hM Com.cskip (fun _ _ => trivial)
  | succ n ih =>
    have hn : r+p*n≤M := by rw [Nat.mul_succ] at hb; omega
    have hfirst := ih hn (fun k hk => hc k (by omega))
    have hlast := hc n (by omega)
    have h := hfirst.seq hlast
    simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      junk_append, junkFoldL] using h

#verify_clean fold
end FormalRV.QParamSpecPPM.RegionComposition
