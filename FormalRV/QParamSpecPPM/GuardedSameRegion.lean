import FormalRV.QParamSpecPPM.ScopedGuardedLoops

/-! Sequential guarded capsules with an empty private-record interval. Execution order is
arbitrary; guard stability and every error/amplification fold follow that actual order. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

theorem same_foldl {dim D M r : Nat} (xs : List Nat) (G : Nat → List Nat)
    (F S : Nat → BaseCom dim) (J : Nat → DensityMat dim → DensityMat dim)
    (ε K L B : Nat → ℝ)
    (hc : ∀ k ∈ xs, Capsule dim D M r r (G k) (F k) (S k) (J k)
      (ε k) (K k) (L k) (B k))
    (hr : xs.Pairwise (fun i j ↦ ReadsOnly (G i) (S j)))
    {G0 : List Nat} {P0 S0 : BaseCom dim} {J0 : DensityMat dim → DensityMat dim}
    {e0 K0 L0 B0 : ℝ}
    (h0 : Capsule dim D M r r G0 P0 S0 J0 e0 K0 L0 B0)
    (hread : ∀ k ∈ xs, ReadsOnly G0 (S k)) :
    Capsule dim D M r r (G0 ++ xs.flatMap G)
      (xs.foldl (fun C k ↦ Com.useq C (F k)) P0)
      (xs.foldl (fun C k ↦ Com.useq C (S k)) S0) (junkFoldL J xs J0)
      (errorFoldL ε L K xs e0 K0) (ampFoldL K xs K0)
      (ampFoldL L xs L0) (ampFoldL B xs B0) := by
  induction xs generalizing G0 P0 S0 J0 e0 K0 L0 B0 with
  | nil => simpa only [List.flatMap_nil, List.append_nil] using h0
  | cons k ks ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hr
    have next := h0.seq (hc k (by simp)) (hread k (by simp))
    have result := ih (fun j hj ↦ hc j (List.mem_cons_of_mem k hj)) ht next
      (fun j hj w hw ↦ (List.mem_append.mp hw).elim
        (hread j (List.mem_cons_of_mem k hj) w) (hh j hj w))
    simpa only [List.flatMap_cons, List.append_assoc] using result

theorem same_down {dim D M r n : Nat} (G : Nat → List Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (hD : D ≤ r) (hb : r ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D M r r (G k) (F k) (S k) (J k)
      (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, j < i → i < n → ReadsOnly (G i) (S j)) :
    Capsule dim D M r r ((List.range n).reverse.flatMap G)
      ((List.range n).reverse.foldl (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range n).reverse.foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range n).reverse id)
      (errorFoldL ε L K (List.range n).reverse 0 1)
      (ampFoldL K (List.range n).reverse 1) (ampFoldL L (List.range n).reverse 1)
      (ampFoldL B (List.range n).reverse 1) := by
  have pairwise : (List.range n).reverse.Pairwise (fun i j ↦ ReadsOnly (G i) (S j)) := by
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.pairwise_cons]
      exact ⟨fun j hj ↦ hread n j (List.mem_range.mp (List.mem_reverse.mp hj)) (by omega),
        ih (fun k hk ↦ hc k (by omega)) (fun i j hij hi ↦ hread i j hij (by omega))⟩
  exact same_foldl _ G F S J ε K L B
    (fun k hk ↦ hc k (List.mem_range.mp (List.mem_reverse.mp hk))) pairwise
    (of_plain (ApproximateRegionComposition.skip dim D M r hD hb hM)) (by simp [ReadsOnly])

#verify_clean same_foldl
#verify_clean same_down

end FormalRV.QParamSpecPPM.GuardedRegionComposition
