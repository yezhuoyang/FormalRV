import FormalRV.QParamSpecPPM.GuardedBackwardStructure
import FormalRV.QParamSpecPPM.ScopedGuardedLoopH

/-! Guarded iteration in both resource orders. The local backward contract composes through
every iteration; guard stability follows execution order, independently of address order. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionBackward

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.GuardedRegionComposition (ReadsOnly junk_append error_append)
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

theorem range (dim D R M r p n : Nat) (G : Nat → List Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (hD : D ≤ R) (hr : R ≤ r) (hb : r+p*n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D R M (r+p*k) (r+p*(k+1))
      (G k) (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, i < j → j < n → ReadsOnly (G i) (S j)) :
    Capsule dim D R M r (r+p*n) ((List.range n).flatMap G)
      ((List.range n).foldl (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range n).foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range n) id) (errorFoldL ε L K (List.range n) 0 1)
      (ampFoldL K (List.range n) 1) (ampFoldL L (List.range n) 1)
      (ampFoldL B (List.range n) 1) := by
  induction n with
  | zero =>
    simpa only [List.range_zero, List.flatMap_nil, List.foldl_nil, Nat.mul_zero, Nat.add_zero,
      junkFoldL, errorFoldL, ampFoldL] using skip dim D R M r hD hr (by simpa using hb) hM
  | succ n ih =>
    have hn : r+p*n ≤ M := by rw [Nat.mul_succ] at hb; omega
    have pre := ih hn (fun k hk ↦ hc k (by omega))
      (fun i j hij hj ↦ hread i j hij (by omega))
    have reads : ReadsOnly ((List.range n).flatMap G) (S n) := by
      intro w hw
      obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
      exact hread i n (List.mem_range.mp hi) (by omega) w hw
    simpa only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, junk_append, error_append, junkFoldL, errorFoldL, ampFoldL,
      List.foldl_append, List.foldl_cons, List.foldl_nil] using pre.seq (hc n (by omega)) reads

inductive Chain (dim D R M : Nat) (G : Nat → List Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ) :
    Nat → Nat → List Nat → Prop where
  | nil (r : Nat) : Chain dim D R M G F S J ε K L B r r []
  | cons {a b c k : Nat} {ks : List Nat}
      (head : Capsule dim D R M b c (G k) (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
      (tail : Chain dim D R M G F S J ε K L B a b ks) :
      Chain dim D R M G F S J ε K L B a c (k :: ks)

theorem Chain.foldl {dim D R M r t : Nat} {G : Nat → List Nat} {F S : Nat → BaseCom dim}
    {J : Nat → DensityMat dim → DensityMat dim} {ε K L B : Nat → ℝ} {xs : List Nat}
    (h : Chain dim D R M G F S J ε K L B r t xs)
    (hr : xs.Pairwise (fun i j ↦ ReadsOnly (G i) (S j)))
    {u : Nat} {G0 : List Nat} {P0 S0 : BaseCom dim}
    {J0 : DensityMat dim → DensityMat dim} {e0 K0 L0 B0 : ℝ}
    (h0 : Capsule dim D R M t u G0 P0 S0 J0 e0 K0 L0 B0)
    (hread : ∀ k ∈ xs, ReadsOnly G0 (S k)) :
    Capsule dim D R M r u (G0 ++ xs.flatMap G)
      (xs.foldl (fun C k ↦ Com.useq C (F k)) P0)
      (xs.foldl (fun C k ↦ Com.useq C (S k)) S0) (junkFoldL J xs J0)
      (errorFoldL ε L K xs e0 K0) (ampFoldL K xs K0)
      (ampFoldL L xs L0) (ampFoldL B xs B0) := by
  induction h generalizing u G0 P0 S0 J0 e0 K0 L0 B0 with
  | nil => simpa only [List.flatMap_nil, List.append_nil] using h0
  | @cons b c k ks hh ht ih =>
    obtain ⟨headReads, tailReads⟩ := List.pairwise_cons.mp hr
    have next := h0.seq_backward hh (hread k (by simp))
    have result := ih tailReads next
      (fun j hj w hw ↦ (List.mem_append.mp hw).elim
        (hread j (List.mem_cons_of_mem k hj) w) (headReads j hj w))
    simpa only [List.flatMap_cons, List.append_assoc] using result

theorem foldDown (dim D R M r p n : Nat) (G : Nat → List Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (hD : D ≤ R) (hr : R ≤ r) (hb : r+p*n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D R M (r+p*k) (r+p*(k+1))
      (G k) (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, j < i → i < n → ReadsOnly (G i) (S j)) :
    Capsule dim D R M r (r+p*n) ((List.range n).reverse.flatMap G)
      ((List.range n).reverse.foldl (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range n).reverse.foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range n).reverse id) (errorFoldL ε L K (List.range n).reverse 0 1)
      (ampFoldL K (List.range n).reverse 1) (ampFoldL L (List.range n).reverse 1)
      (ampFoldL B (List.range n).reverse 1) := by
  have chain : Chain dim D R M G F S J ε K L B r (r+p*n) (List.range n).reverse := by
    induction n with
    | zero => simpa using (Chain.nil (G := G) (F := F) (S := S) (J := J)
        (ε := ε) (K := K) (L := L) (B := B) r)
    | succ n ih =>
      have hn : r+p*n ≤ M := by rw [Nat.mul_succ] at hb; omega
      have tail := ih hn (fun k hk ↦ hc k (by omega))
        (fun i j hij hi ↦ hread i j hij (by omega))
      simpa only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append] using Chain.cons (hc n (by omega)) tail
  have reads : (List.range n).reverse.Pairwise (fun i j ↦ ReadsOnly (G i) (S j)) := by
    clear chain
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      have hn : r+p*n ≤ M := by rw [Nat.mul_succ] at hb; omega
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.pairwise_cons]
      exact ⟨fun j hj ↦ hread n j (List.mem_range.mp (List.mem_reverse.mp hj)) (by omega),
        ih hn (fun k hk ↦ hc k (by omega)) (fun i j hij hi ↦ hread i j hij (by omega))⟩
  exact chain.foldl reads (skip dim D R M _ hD (by omega) hb hM) (by simp [ReadsOnly])

#verify_clean range
#verify_clean Chain.foldl
#verify_clean foldDown

end FormalRV.QParamSpecPPM.GuardedRegionBackward
