import FormalRV.QParamSpecPPM.Regions.ApproximateRegionComposition

/-!
# Descending execution over allocated record intervals

This module handles descending execution over explicitly allocated record intervals. Its `Capsule` adds a
local contract that preserves earlier disjoint private intervals, including the shared parity workspace;
that contract is not inferred from an approximation bound. `Capsule.seq_backward`, `skip`, `Chain`,
`Chain.foldl`, `Chain.closed` and `foldDown` compose such capsules. This permits the actual
descending-binder allocation without relabeling physical records.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateRegionBackward

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub)
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TResourceComposition
open scoped Matrix.Norms.L2Operator

/-- Earlier private intervals are separate from retained source data: the lower
record floor `R ≤ a` is essential for the actual command's preservation obligation. -/
structure Capsule (dim D R M lo hi : Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε K L B : ℝ) : Prop
    extends ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J ε K L B where
  record_floor : R ≤ lo
  floor_after_data : D ≤ R
  preserves_past : ∀ a b, R ≤ a → b ≤ lo → ∀ ρ,
    CleanOn dim (pool M a b) ρ → CleanOn dim (pool M a b) (J ρ)
  command_preserves_past : ∀ a b, R ≤ a → b ≤ lo → ∀ ρ,
    CleanOn dim (pool M lo hi) ρ → CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (c_eval Cp ρ)

/-- Execute the higher interval first, then its adjacent lower interval. The
error recurrence follows execution order, independently of address order. -/
theorem Capsule.seq_backward {dim D R M a b c : Nat}
    {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
    {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (h1 : Capsule dim D R M b c P1 S1 J1 e1 K1 L1 B1)
    (h2 : Capsule dim D R M a b P2 S2 J2 e2 K2 L2 B2) :
    Capsule dim D R M a c (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1)
      (L2 * e1 + e2 * K1) (K2 * K1) (L2 * L1) (B2 * B1) := by
  have initial : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M b c) ρ :=
    fun _ hρ => cleanOn_mono (pool_sub M a c b c h2.ordered (le_refl c)) hρ
  have low : ∀ ρ, CleanOn dim (pool M a c) ρ → CleanOn dim (pool M a b) ρ :=
    fun _ hρ => cleanOn_mono (pool_sub M a c a b (le_refl a) h1.ordered) hρ
  have delivered : ∀ ρ, CleanOn dim (pool M a c) ρ →
      CleanOn dim (pool M a b) (c_eval P1 ρ) :=
    fun ρ hρ => h1.command_preserves_past a b h2.record_floor (le_refl b)
      ρ (initial ρ hρ) (low ρ hρ)
  refine {
    record_floor := h2.record_floor
    floor_after_data := h2.floor_after_data
    ordered := h2.ordered.trans h1.ordered
    record_after := h2.record_after
    record_before := h1.record_before
    syndrome_lt := h1.syndrome_lt
    lowering := approxLowersUpToJunkOn_useq h1.lowering h2.lowering
      (h1.commutes S2 h2.source_fresh) initial delivered h2.error_nonneg
      h2.ideal_amp_nonneg (fun ρ hρ => h1.target_bound ρ (initial ρ hρ))
      h2.ideal_lipschitz
    source_fresh := fun w hw => ⟨h1.source_fresh w hw, h2.source_fresh w hw⟩
    commutes := fun C hC => junkCommutesWith_comp (h1.commutes C hC) (h2.commutes C hC)
    preserves_future := fun x y hx hy ρ hρ =>
      h2.preserves_future x y (h1.ordered.trans hx) hy _
        (h1.preserves_future x y hx hy ρ hρ)
    command_preserves := ?_
    frame := ?_
    resource_local := fun U hU =>
      resourceLocal_comp U J1 J2 (h1.resource_local U hU) (h2.resource_local U hU)
    error_nonneg := add_nonneg (mul_nonneg h2.ideal_amp_nonneg h1.error_nonneg)
      (mul_nonneg h2.error_nonneg h1.target_amp_nonneg)
    target_amp_nonneg := mul_nonneg h2.target_amp_nonneg h1.target_amp_nonneg
    ideal_amp_nonneg := mul_nonneg h2.ideal_amp_nonneg h1.ideal_amp_nonneg
    junk_amp_nonneg := mul_nonneg h2.junk_amp_nonneg h1.junk_amp_nonneg
    target_bound := ?_
    ideal_lipschitz := ?_
    junk_lipschitz := ?_
    preserves_past := fun x y hx hy ρ hρ => h2.preserves_past x y hx hy _
      (h1.preserves_past x y hx (hy.trans h2.ordered) ρ hρ)
    command_preserves_past := ?_ }
  · intro x y hx hy ρ hρ hV
    exact h2.command_preserves x y (h1.ordered.trans hx) hy _ (delivered ρ hρ)
      (h1.command_preserves x y hx hy ρ (initial ρ hρ) hV)
  · intro data hd
    exact QuarterFrameClosure.frameClosed_comp (h1.frame data hd) (h2.frame data hd)
      initial (fun ρ hρ => h1.preserves_past a b h2.record_floor (le_refl b) ρ (low ρ hρ))
  · intro ρ hρ
    calc
      ‖c_eval (Com.useq P1 P2) ρ‖ ≤ K2 * ‖c_eval P1 ρ‖ :=
        h2.target_bound _ (delivered ρ hρ)
      _ ≤ K2 * (K1 * ‖ρ‖) := mul_le_mul_of_nonneg_left
        (h1.target_bound ρ (initial ρ hρ)) h2.target_amp_nonneg
      _ = (K2 * K1) * ‖ρ‖ := (mul_assoc _ _ _).symm
  · intro σ τ
    have he (ρ : DensityMat dim) :
        (J2 ∘ J1) (c_eval (Com.useq S1 S2) ρ) =
          J2 (c_eval S2 (J1 (c_eval S1 ρ))) := by
      simp only [Function.comp_apply, c_eval_useq]
      rw [h1.commutes S2 h2.source_fresh]
    rw [he σ, he τ]
    exact (h2.ideal_lipschitz _ _).trans (by
      simpa only [mul_assoc] using!
        mul_le_mul_of_nonneg_left (h1.ideal_lipschitz σ τ) h2.ideal_amp_nonneg)
  · intro σ τ
    exact (h2.junk_lipschitz (J1 σ) (J1 τ)).trans (by
      simpa only [Function.comp_apply, mul_assoc] using!
        mul_le_mul_of_nonneg_left (h1.junk_lipschitz σ τ) h2.junk_amp_nonneg)
  · intro x y hx hy ρ hρ hV
    exact h2.command_preserves_past x y hx hy _ (delivered ρ hρ)
      (h1.command_preserves_past x y hx (hy.trans h2.ordered) ρ (initial ρ hρ) hV)

theorem skip (dim D R M r : Nat) (hD : D ≤ R) (hr : R ≤ r) (hb : r ≤ M) (hM : M < dim) :
    Capsule dim D R M r r Com.cskip Com.cskip id 0 1 1 1 :=
  { toCapsule := ApproximateRegionComposition.skip dim D M r (hD.trans hr) hb hM
    record_floor := hr
    floor_after_data := hD
    preserves_past := fun _ _ _ _ _ hρ => hρ
    command_preserves_past := fun _ _ _ _ _ _ hρ => hρ }

/-- A local stream in decreasing address order; labels retain execution order. -/
inductive Chain (dim D R M : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ) :
    Nat → Nat → List Nat → Prop where
  | nil (r : Nat) : Chain dim D R M F S J ε K L B r r []
  | cons {a b c : Nat} {k : Nat} {ks : List Nat}
      (head : Capsule dim D R M b c (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
      (tail : Chain dim D R M F S J ε K L B a b ks) :
      Chain dim D R M F S J ε K L B a c (k :: ks)

/-- The seeded fold derives every parent estimate and both directions of fresh
pool preservation exclusively from the local capsules. -/
theorem Chain.foldl {dim D R M r t : Nat} {F S : Nat → BaseCom dim}
    {J : Nat → DensityMat dim → DensityMat dim} {ε K L B : Nat → ℝ} {xs : List Nat}
    (h : Chain dim D R M F S J ε K L B r t xs)
    {u : Nat} {Cp Cs : BaseCom dim} {J0 : DensityMat dim → DensityMat dim}
    {e0 K0 L0 B0 : ℝ} (h0 : Capsule dim D R M t u Cp Cs J0 e0 K0 L0 B0) :
    Capsule dim D R M r u
      (xs.foldl (fun C k => Com.useq C (F k)) Cp)
      (xs.foldl (fun C k => Com.useq C (S k)) Cs) (junkFoldL J xs J0)
      (errorFoldL ε L K xs e0 K0) (ampFoldL K xs K0)
      (ampFoldL L xs L0) (ampFoldL B xs B0) := by
  induction h generalizing u Cp Cs J0 e0 K0 L0 B0 with
  | nil => exact h0
  | cons hh ht ih => exact ih (h0.seq_backward hh)

theorem Chain.closed {dim D R M r t : Nat} {F S : Nat → BaseCom dim}
    {J : Nat → DensityMat dim → DensityMat dim} {ε K L B : Nat → ℝ} {xs : List Nat}
    (h : Chain dim D R M F S J ε K L B r t xs)
    (hD : D ≤ R) (ht : R ≤ t) (hb : t ≤ M) (hM : M < dim) :
    Capsule dim D R M r t
      (xs.foldl (fun C k => Com.useq C (F k)) Com.cskip)
      (xs.foldl (fun C k => Com.useq C (S k)) Com.cskip) (junkFoldL J xs id)
      (errorFoldL ε L K xs 0 1) (ampFoldL K xs 1)
      (ampFoldL L xs 1) (ampFoldL B xs 1) :=
  h.foldl (skip dim D R M t hD ht hb hM)

/-- The actual descending binder uses physical interval `r+p*k .. r+p*(k+1)`;
the command and generated error traverse `range n` in reverse. -/
theorem foldDown (dim D R M r p n : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (hD : D ≤ R) (hr : R ≤ r) (hb : r + p * n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D R M (r + p * k) (r + p * (k + 1))
      (F k) (S k) (J k) (ε k) (K k) (L k) (B k)) :
    Capsule dim D R M r (r + p * n)
      ((List.range n).reverse.foldl (fun C k => Com.useq C (F k)) Com.cskip)
      ((List.range n).reverse.foldl (fun C k => Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range n).reverse id)
      (errorFoldL ε L K (List.range n).reverse 0 1)
      (ampFoldL K (List.range n).reverse 1) (ampFoldL L (List.range n).reverse 1)
      (ampFoldL B (List.range n).reverse 1) := by
  have hs : Chain dim D R M F S J ε K L B r (r + p * n) (List.range n).reverse := by
    induction n with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.reverse_nil] using!
        (Chain.nil (dim := dim) (D := D) (R := R) (M := M) (F := F) (S := S) (J := J)
          (ε := ε) (K := K) (L := L) (B := B) r)
    | succ n ih =>
      have hn : r + p * n ≤ M := by rw [Nat.mul_succ] at hb; omega
      have hp := ih hn (fun k hk => hc k (by omega))
      simpa only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append] using! (Chain.cons (hc n (by omega)) hp)
  exact hs.closed hD (by omega) hb hM

#verify_clean Capsule.seq_backward
#verify_clean Chain.foldl
#verify_clean Chain.closed
#verify_clean foldDown

end FormalRV.QParamSpecPPM.ApproximateRegionBackward
