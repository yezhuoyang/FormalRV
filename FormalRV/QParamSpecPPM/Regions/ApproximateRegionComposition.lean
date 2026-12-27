import FormalRV.QParamSpecPPM.Regions.RegionComposition
import FormalRV.QParamSpecPPM.Certificates.ExactChannelBounds

/-!
# Approximate composition over fresh record intervals

This module composes approximate local certificates over explicit intervals of fresh VM records. A
`Capsule` records the actual command's preservation of future clean records independently of its
approximation bound. Error and all amplification factors are carried explicitly and generated at each
sequence step (`Capsule.seqConditions`, `Capsule.seq`, `ampFoldL`, `Chain`, `fold`); no parent channel
estimate is an input to a composition rule. `of_exact`, `of_exact_channel` and `Capsule.to_exact` relate
exact and approximate capsules.

## Scope

The strong frame and locality fields cover coherent operations and private classical controls. A
condition on a retained source record needs a separate classical-state invariant: this module does not
assert that dephasing such a record preserves an arbitrary retained state.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub pool_bounds mem_pool)
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.TResourceComposition
open scoped Matrix.Norms.L2Operator

/-- `K` bounds the actual channel on clean inputs, `L` the ideal channel followed
by its resource map, and `B` the resource map itself. The latter is needed when an
already approximate source specification is transferred. -/
structure Capsule (dim D M lo hi : Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε K L B : ℝ) : Prop where
  ordered : lo ≤ hi
  record_after : D ≤ lo
  record_before : hi ≤ M
  syndrome_lt : M < dim
  lowering : ApproxLowersUpToJunkOn (pool M lo hi) Cp Cs J ε
  source_fresh : ∀ w, D ≤ w → ComFresh w Cs
  commutes : ∀ C : BaseCom dim, (∀ w, D ≤ w → ComFresh w C) → JunkCommutesWith J C
  preserves_future : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ,
    CleanOn dim (pool M a b) ρ → CleanOn dim (pool M a b) (J ρ)
  command_preserves : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ,
    CleanOn dim (pool M lo hi) ρ → CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (c_eval Cp ρ)
  frame : ∀ data : List Nat, (∀ w ∈ data, w < D) →
    FrameClosedOn dim data (pool M lo hi) J
  resource_local : ∀ U : Square dim, (∀ w, D ≤ w → CommutesAt U w) → ResourceLocal U J
  error_nonneg : 0 ≤ ε
  target_amp_nonneg : 0 ≤ K
  ideal_amp_nonneg : 0 ≤ L
  junk_amp_nonneg : 0 ≤ B
  target_bound : ∀ ρ, CleanOn dim (pool M lo hi) ρ → ‖c_eval Cp ρ‖ ≤ K * ‖ρ‖
  ideal_lipschitz : ∀ σ τ,
    ‖J (c_eval Cs σ) - J (c_eval Cs τ)‖ ≤ L * ‖σ - τ‖
  junk_lipschitz : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖

/-- Source operations cannot disturb the private record pool or parity workspace. -/
theorem Capsule.source_preserves {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (h : Capsule dim D M lo hi Cp Cs J ε K L B)
    (a b : Nat) (ha : D ≤ a) (hb : b ≤ M) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M a b) ρ) :
    CleanOn dim (pool M a b) (c_eval Cs ρ) := by
  apply cleanOn_c_eval_of_fresh (pool_bounds dim M a b hb h.syndrome_lt) Cs ?_ hρ
  intro w hw
  rw [mem_pool] at hw
  have hD := h.record_after.trans (h.ordered.trans h.record_before)
  exact h.source_fresh w (by omega)

/-- Scalar intervals discharge the existing structural sequence side conditions. -/
theorem Capsule.seqConditions {dim D M a b c : Nat}
    {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
    {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (h1 : Capsule dim D M a b P1 S1 J1 e1 K1 L1 B1)
    (h2 : Capsule dim D M b c P2 S2 J2 e2 K2 L2 B2) :
    StructuralCertificate.SeqConditions (pool M a c) (pool M a b) (pool M b c)
      P1 S2 J1 J2 e2 K1 L2 := by
  refine ⟨h1.commutes S2 h2.source_fresh, ?_, ?_, h2.error_nonneg,
    h2.ideal_amp_nonneg, ?_, h2.ideal_lipschitz⟩
  · intro ρ hρ
    exact cleanOn_mono (pool_sub M a c a b (le_refl a) h2.ordered) hρ
  · intro ρ hρ
    exact h1.command_preserves b c (le_refl b) h2.record_before ρ
      (cleanOn_mono (pool_sub M a c a b (le_refl a) h2.ordered) hρ)
      (cleanOn_mono (pool_sub M a c b c h1.ordered (le_refl c)) hρ)
  · intro ρ hρ
    exact h1.target_bound ρ
      (cleanOn_mono (pool_sub M a c a b (le_refl a) h2.ordered) hρ)

/-- Only child capsules are inputs. The parent error and three amplifications are
generated, including exact future-resource and frame guarantees. -/
theorem Capsule.seq {dim D M a b c : Nat}
    {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
    {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (h1 : Capsule dim D M a b P1 S1 J1 e1 K1 L1 B1)
    (h2 : Capsule dim D M b c P2 S2 J2 e2 K2 L2 B2) :
    Capsule dim D M a c (Com.useq P1 P2) (Com.useq S1 S2) (J2 ∘ J1)
      (L2 * e1 + e2 * K1) (K2 * K1) (L2 * L1) (B2 * B1) := by
  have hs := h1.seqConditions h2
  refine {
    ordered := h1.ordered.trans h2.ordered
    record_after := h1.record_after
    record_before := h2.record_before
    syndrome_lt := h1.syndrome_lt
    lowering := approxLowersUpToJunkOn_useq h1.lowering h2.lowering hs.commutes
      hs.initial hs.preserves hs.error_nonneg hs.ideal_amp_nonneg hs.target_bound
      hs.ideal_lipschitz
    source_fresh := fun w hw => ⟨h1.source_fresh w hw, h2.source_fresh w hw⟩
    commutes := fun C hC => junkCommutesWith_comp (h1.commutes C hC) (h2.commutes C hC)
    preserves_future := fun x y hx hy ρ hρ => h2.preserves_future x y hx hy _
      (h1.preserves_future x y (h2.ordered.trans hx) hy ρ hρ)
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
    junk_lipschitz := ?_ }
  · intro x y hx hy ρ hρ hV
    exact h2.command_preserves x y hx hy _ (hs.preserves ρ hρ)
      (h1.command_preserves x y (h2.ordered.trans hx) hy ρ (hs.initial ρ hρ) hV)
  · intro data hd
    exact QuarterFrameClosure.frameClosed_comp (h1.frame data hd) (h2.frame data hd)
      hs.initial (fun ρ hρ => h1.preserves_future b c (le_refl b) h2.record_before ρ
        (cleanOn_mono (pool_sub M a c b c h1.ordered (le_refl c)) hρ))
  · intro ρ hρ
    calc
      ‖c_eval (Com.useq P1 P2) ρ‖ ≤ K2 * ‖c_eval P1 ρ‖ :=
        h2.target_bound _ (hs.preserves ρ hρ)
      _ ≤ K2 * (K1 * ‖ρ‖) :=
        mul_le_mul_of_nonneg_left (hs.target_bound ρ hρ) h2.target_amp_nonneg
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

/-- An exact clean-input capsule alone does not imply global regularity of an
arbitrary resource map. Supply its local Lipschitz theorem; actual/source channel
bounds are then computed by the existing BaseCom bound interpreter. -/
theorem of_exact {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim}
    (h : RegionComposition.Capsule dim D M lo hi Cp Cs J)
    (B : ℝ) (hB : 0 ≤ B)
    (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖) :
    Capsule dim D M lo hi Cp Cs J 0 (ExactChannelBounds.factor Cp)
      (B * ExactChannelBounds.factor Cs) B := by
  refine {
    ordered := h.ordered, record_after := h.record_after,
    record_before := h.record_before, syndrome_lt := h.syndrome_lt,
    lowering := approxLowersUpToJunkOn_of_exact h.lowering,
    source_fresh := h.source_fresh, commutes := h.commutes,
    preserves_future := h.preserves_future, command_preserves := h.command_preserves,
    frame := h.frame, resource_local := h.resource_local,
    error_nonneg := le_refl 0, target_amp_nonneg := ExactChannelBounds.factor_nonneg Cp,
    ideal_amp_nonneg := mul_nonneg hB (ExactChannelBounds.factor_nonneg Cs),
    junk_amp_nonneg := hB,
    target_bound := fun ρ _ => ExactChannelBounds.channel_bound Cp ρ,
    ideal_lipschitz := ?_, junk_lipschitz := hJ }
  intro σ τ
  exact (hJ _ _).trans (by simpa only [mul_assoc] using!
    mul_le_mul_of_nonneg_left (ExactChannelBounds.channel_lipschitz Cs σ τ) hB)

/-- A represented local resource channel gets its Lipschitz proof automatically. -/
theorem of_exact_channel {dim D M lo hi : Nat} {Cp Cs Cj : BaseCom dim}
    (h : RegionComposition.Capsule dim D M lo hi Cp Cs (c_eval Cj)) :
    Capsule dim D M lo hi Cp Cs (c_eval Cj) 0 (ExactChannelBounds.factor Cp)
      (ExactChannelBounds.factor Cj * ExactChannelBounds.factor Cs)
      (ExactChannelBounds.factor Cj) :=
  of_exact h _ (ExactChannelBounds.factor_nonneg Cj) (ExactChannelBounds.channel_lipschitz Cj)

theorem skip (dim D M r : Nat) (hr : D ≤ r) (hb : r ≤ M) (hM : M < dim) :
    Capsule dim D M r r Com.cskip Com.cskip id 0 1 1 1 := by
  simpa only [ExactChannelBounds.factor, one_mul] using!
    of_exact (RegionComposition.exact_operation dim D M r hr hb hM Com.cskip
      (fun _ _ => trivial)) 1 zero_le_one
      (fun σ τ => by simp only [id_eq, one_mul, le_refl])

/-- Zero-error summaries recover the existing exact interval interface. -/
theorem Capsule.to_exact {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {K L B : ℝ}
    (h : Capsule dim D M lo hi Cp Cs J 0 K L B) :
    RegionComposition.Capsule dim D M lo hi Cp Cs J :=
  ⟨h.ordered, h.record_after, h.record_before, h.syndrome_lt,
    approxLowersUpToJunkOn_zero_iff.mp h.lowering, h.source_fresh, h.commutes,
    h.preserves_future, h.frame, h.resource_local⟩

/-- Products use the same chronological order as the command and error folds. -/
def ampFoldL (A : Nat → ℝ) (xs : List Nat) (seed : ℝ) : ℝ :=
  xs.foldl (fun acc k => A k * acc) seed

/-- An ordered stream carries only local capsules; repeated labels are permitted
when their instantiated local resource contracts hold at the corresponding cursor. -/
inductive Chain (dim D M : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ) :
    Nat → Nat → List Nat → Prop where
  | nil (r : Nat) : Chain dim D M F S J ε K L B r r []
  | cons {a b c : Nat} {k : Nat} {ks : List Nat}
      (head : Capsule dim D M a b (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
      (tail : Chain dim D M F S J ε K L B b c ks) :
      Chain dim D M F S J ε K L B a c (k :: ks)

/-- Fold an arbitrary ordered stream onto a previously certified prefix. -/
theorem Chain.foldl {dim D M r t : Nat} {F S : Nat → BaseCom dim}
    {J : Nat → DensityMat dim → DensityMat dim} {ε K L B : Nat → ℝ} {xs : List Nat}
    (h : Chain dim D M F S J ε K L B r t xs)
    {a : Nat} {Cp Cs : BaseCom dim} {J0 : DensityMat dim → DensityMat dim}
    {e0 K0 L0 B0 : ℝ} (h0 : Capsule dim D M a r Cp Cs J0 e0 K0 L0 B0) :
    Capsule dim D M a t
      (xs.foldl (fun C k => Com.useq C (F k)) Cp)
      (xs.foldl (fun C k => Com.useq C (S k)) Cs) (junkFoldL J xs J0)
      (errorFoldL ε L K xs e0 K0) (ampFoldL K xs K0)
      (ampFoldL L xs L0) (ampFoldL B xs B0) := by
  induction h generalizing a Cp Cs J0 e0 K0 L0 B0 with
  | nil r => exact h0
  | cons hh ht ih => exact ih (h0.seq hh)

theorem Chain.closed {dim D M r t : Nat} {F S : Nat → BaseCom dim}
    {J : Nat → DensityMat dim → DensityMat dim} {ε K L B : Nat → ℝ} {xs : List Nat}
    (h : Chain dim D M F S J ε K L B r t xs)
    (hr : D ≤ r) (hb : r ≤ M) (hM : M < dim) :
    Capsule dim D M r t
      (xs.foldl (fun C k => Com.useq C (F k)) Com.cskip)
      (xs.foldl (fun C k => Com.useq C (S k)) Com.cskip) (junkFoldL J xs id)
      (errorFoldL ε L K xs 0 1) (ampFoldL K xs 1)
      (ampFoldL L xs 1) (ampFoldL B xs 1) :=
  h.foldl (skip dim D M r hr hb hM)

theorem Chain.append {dim D M a b c : Nat} {F S : Nat → BaseCom dim}
    {J : Nat → DensityMat dim → DensityMat dim} {ε K L B : Nat → ℝ} {xs ys : List Nat}
    (hx : Chain dim D M F S J ε K L B a b xs)
    (hy : Chain dim D M F S J ε K L B b c ys) :
    Chain dim D M F S J ε K L B a c (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons hh ht ih => exact .cons hh (ih hy)

/-- One symbolic loop body, instantiated at each ordinal, produces a complete
loop certificate. All resource and amplification obligations remain local. -/
theorem fold (dim D M r p n : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (hr : D ≤ r) (hb : r + p * n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D M (r + p * k) (r + p * (k + 1))
      (F k) (S k) (J k) (ε k) (K k) (L k) (B k)) :
    Capsule dim D M r (r + p * n)
      ((List.range n).foldl (fun C k => Com.useq C (F k)) Com.cskip)
      ((List.range n).foldl (fun C k => Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range n) id) (errorFoldL ε L K (List.range n) 0 1)
      (ampFoldL K (List.range n) 1) (ampFoldL L (List.range n) 1)
      (ampFoldL B (List.range n) 1) := by
  have hs : Chain dim D M F S J ε K L B r (r + p * n) (List.range n) := by
    induction n with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero, List.range_zero] using!
        (Chain.nil (dim := dim) (D := D) (M := M) (F := F) (S := S) (J := J)
          (ε := ε) (K := K) (L := L) (B := B) r)
    | succ n ih =>
      have hn : r + p * n ≤ M := by rw [Nat.mul_succ] at hb; omega
      have hp := ih hn (fun k hk => hc k (by omega))
      have hl : Chain dim D M F S J ε K L B (r + p * n) (r + p * (n + 1)) [n] :=
        .cons (hc n (by omega)) (.nil _)
      simpa only [List.range_succ] using! hp.append hl
  exact hs.closed hr (by omega) hM

#verify_clean Capsule.seqConditions
#verify_clean Capsule.source_preserves
#verify_clean Capsule.seq
#verify_clean of_exact
#verify_clean of_exact_channel
#verify_clean Capsule.to_exact
#verify_clean Chain.foldl
#verify_clean Chain.closed
#verify_clean fold

end FormalRV.QParamSpecPPM.ApproximateRegionComposition
