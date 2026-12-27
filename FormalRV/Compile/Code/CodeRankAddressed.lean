import FormalRV.Compile.Code.CodeRankCertificate
import FormalRV.Compile.Code.AddressedPauliMatrix
import Mathlib.LinearAlgebra.StdBasis

/-!
# Rank of distinct virtual parent blocks

Each used block contributes one copy of the actual declared stabilizer span. Block indices are
drawn from the existing deduplicated address table, so several logical factors in one block
do not duplicate its code. Injective linear placement preserves these ranks without geometry.
-/

namespace FormalRV.Compile.CodeRankAddressed

open FormalRV.QParamQEC.Syntax
open CodeRankCertificate
open scoped BigOperators

variable (B : Type*) [Fintype B] [DecidableEq B]

def blockRows (code : CodeBlock) (i : Σ _ : B, Fin code.stabs.length) :
    B → BinaryVector code.n := Pi.single i.1 (row code i.2)

variable {code : CodeBlock}

def blockBasis (w : Witness code) (i : Σ _ : B, Fin w.rank) : B → BinaryVector code.n :=
  Pi.single i.1 (w.basis i.2)

omit [Fintype B] in
theorem blockBasis_independent (w : Witness code) (hw : w.Valid) :
    LinearIndependent (ZMod 2) (blockBasis B w) :=
  Pi.linearIndependent_single (fun _ : B ↦ w.basis) (fun _ ↦ w.independent hw)

omit [Fintype B] in
theorem block_span_eq (w : Witness code) (hw : w.Valid) :
    Submodule.span (ZMod 2) (Set.range (blockRows B code)) =
      Submodule.span (ZMod 2) (Set.range (blockBasis B w)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b, i⟩, rfl⟩
    change LinearMap.single (ZMod 2) (fun _ : B ↦ BinaryVector code.n) b (row code i) ∈ _
    rw [← hw.2 i, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, j⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b, i⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨b, w.basisIndex i⟩, rfl⟩

/-- Every distinct parent block contributes exactly the checked rank of the actual code. -/
theorem block_rank (w : Witness code) (hw : w.Valid) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (blockRows B code))) =
      Fintype.card B * w.rank := by
  rw [block_span_eq B w hw]
  simpa using! finrank_span_eq_card (blockBasis_independent B w hw)

private theorem merged_span_mono {V I J : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s : I → V) (t : J → V)
    (hst : Submodule.span (ZMod 2) (Set.range s) ≤ Submodule.span (ZMod 2) (Set.range t))
    (target : V) :
    Submodule.span (ZMod 2) (Set.range (MergedRank.merged (K := ZMod 2) s target)) ≤
      Submodule.span (ZMod 2) (Set.range (MergedRank.merged (K := ZMod 2) t target)) := by
  let out := Submodule.span (ZMod 2) (Set.range (MergedRank.merged (K := ZMod 2) t target))
  have hle : Submodule.span (ZMod 2) (Set.range t) ≤
      out.comap (LinearMap.inl (ZMod 2) V (ZMod 2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨some (some i), rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  cases i with
  | none => exact Submodule.subset_span ⟨none, rfl⟩
  | some i =>
      cases i with
      | none => exact Submodule.subset_span ⟨some none, rfl⟩
      | some i => exact hle (hst (Submodule.subset_span (Set.mem_range_self i)))

theorem merged_span_congr {V I J : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (s : I → V) (t : J → V)
    (hst : Submodule.span (ZMod 2) (Set.range s) = Submodule.span (ZMod 2) (Set.range t))
    (target : V) :
    Submodule.span (ZMod 2) (Set.range (MergedRank.merged (K := ZMod 2) s target)) =
      Submodule.span (ZMod 2) (Set.range (MergedRank.merged (K := ZMod 2) t target)) :=
  le_antisymm (merged_span_mono s t hst.le target) (merged_span_mono t s hst.ge target)

def blockDot (dual : B → BinaryVector n) : (B → BinaryVector n) →ₗ[ZMod 2] ZMod 2 :=
  ∑ b, (dot (dual b)).comp (LinearMap.proj b)

def separates (w : Witness code) (target dual : B → BinaryVector code.n) : Bool :=
  decide ((∀ i, blockDot B dual (blockBasis B w i) = 0) ∧ blockDot B dual target ≠ 0)

theorem block_not_mem_of_separates (w : Witness code) (hw : w.Valid)
    (target dual : B → BinaryVector code.n) (h : separates B w target dual = true) :
    target ∉ Submodule.span (ZMod 2) (Set.range (blockRows B code)) := by
  have hd : (∀ i, blockDot B dual (blockBasis B w i) = 0) ∧ blockDot B dual target ≠ 0 := by
    simpa [separates] using! h
  rw [block_span_eq B w hw]
  have hle : Submodule.span (ZMod 2) (Set.range (blockBasis B w)) ≤ (blockDot B dual).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hd.1 i
  exact fun hm ↦ hd.2 (hle hm)

theorem merged_block_rank (w : Witness code) (hw : w.Valid)
    (target dual : B → BinaryVector code.n) (h : separates B w target dual = true) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (blockRows B code) target))) =
        Fintype.card B * w.rank + 2 := by
  rw [merged_span_congr _ _ (block_span_eq B w hw)]
  have hp := block_not_mem_of_separates B w hw target dual h
  rw [block_span_eq B w hw] at hp
  simpa using! MergedRank.merged_rank _ _ (blockBasis_independent B w hw) hp

/-- Injective ambient placement preserves the rank of all distinct parent blocks. -/
theorem placed_block_rank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (w : Witness code) (hw : w.Valid)
    (placement : (B → BinaryVector code.n) →ₗ[ZMod 2] V)
    (hinj : Function.Injective placement) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (placement ∘ blockRows B code))) = Fintype.card B * w.rank := by
  have hspan := congrArg (Submodule.map placement) (block_span_eq B w hw)
  simp only [Submodule.map_span, ← Set.range_comp] at hspan
  rw [hspan]
  simpa using! finrank_span_eq_card ((blockBasis_independent B w hw).map' placement
    (LinearMap.ker_eq_bot.mpr hinj))

/-- A virtual coordinate injection, implemented by summing actual destination unit vectors. -/
def coordinatePush {I P : Type*} [Fintype I] [DecidableEq P] (place : I → P) :
    (I → ZMod 2) →ₗ[ZMod 2] (P → ZMod 2) :=
  ∑ i, (LinearMap.single (ZMod 2) (fun _ : P ↦ ZMod 2) (place i)).comp (LinearMap.proj i)

theorem coordinatePush_at {I P : Type*} [Fintype I] [DecidableEq P]
    (place : I → P) (hinj : Function.Injective place) (v : I → ZMod 2) (i : I) :
    coordinatePush place v (place i) = v i := by
  classical
  simp [coordinatePush, LinearMap.sum_apply, Pi.single_apply,
    hinj.eq_iff]

/-- Finite injectivity checking suffices for placement; no rank-preservation premise is supplied. -/
theorem coordinatePush_injective {I P : Type*} [Fintype I] [DecidableEq I] [DecidableEq P]
    (place : I → P) (h : decide (Function.Injective place) = true) :
    Function.Injective (coordinatePush place) := by
  have hinj : Function.Injective place := of_decide_eq_true h
  intro v w hvw
  funext i
  have hpoint := congrFun hvw (place i)
  simpa only [coordinatePush_at place hinj] using! hpoint

/-- Count the compiler's existing deduplicated virtual address table. -/
abbrev Blocks (fs : List TranslationValidation.GroundFactor) :=
  Fin (AddressedPauliMatrix.addresses fs).length

theorem addressed_parent_rank (w : Witness code) (hw : w.Valid)
    (fs : List TranslationValidation.GroundFactor) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (blockRows (Blocks fs) code))) =
        (AddressedPauliMatrix.addresses fs).length * w.rank := by
  simpa using! block_rank (Blocks fs) w hw

theorem addressed_merged_logical_count (c : CodeRankCertificate.Certificate code)
    (fs : List TranslationValidation.GroundFactor)
    (target dual : Blocks fs → BinaryVector code.n)
    (h : separates (Blocks fs) c.witness target dual = true) :
    (AddressedPauliMatrix.addresses fs).length * code.n + 1 -
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range (MergedRank.merged (K := ZMod 2) (blockRows (Blocks fs) code) target))) =
      (AddressedPauliMatrix.addresses fs).length * code.k - 1 := by
  rw [merged_block_rank (Blocks fs) c.witness c.valid target dual h]
  simp only [Fintype.card_fin]
  have hr := congrArg ((AddressedPauliMatrix.addresses fs).length * ·) c.rank_correct
  dsimp only at hr
  rw [Nat.mul_add, c.witness.finrank c.valid] at hr
  omega

#verify_clean blockBasis_independent
#verify_clean block_span_eq
#verify_clean block_rank
#verify_clean merged_span_congr
#verify_clean block_not_mem_of_separates
#verify_clean merged_block_rank
#verify_clean placed_block_rank
#verify_clean coordinatePush_at
#verify_clean coordinatePush_injective
#verify_clean addressed_parent_rank
#verify_clean addressed_merged_logical_count

end FormalRV.Compile.CodeRankAddressed
