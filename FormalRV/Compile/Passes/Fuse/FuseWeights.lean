import FormalRV.Compile.Passes.Layout.LayoutSim

/-!
# Unequal branch weights (`fuse-ccz`, docs §8.12)

The fusions before `fuse-ccz` paired source and target branches of equal weight
(`mix_split`, `forall₂_of_all`).  A `|T⟩` injection's branches weigh `¼` or `1/16`, and the
teleported `CCZ`'s `2⁻⁶ · 8⁻ᵏ`.  `SimR` compares target lists by their mixture, so a target
branch may be cut into parts of any weights summing to one:

* `simR_reassign`: each source branch `i` is paired with the part `r i` of the target branch
  `φ i`; when the parts of every target branch sum to one, the source simulates the target.
* `prodL`, `sum_prodL`: branches indexed by tuples of outcomes, and a sum of products over them
  is the product of the sums (the fibre sums of `simR_reassign` factorise over the steps).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.Compile.Passes.QecSemantics
open Classical

/-! ## §1. Regrouping a sum by a map -/

section regroup

variable {ι κ M : Type*} [DecidableEq κ] [AddCommMonoid M] [Module ℂ M]

theorem sum_regroup (J : List κ) (hJ : J.Nodup) (φ : ι → κ) (r : ι → ℂ) (h : κ → M) :
    ∀ (I : List ι), (∀ i ∈ I, φ i ∈ J) →
      (I.map (fun i ↦ r i • h (φ i))).sum =
        (J.map (fun j ↦ ((I.filter (fun i ↦ decide (φ i = j))).map r).sum • h j)).sum
  | [], _ => by simp
  | i :: I, hφ => by
      have ih := sum_regroup J hJ φ r h I (fun i' hi' ↦ hφ i' (List.mem_cons_of_mem _ hi'))
      have hmem := hφ i (List.mem_cons_self ..)
      rw [List.map_cons, List.sum_cons, ih]
      have hsplit : ∀ j, ((List.filter (fun i' ↦ decide (φ i' = j)) (i :: I)).map r).sum • h j =
          (if φ i = j then r i • h j else 0) +
            ((I.filter (fun i' ↦ decide (φ i' = j))).map r).sum • h j := by
        intro j
        by_cases hj : φ i = j
        · simp [List.filter_cons, hj, add_smul]
        · simp [List.filter_cons, hj]
      simp only [hsplit]
      rw [List.sum_map_add]
      congr 1
      rw [← List.sum_toFinset _ hJ, Finset.sum_ite_eq]
      simp [List.mem_toFinset.mpr hmem]

end regroup

/-! ## §2. The reassignment -/

variable {width lw : Nat}

/-- **Reassignment**: pair the source branch `sf i` with the part `r i` of the target branch
`tf (φ i)`.  When the parts of every target branch sum to one, the target's mixture is the
parts', so the source simulates the target. -/
theorem simR_reassign {ι κ : Type*} [DecidableEq κ] {R : SState lw → TState width → Prop}
    (I : List ι) (sf : ι → SState lw) (J : List κ) (hJ : J.Nodup) (tf : κ → TState width)
    {T : List (TState width)} (hT : mix T = mix (J.map tf)) (hidle : ∀ t ∈ T, t.seam = .idle)
    (φ : ι → κ) (hφ : ∀ i ∈ I, φ i ∈ J) (r : ι → ℂ)
    (hsum : ∀ j ∈ J, ((I.filter (fun i ↦ decide (φ i = j))).map r).sum = 1)
    (hR : ∀ i ∈ I, R (sf i) ((tf (φ i)).config.with (r i • (tf (φ i)).quantum))) :
    SimR R (I.map sf) T := by
  refine ⟨hidle, I.map (fun i ↦ (tf (φ i)).config.with (r i • (tf (φ i)).quantum)), ?_, ?_⟩
  · rw [hT]
    funext c
    let h : κ → Q (Fin (2 ^ width)) := fun j ↦ if (tf j).config = c then (tf j).quantum else 0
    have hl : mix (I.map fun i ↦ (tf (φ i)).config.with (r i • (tf (φ i)).quantum)) c =
        (I.map (fun i ↦ r i • h (φ i))).sum := by
      simp only [mix, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Config.with_config, Config.with_quantum, h]
      split <;> simp
    have hr : mix (J.map tf) c = (J.map h).sum := by
      simp only [mix, List.map_map]
      congr 1
    rw [hl, hr, sum_regroup J hJ φ r h I hφ]
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [hsum j hj, one_smul]
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr hR

/-! ## §3. Branches indexed by tuples of outcomes -/

section prod

variable {α : Type*}

/-- The tuples with one entry from each list, in the order of the nested `flatMap`s. -/
def prodL : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap fun a ↦ (prodL Ls).map (a :: ·)

/-- A product of one factor per entry. -/
def prodEval : List (α → ℂ) → List α → ℂ
  | f :: fs, a :: l => f a * prodEval fs l
  | _, _ => 1

/-- **The sum of products is the product of the sums.** -/
theorem sum_prodL : ∀ (Ls : List (List α)) (fs : List (α → ℂ)), fs.length = Ls.length →
    ((prodL Ls).map (prodEval fs)).sum = (List.zipWith (fun f L ↦ (L.map f).sum) fs Ls).prod
  | [], [], _ => by simp [prodL, prodEval]
  | L :: Ls, f :: fs, h => by
      have ih := sum_prodL Ls fs (by simpa using! h)
      have hin : ∀ a, (((prodL Ls).map (a :: ·)).map (prodEval (f :: fs))).sum =
          f a * ((prodL Ls).map (prodEval fs)).sum := by
        intro a
        rw [List.map_map, ← List.sum_map_mul_left]
        rfl
      have aux : ∀ L' : List α, ((L'.flatMap fun a ↦ (prodL Ls).map (a :: ·)).map
          (prodEval (f :: fs))).sum = (L'.map f).sum * ((prodL Ls).map (prodEval fs)).sum := by
        intro L'
        induction L' with
        | nil => simp
        | cons a L' ihL =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, ihL, hin a, List.map_cons,
              List.sum_cons]
            ring
      simp only [prodL, List.zipWith_cons_cons, List.prod_cons]
      rw [aux L, ih]

end prod

end FormalRV.Compile.Passes.Layout
