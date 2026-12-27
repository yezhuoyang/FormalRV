import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohMxRows

/-!
# Pair rows for branch stages from two-point families

This module turns a callee's reading on every two-point family of admitted labels into the pair rows the
branch stages consume, with any older forgotten bands appended. `two` is the two-point family of a pair of
labels; `rows_of_two` gives the pair rows of a plain stage, `branch_rows_of_two` the branch rows of a
record-writing stage, and `rows_of_exact` exact pair rows with the older bands appended.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)

/-- The two-point family of a pair of labels. -/
abbrev two (f g : Nat → Bool) : Bool → Nat → Bool := fun z ↦ if z then g else f

/-- Pair rows of a plain stage from its reading on every two-point family. -/
theorem rows_of_two {dim : Nat} (C : BaseCom dim) (R B : List Nat)
    (Adm : (Nat → Bool) → Prop) (φ : (Nat → Bool) → ℂ) (π : (Nat → Bool) → Nat → Bool)
    (hfam : ∀ f g, Adm f → Adm g → ∀ b : Bool → ℂ,
      forgetRest dim R (c_eval C (superOf dim Finset.univ b (two f g))) =
        forgetRest dim R (superOf dim Finset.univ (fun z ↦ b z * φ (two f g z))
          (fun z ↦ π (two f g z)))) :
    ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ B) ((φ f * star (φ g)) • outerOf dim (π f) (π g)) := by
  intro f g hf hg
  have hp := ReadoutGraphSupport.pair_of_two_family
    ((ReadoutGraphSupport.evalLin (resetChain dim R)).comp (ReadoutGraphSupport.evalLin C))
    (ReadoutGraphSupport.evalLin (resetChain dim R)) f g id π φ (fun b ↦ by
      have := hfam f g hf hg b
      simpa only [id] using! this)
  change forgetRest dim R (c_eval C (outerOf dim (id f) (id g))) =
    forgetRest dim R ((φ f * star (φ g)) • outerOf dim (π f) (π g)) at hp
  rw [forgetRest_append, forgetRest_append]
  simp only [id] at hp
  rw [hp]

/-- Branch rows of a record-writing stage from its reading on every two-point family. -/
theorem branch_rows_of_two {dim : Nat} (C : BaseCom dim) (N R B : List Nat)
    (Adm : (Nat → Bool) → Prop) (k : Nat) (φ : (Nat → Bool) → ℂ)
    (π : (Nat → Bool) → Nat → Bool)
    (hfam : ∀ f g, Adm f → Adm g → ∀ b : Bool → ℂ,
      forgetRest dim R (keyBranch dim N k (c_eval C (superOf dim Finset.univ b (two f g)))) =
        forgetRest dim R (superOf dim Finset.univ (fun z ↦ b z * φ (two f g z))
          (fun z ↦ π (two f g z)))) :
    ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (keyBranch dim N k (c_eval C (outerOf dim f g))) =
        forgetRest dim (R ++ B) ((φ f * star (φ g)) • outerOf dim (π f) (π g)) := by
  intro f g hf hg
  have hp := ReadoutGraphSupport.pair_of_two_family
    ((ReadoutGraphSupport.evalLin (resetChain dim R)).comp ((branchLin dim N k).comp
      (ReadoutGraphSupport.evalLin C)))
    (ReadoutGraphSupport.evalLin (resetChain dim R)) f g id π φ (fun b ↦ by
      have := hfam f g hf hg b
      simpa only [id] using! this)
  change forgetRest dim R (keyBranch dim N k (c_eval C (outerOf dim (id f) (id g)))) =
    forgetRest dim R ((φ f * star (φ g)) • outerOf dim (π f) (π g)) at hp
  rw [forgetRest_append, forgetRest_append]
  simp only [id] at hp
  rw [hp]

/-- Exact pair rows (nothing forgotten by the callee) with the older bands appended. -/
theorem rows_of_exact {dim : Nat} (C : BaseCom dim) (B : List Nat)
    (Adm : (Nat → Bool) → Prop) (φ : (Nat → Bool) → ℂ) (π : (Nat → Bool) → Nat → Bool)
    (hpair : ∀ f g, Adm f → Adm g →
      c_eval C (outerOf dim f g) = (φ f * star (φ g)) • outerOf dim (π f) (π g)) :
    ∀ f g, Adm f → Adm g →
      forgetRest dim ([] ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim ([] ++ B) ((φ f * star (φ g)) • outerOf dim (π f) (π g)) := by
  intro f g hf hg
  rw [hpair f g hf hg]

#verify_clean rows_of_two
#verify_clean branch_rows_of_two
#verify_clean rows_of_exact

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
