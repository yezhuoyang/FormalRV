import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure

/-!
# Coherent basis-pair composition over a range

This module composes coherent basis-pair rows through the bounded Hoare loop rule. `range_pair` iterates
a pair row over a range of cells, and `range_phase_family` gives the version for a phase family.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-- The same loop invariant transports both indices of a density-matrix entry. -/
theorem range_pair (dim : Nat) (cell : Nat → BaseCom dim)
    (act : Nat → (Nat → Bool) → (Nat → Bool)) (n : Nat)
    (hstep : ∀ i, i < n → ∀ f g,
      c_eval (cell i) (outerOf dim f g) = outerOf dim (act i f) (act i g))
    (f g : Nat → Bool) :
    c_eval ((List.range n).foldl (fun acc i ↦ Com.useq acc (cell i)) Com.cskip)
      (outerOf dim f g) =
      outerOf dim ((List.range n).foldl (fun v i ↦ act i v) f)
        ((List.range n).foldl (fun v i ↦ act i v) g) := by
  apply Triple.range cell (fun i ρ ↦ ρ =
    outerOf dim ((List.range i).foldl (fun v j ↦ act j v) f)
      ((List.range i).foldl (fun v j ↦ act j v) g)) n ?_ _ rfl
  intro i hi
  apply Triple.exactState
  rw [List.range_succ, List.foldl_append, List.foldl_append]
  exact hstep i hi _ _

#verify_clean range_pair

/-- The ordinary Hoare loop rule, with the accumulated coherent phase as its invariant. -/
theorem range_phase_family {ι : Type} (dim : Nat) (cell : Nat → BaseCom dim)
    (S : Finset ι) (lab : ι → Nat → Bool) (phase : Nat → ι → ℂ) (n : Nat)
    (step : ∀ j < n, ∀ β : ι → ℂ,
      c_eval (cell j) (superOf dim S β lab) =
        superOf dim S (fun x ↦ β x * phase j x) lab) (α : ι → ℂ) :
    c_eval ((List.range n).foldl (fun acc j ↦ Com.useq acc (cell j)) Com.cskip)
        (superOf dim S α lab) =
      superOf dim S (fun x ↦ α x * ∏ j ∈ Finset.range n, phase j x) lab := by
  apply Triple.range cell
    (fun j ρ ↦ ρ = superOf dim S (fun x ↦ α x * ∏ k ∈ Finset.range j, phase k x) lab)
    n ?_ _ ?_
  · intro j hj
    apply Triple.exactState
    rw [step j hj]
    simp only [Finset.prod_range_succ, mul_assoc]
  · simp only [Finset.prod_range_zero, mul_one]

#verify_clean range_phase_family

end FormalRV.QParamSpec.Hoare
