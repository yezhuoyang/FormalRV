import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import FormalRV.Verifier.ProofGate

/-!
# Constructing the phase correction table

The power-product wires carry the monomials indexed by subsets of the address's set bits.
The coefficient of a monomial is the parity of the truth table on its subsets. Summing those
coefficients at an address reconstructs the lookup bit. Thus a phase table is constructible
from a lookup table; its correctness need not be an unproved phase-cancellation assumption.

This file proves finite table algebra only. Source array packing and the existing gate-channel
theorems must still connect this construction to each parsed measured-unlookup call.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisPhaseTable

open Finset

variable {α : Type*} [DecidableEq α]

/-- The algebraic normal form coefficient at selector `s`. Addition in `ZMod 2` is XOR. -/
def anf (truth : Finset α → ZMod 2) (s : Finset α) : ZMod 2 :=
  ∑ t ∈ s.powerset, truth t

/-- Evaluating the power-product expansion exactly recovers every truth-table entry. -/
theorem anf_involutive (truth : Finset α → ZMod 2) (s : Finset α) :
    anf (anf truth) s = truth s := by
  induction s using Finset.induction_on generalizing truth with
  | empty => simp [anf]
  | @insert a s ha ih =>
      have hinner (t : Finset α) (ht : t ∈ s.powerset) :
          anf truth (insert a t) = anf truth t + anf (fun u ↦ truth (insert a u)) t := by
        exact sum_powerset_insert (notMem_mono (mem_powerset.mp ht) ha) truth
      change (∑ t ∈ (insert a s).powerset, anf truth t) = _
      rw [sum_powerset_insert ha]
      rw [sum_congr rfl hinner]
      rw [sum_add_distrib]
      change anf (anf truth) s +
        (anf (anf truth) s + anf (anf (fun u ↦ truth (insert a u))) s) = _
      rw [CharTwo.add_cancel_left, ih]

/-- The expansion may run over all selectors: a power-product monomial is zero unless
its selector is contained in the address's set bits. -/
theorem anf_evaluation (truth : Finset α → ZMod 2) (domain address : Finset α)
    (haddr : address ⊆ domain) :
    (∑ selector ∈ domain.powerset,
      if selector ⊆ address then anf truth selector else 0) = truth address := by
  rw [← sum_filter]
  have hfilter : domain.powerset.filter (fun selector ↦ selector ⊆ address) =
      address.powerset := by
    ext selector
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans haddr, h⟩⟩
  rw [hfilter]
  exact anf_involutive truth address

#verify_clean anf_involutive
#verify_clean anf_evaluation

end FormalRV.QParamSpec.BasisPhaseTable
