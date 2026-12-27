import FormalRV.Compile.Code.CodeRankSearch
import FormalRV.Compile.Register.PlacedBlockEncoding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Embedding

/-!
# Exhaustive search for layout permutations

This module defines a complete finite reference search `generate` for virtual layout permutations. Every
bounded injective placement extends to a permutation, including its unused spectator wires
(`extension_exists`), and the search covers alias-free bounded layouts exactly (`generate_complete`); the
generated permutation implements the actual ambient signed-Pauli interpretation (`generated_address`,
`addressed_matrix`). This exhaustive fallback proves coverage; it is not a claim of efficient large-layout
search.
-/

namespace FormalRV.Compile.LayoutSearch

theorem extension_exists (place : Fin n → Fin (n + k)) (h : Function.Injective place) :
    ∃ σ : Equiv.Perm (Fin (n + k)), ∀ i, σ (i.castAdd k) = place i := by
  classical
  let left := (Fin.castAddEmb k (n := n)).toEquivRange
  let right := (⟨place, h⟩ : Fin n ↪ Fin (n + k)).toEquivRange
  let e := left.symm.trans right
  refine ⟨e.extendSubtype, ?_⟩
  intro i
  change e.extendSubtype ((Fin.castAddEmb k) i) = place i
  rw [e.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  change (right (left.symm (left i))).val = place i
  rw [left.symm_apply_apply]
  rfl

private def permutation (f : Fin m → Fin m) (h : Function.Bijective f) : Equiv.Perm (Fin m) where
  toFun := f
  invFun y := (CodeRankSearch.select (fun x ↦ f x = y) (h.2 y)).val
  left_inv x := h.1 (CodeRankSearch.select (fun y ↦ f y = f x) (h.2 (f x))).property
  right_inv y := (CodeRankSearch.select (fun x ↦ f x = y) (h.2 y)).property

def generate (place : Fin n → Fin (n + k)) :
    Option {σ : Equiv.Perm (Fin (n + k)) // ∀ i, σ (i.castAdd k) = place i} :=
  (CodeRankSearch.pick (fun f : Fin (n + k) → Fin (n + k) ↦
    Function.Bijective f ∧ ∀ i, f (i.castAdd k) = place i)).map fun f ↦
      ⟨permutation f.val f.property.1, f.property.2⟩

/-- Alias-free bounded layouts are covered exactly; no externally supplied bijection is needed. -/
theorem generate_complete (place : Fin n → Fin (n + k)) :
    (generate place).isSome = true ↔ Function.Injective place := by
  constructor
  · intro h i j he
    let σ := (generate place).get h
    have hi := σ.property i
    have hj := σ.property j
    exact Fin.castAdd_inj.mp (σ.val.injective (hi.trans (he.trans hj.symm)))
  · intro h
    obtain ⟨σ, hs⟩ := extension_exists place h
    have hp := CodeRankSearch.pick_complete
      (fun f : Fin (n + k) → Fin (n + k) ↦
        Function.Bijective f ∧ ∀ i, f (i.castAdd k) = place i) ⟨σ, σ.bijective, hs⟩
    simpa [generate] using! hp

def address (place : Fin n → Fin (n + k)) (i : Nat) : Nat :=
  if hi : i < n then (place ⟨i, hi⟩).val else 0

theorem generated_address (place : Fin n → Fin (n + k))
    (h : (generate place).isSome = true) :
    PlacedBlockEncoding.place n k ((generate place).get h).val = address place := by
  funext i
  by_cases hi : i < n
  · have he := congrArg Fin.val (((generate place).get h).property ⟨i, hi⟩)
    simpa [PlacedBlockEncoding.place, address, hi] using! he
  · simp [PlacedBlockEncoding.place, address, hi]

/-- The generated permutation implements the actual ambient signed-Pauli interpretation. -/
theorem addressed_matrix (place : Fin n → Fin (n + k))
    (h : (generate place).isSome = true) (p : FormalRV.Framework.PauliSem.PauliString) :
    Matrix.reindex
      (SystemTensorPermutation.basisPerm ((generate place).get h).val)
      (SystemTensorPermutation.basisPerm ((generate place).get h).val)
      (SystemTensorEmbedding.embed n k (SignedPauliMatrix.signedMatrix n p)) =
      SignedPauliMatrix.signedMatrix (n + k)
        (AddressedPauliMatrix.ambient (n + k) n (address place) p) := by
  rw [← generated_address place h]
  exact PlacedBlockEncoding.addressed_matrix n k _ p

#verify_clean extension_exists
#verify_clean generate
#verify_clean generate_complete
#verify_clean generated_address
#verify_clean addressed_matrix

end FormalRV.Compile.LayoutSearch
