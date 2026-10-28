import FormalRV.Compile.Execution.ObservedPreparationExecution

/-!
# Kraus diagrams for active-register replacement

This module gives concrete finite Kraus diagrams for active-register replacement: `discardRight`,
`discardMiddle` and `reset` with their runs, the composite `reset_rebind_diagram`, and the relabelling
`transport` and `transport_diagram` of virtual basis coordinates. They account for arbitrary entanglement with
discarded old registers and contain no channel-equality assumptions. `logical_carrier_operator` shows that
canonical logical carriers are exactly the transported reset Kraus matrices.
-/

namespace FormalRV.Compile.PreparationLayout

open FormalRV.Compile.PreparationExecution
open FormalRV.Compile.ObservedPreparationExecution
open Matrix Complex
open scoped BigOperators

variable {s : Type*} [Fintype s] [DecidableEq s] {n : Nat}

noncomputable def discardRight : Kraus (s × Fin n) s :=
  ⟨n, fun old i j ↦ if j = (i, old) then 1 else 0⟩

noncomputable def discardMiddle : Kraus ((s × Fin n) × Fin n) (s × Fin n) :=
  ⟨n, fun old i j ↦ if j = ((i.1, old), i.2) then 1 else 0⟩

noncomputable def reset (ψ : Fin n → ℂ) : Kraus (s × Fin n) (s × Fin n) :=
  ⟨n, resetKraus ψ⟩

theorem discardRight_run (ρ : Matrix (s × Fin n) (s × Fin n) ℂ) :
    discardRight.run ρ = partialTrace ρ := by
  ext i j
  simp [Kraus.run, discardRight, partialTrace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_apply, Matrix.sum_apply] <;> rfl

theorem discardMiddle_run (ρ : Matrix ((s × Fin n) × Fin n) ((s × Fin n) × Fin n) ℂ) :
    discardMiddle.run ρ = PreparationObservation.observeFresh ρ := by
  ext i j
  simp [Kraus.run, discardMiddle, PreparationObservation.observeFresh, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_apply, Matrix.sum_apply] <;> rfl

theorem reset_run (ψ : Fin n → ℂ) (ρ : Matrix (s × Fin n) (s × Fin n) ℂ) :
    (reset ψ).run ρ = deliver ψ ρ := rfl

theorem discard_reset_operator (ψ : Fin n → ℂ) (old fresh : Fin n) :
    (discardMiddle (s := s)).operator old * resetKraus ψ fresh =
      resetKraus ψ old * (discardRight (s := s × Fin n)).operator fresh := by
  ext i j
  simp only [discardMiddle, discardRight, Matrix.mul_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hj : j.2 = fresh
  · rcases j with ⟨⟨data, previous⟩, current⟩
    dsimp only at hj
    subst current
    simp [resetKraus, Prod.mk.injEq, eq_comm]
  · have hn : ∀ x : s × Fin n, j ≠ (x, fresh) := by
      intro x hx
      exact hj (congrArg Prod.snd hx)
    simp [resetKraus, hj, hn]

/-- Both composites index the discarded old value first and the discarded fresh value second. -/
noncomputable def reset_rebind_diagram (ψ : Fin n → ℂ) :
    ((discardMiddle (s := s)).compose (reset (s := s × Fin n) ψ)).Equivalent
      ((reset (s := s) ψ).compose (discardRight (s := s × Fin n))) where
  index := Equiv.refl _
  exact i := by
    simp only [Kraus.compose, Equiv.refl_apply, reset]
    exact discard_reset_operator (s := s) ψ _ _

section Transport

variable {P L Q P' L' Q' : Type*}
variable [Fintype P] [Fintype L] [Fintype Q] [Fintype P'] [Fintype L'] [Fintype Q']

/-- Relabel virtual basis coordinates without changing which outcomes are discarded. -/
noncomputable def transport (a : Kraus P L) (out : L' ≃ L) (input : P' ≃ P) : Kraus P' L' :=
  ⟨a.count, fun i ↦ (a.operator i).submatrix out input⟩

theorem transport_compose_operator (a : Kraus P L) (b : Kraus Q P)
    (out : L' ≃ L) (middle : P' ≃ P) (input : Q' ≃ Q) (i : Fin (a.count * b.count)) :
    ((transport a out middle).compose (transport b middle input)).operator i =
      (transport (a.compose b) out input).operator i := by
  simp only [transport, Kraus.compose, Matrix.submatrix_mul_equiv]

noncomputable def transport_diagram {a b : Kraus P L} (h : a.Equivalent b)
    (out : L' ≃ L) (input : P' ≃ P) : (transport a out input).Equivalent (transport b out input) where
  index := h.index
  exact i := congrArg (fun M ↦ M.submatrix out input) (h.exact i)

variable [DecidableEq P] [DecidableEq L]

/-- Canonical logical carriers are exactly the reset Kraus matrices transported by their
finite subsystem partition. This also applies to physical delivery for an identity code. -/
theorem logical_carrier_operator (c : LogicalCarrier P species) (old : Fin (2 ^ arity species)) :
    (carrierKraus c.carrier).operator old =
      (transport (reset (s := Fin c.spectators) (ket species)) c.partition c.partition).operator old := by
  change (resetKraus c.carrier.prepared old).submatrix c.partition c.partition =
    (resetKraus (ket species) old).submatrix c.partition c.partition
  rw [LogicalCarrier.prepared]
  rfl

end Transport

#verify_clean discardRight_run
#verify_clean discardMiddle_run
#verify_clean reset_run
#verify_clean discard_reset_operator
#verify_clean reset_rebind_diagram
#verify_clean transport_compose_operator
#verify_clean transport_diagram
#verify_clean logical_carrier_operator

end FormalRV.Compile.PreparationLayout
