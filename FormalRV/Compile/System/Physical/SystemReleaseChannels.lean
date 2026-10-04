import FormalRV.Compile.Preparation.PreparationLayout

/-!
Release is partial trace, not identity. A proved local gadget channel may move across release
of a disjoint port. The existing rectangular Kraus diagram records both orders and explicitly
swaps the discarded Kraus indices. This includes reset channels, retained measurement branches,
and gadgets changing their own register size, on arbitrary entangled input.

The port separation is the tensor form of the local gadget. Physical ownership, release time,
and resource reuse are still obligations of the existing system resource certificate.
-/

namespace FormalRV.Compile.SystemReleaseChannels

open ObservedPreparationExecution PreparationExecution PreparationLayout Matrix
open scoped Kronecker

variable {P L Q : Type*} [Fintype P] [Fintype L] [Fintype Q]
  [DecidableEq P] [DecidableEq L] [DecidableEq Q]

/-- Extend the existing gadget Kraus family by identity on an untouched port. -/
noncomputable def spectator (a : Kraus P L) (n : Nat) : Kraus (P × Fin n) (L × Fin n) :=
  ⟨a.count, fun i ↦ a.operator i ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)⟩

theorem discard_operator (K : Matrix L P ℂ) (n : Nat) (old : Fin n) :
    (discardRight (s := L)).operator old * (K ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      K * (discardRight (s := P)).operator old := by
  ext i j
  rcases j with ⟨q, r⟩
  by_cases hr : r = old <;>
    simp [discardRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq, hr, eq_comm]
  simp [Ne.symm hr]

/-- Release and gadget discard different indices; keep the exact permutation of both. -/
noncomputable def discard_diagram (a : Kraus P L) (n : Nat) :
    ((discardRight (s := L)).compose (spectator a n)).Equivalent
      (a.compose (discardRight (s := P))) where
  index := finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  exact i := by
    change (discardRight (s := L)).operator (finProdFinEquiv.symm i).1 *
        (a.operator (finProdFinEquiv.symm i).2 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      a.operator ((finProdFinEquiv : Fin a.count × Fin n ≃ Fin (a.count * n)).symm
        (finProdFinEquiv ((finProdFinEquiv.symm i).2, (finProdFinEquiv.symm i).1))).1 *
      (discardRight (s := P)).operator
        ((finProdFinEquiv : Fin a.count × Fin n ≃ Fin (a.count * n)).symm
          (finProdFinEquiv ((finProdFinEquiv.symm i).2, (finProdFinEquiv.symm i).1))).2
    rw [Equiv.symm_apply_apply]
    exact discard_operator (a.operator (finProdFinEquiv.symm i).2) n _

/-- Complete local gadget channels commute with tracing out the disjoint released port. -/
theorem release_after_gadget (a : Kraus P L) (n : Nat)
    (ρ : Matrix (P × Fin n) (P × Fin n) ℂ) :
    partialTrace ((spectator a n).run ρ) = a.run (partialTrace ρ) := by
  have diagram := (discard_diagram a n).correct ρ
  simpa only [Kraus.run_compose, discardRight_run] using diagram

/-- Composition retains the same untouched-port contract; the caller does not reopen children. -/
theorem spectator_compose (a : Kraus P L) (b : Kraus Q P) (n : Nat) :
    spectator (a.compose b) n = (spectator a n).compose (spectator b n) := by
  unfold spectator Kraus.compose
  congr 1
  funext i
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Two child contracts compose without expanding either child's Kraus family. -/
theorem release_composed (a : Kraus P L) (b : Kraus Q P) (n : Nat)
    (ρ : Matrix (Q × Fin n) (Q × Fin n) ℂ) :
    partialTrace ((spectator a n).run ((spectator b n).run ρ)) =
      a.run (b.run (partialTrace ρ)) := by
  rw [release_after_gadget, release_after_gadget]

#verify_clean discard_operator
#verify_clean discard_diagram
#verify_clean release_after_gadget
#verify_clean spectator_compose
#verify_clean release_composed

end FormalRV.Compile.SystemReleaseChannels
