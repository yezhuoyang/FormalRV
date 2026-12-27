import FormalRV.Compile.Code.PauliWordMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace of a full-width signed Pauli word

This module computes the trace of a full-width signed Pauli word (`signed_trace`): only scalar identities
have nonzero trace, `phaseScalar p.phase * 2^n`, and the scalar retains the phase of the authoritative
signed multiplication. `local_trace` and `tensor_trace` are the one-site and tensor steps.
-/

namespace FormalRV.Compile.PauliTrace

open FormalRV.Framework.PauliSem FormalRV.PauliRotation SignedPauliMatrix
open scoped BigOperators

theorem trace_reindex {P Q : Type*} [Fintype P] [Fintype Q]
    (e : P ≃ Q) (A : Matrix P P ℂ) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  exact Equiv.sum_comp e.symm (fun i ↦ A i i)

private theorem local_trace (p : Pauli) :
    Matrix.trace (pauliBQ p).toMatrix = if p = .I then 2 else 0 := by
  cases p <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    pauliBQ, FormalRV.BQCode.Pauli.toMatrix]
  norm_num

private theorem tensor_trace (n : Nat) (ps : List Pauli) (hp : ps.length = n) :
    Matrix.trace (opsMat n (fun i ↦ pauliBQ ((ps[i]?).getD .I))) =
      if ps = List.replicate n .I then (2 : ℂ) ^ n else 0 := by
  induction n generalizing ps with
  | zero =>
      have he := List.length_eq_zero_iff.mp hp
      subst ps
      simp [opsMat]
  | succ n ih =>
      cases ps with
      | nil => simp at hp
      | cons p ps =>
          have hps : ps.length = n := by simpa using! hp
          change Matrix.trace (Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
              (opsMat n (fun i ↦ pauliBQ ((ps[i]?).getD .I))) (pauliBQ p).toMatrix)) = _
          rw [trace_reindex, Matrix.trace_kronecker, ih ps hps, local_trace]
          by_cases ht : ps = List.replicate n .I <;> cases p <;>
            simp [ht, List.replicate_succ, pow_succ]

theorem signed_trace (n : Nat) (p : PauliString) (hp : p.ops.length = n) :
    Matrix.trace (signedMatrix n p) =
      if p.ops = List.replicate n .I then phaseScalar p.phase * (2 : ℂ) ^ n else 0 := by
  simp only [signedMatrix, Matrix.trace_smul, pauliAt]
  rw [tensor_trace n p.ops hp]
  split <;> simp_all

#verify_clean trace_reindex
#verify_clean signed_trace

end FormalRV.Compile.PauliTrace
