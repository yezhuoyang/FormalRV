import FormalRV.Compile.Execution.Preparation.PreparationExecution

/-!
# Observing a source port reset onto a fresh physical block

This module proves the active-port observation needed when compilation prepares a fresh physical
block for a source port being reset. The old block may remain entangled with the data; it is
retained as physical garbage and traced out when observing the new source port
(`reset_rebind_active`, `reset_rebind_instrument`, `active_trace_same`, `reset_encoding`,
`fresh_preparation_encoding`). This is distinct from the dynamic `Memory` simulation, which compares
encoded densities with changing addresses; these lemmas justify forgetting inactive ports.
-/

namespace FormalRV.Compile.PreparationObservation

open FormalRV.Compile.PreparationExecution
open Matrix Complex
open scoped BigOperators Kronecker

variable {s p : Type*} [Fintype s] [Fintype p] [DecidableEq s] [DecidableEq p]

/-- Before rebinding, the source sees data and the old logical port; fresh storage is hidden. -/
noncomputable def observeOld (ρ : Matrix ((s × p) × p) ((s × p) × p) ℂ) :
    Matrix (s × p) (s × p) ℂ := partialTrace ρ

/-- After rebinding, the source sees data and the new port; the old port becomes hidden garbage. -/
noncomputable def observeFresh (ρ : Matrix ((s × p) × p) ((s × p) × p) ℂ) :
    Matrix (s × p) (s × p) ℂ :=
  fun i j ↦ ∑ old, ρ ((i.1, old), i.2) ((j.1, old), j.2)

/-- Fresh physical delivery followed by source-port rebinding implements a source reset,
even when the old port, fresh storage, and data were initially entangled. -/
theorem reset_rebind_active (ψ : p → ℂ)
    (ρ : Matrix ((s × p) × p) ((s × p) × p) ℂ) :
    observeFresh (deliver ψ ρ) = replace ψ (observeOld ρ) := by
  rw [deliver_eq_replace]
  ext i j
  simp only [observeFresh, replace, Matrix.kroneckerMap_apply, pureDensity,
    partialTrace, observeOld]
  rw [Finset.sum_mul]

/-- The source's logical reset uses the same proved Kraus instrument as target delivery. -/
theorem reset_rebind_instrument (ψ : p → ℂ)
    (ρ : Matrix ((s × p) × p) ((s × p) × p) ℂ) :
    observeFresh (deliver ψ ρ) = deliver ψ (observeOld ρ) := by
  rw [reset_rebind_active, deliver_eq_replace]

omit [DecidableEq s] [DecidableEq p] in
/-- Neither observation inspects an outcome bit or assumes that hidden storage was clean. -/
theorem active_trace_same (ρ : Matrix ((s × p) × p) ((s × p) × p) ℂ) :
    Matrix.trace (observeFresh ρ) = Matrix.trace (observeOld ρ) := by
  simp only [Matrix.trace, Matrix.diag, observeFresh, observeOld, partialTrace,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

variable {q : Type*} [Fintype q] [DecidableEq q]

noncomputable def encodePort (E : Matrix p q ℂ) (ρ : Matrix (s × q) (s × q) ℂ) :
    Matrix (s × p) (s × p) ℂ :=
  ((1 : Matrix s s ℂ) ⊗ₖ E) * ρ * ((1 : Matrix s s ℂ) ⊗ₖ E.conjTranspose)

def portBlock (ρ : Matrix (s × q) (s × q) ℂ) (i j : s) : Matrix q q ℂ :=
  fun a b ↦ ρ (i, a) (j, b)

omit [Fintype p] [DecidableEq p] [DecidableEq q] in
theorem encodePort_block (E : Matrix p q ℂ) (ρ : Matrix (s × q) (s × q) ℂ)
    (i j : s) (a b : p) :
    encodePort E ρ (i, a) (j, b) =
      ((E * portBlock ρ i j * E.conjTranspose) :
        Matrix p p ℂ) a b := by
  simp [encodePort, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, portBlock]

omit [DecidableEq p] in
/-- Tracing out an encoded old port discards exactly the same logical information. -/
theorem trace_encoded_port (E : Matrix p q ℂ) (hE : E.conjTranspose * E = 1)
    (ρ : Matrix (s × q) (s × q) ℂ) :
    partialTrace (encodePort E ρ) = partialTrace ρ := by
  ext i j
  simp only [partialTrace, encodePort_block]
  change Matrix.trace (E * portBlock ρ i j * E.conjTranspose) = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE, Matrix.one_mul]
  rfl

omit [Fintype p] [DecidableEq p] [DecidableEq q] in
theorem pureDensity_mulVec (E : Matrix p q ℂ) (ψ : q → ℂ) :
    pureDensity (E.mulVec ψ) = E * pureDensity ψ * E.conjTranspose := by
  change Matrix.vecMulVec (E *ᵥ ψ) (star (E *ᵥ ψ)) =
    E * Matrix.vecMulVec ψ (star ψ) * E.conjTranspose
  rw [Matrix.star_mulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

omit [DecidableEq p] in
/-- A checked isometry transports source reset, including its discarded old-port correlations. -/
theorem reset_encoding (E : Matrix p q ℂ) (hE : E.conjTranspose * E = 1)
    (ψ : q → ℂ) (ρ : Matrix (s × q) (s × q) ℂ) :
    encodePort E (replace ψ ρ) = replace (E.mulVec ψ) (encodePort E ρ) := by
  simp only [replace]
  rw [trace_encoded_port E hE]
  simp only [encodePort, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, pureDensity_mulVec]

/-- The active physical state after fresh preparation and rebinding encodes the actual
logical source reset. Old physical blocks may remain entangled garbage outside this view. -/
theorem fresh_preparation_encoding (E : Matrix p q ℂ) (hE : E.conjTranspose * E = 1)
    (ψ : q → ℂ) (source : Matrix (s × q) (s × q) ℂ)
    (physical : Matrix ((s × p) × p) ((s × p) × p) ℂ)
    (hbefore : observeOld physical = encodePort E source) :
    observeFresh (deliver (E.mulVec ψ) physical) = encodePort E (deliver ψ source) := by
  rw [reset_rebind_active, hbefore, ← reset_encoding E hE, deliver_eq_replace]

#verify_clean reset_rebind_active
#verify_clean reset_rebind_instrument
#verify_clean active_trace_same
#verify_clean encodePort_block
#verify_clean trace_encoded_port
#verify_clean pureDensity_mulVec
#verify_clean reset_encoding
#verify_clean fresh_preparation_encoding

end FormalRV.Compile.PreparationObservation
