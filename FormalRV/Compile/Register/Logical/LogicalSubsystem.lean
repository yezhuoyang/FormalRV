import FormalRV.Compile.Register.Block.BlockObservation
import FormalRV.Compile.Register.LayoutSearch

/-!
# Logical subsystem split generated from active wire addresses

This module generates a logical subsystem split from the active wire addresses. `generate` returns a
`Certificate` for every bounded injective selection, including zero active wires (`generate_complete`),
and `Certificate.split` with its bit law `Certificate.bit` reads source bit `i` from exactly `ports i`,
independently of the chosen completion. The same generated split constructs the initial signed encoding
(`Certificate.initial`, with `Certificate.initial_isometry`, `Certificate.initial_recovers` and
`Certificate.initial_codespace`) and the branch's partial-trace observation (`Certificate.observation`,
`Certificate.trace`).
-/

namespace FormalRV.Compile.LogicalSubsystem

open SystemTensorEmbedding SystemTensorPermutation
open scoped Matrix

variable {active hidden : Nat}

structure Certificate (ports : Fin active → Fin (active + hidden)) where
  permutation : Equiv.Perm (Fin (active + hidden))
  placed : ∀ i, permutation (i.castAdd hidden) = ports i

def generate (ports : Fin active → Fin (active + hidden)) : Option (Certificate ports) :=
  (LayoutSearch.generate ports).map (fun c ↦ ⟨c.val, c.property⟩)

theorem generate_complete (ports : Fin active → Fin (active + hidden)) :
    (generate ports).isSome = true ↔ Function.Injective ports := by
  simpa [generate] using! LayoutSearch.generate_complete ports

variable {ports : Fin active → Fin (active + hidden)}

theorem Certificate.injective (c : Certificate ports) : Function.Injective ports := by
  intro i j h
  exact Fin.castAdd_inj.mp
    (c.permutation.injective ((c.placed i).trans (h.trans (c.placed j).symm)))

def Certificate.split (c : Certificate ports) :
    (Fin (2 ^ hidden) × Fin (2 ^ active)) ≃ Fin (2 ^ (active + hidden)) :=
  ((Equiv.prodComm _ _).trans (paddingIndex active hidden)).trans (basisPerm c.permutation)

/-- Source bit i is read from precisely ports[i], independently of the chosen completion. -/
theorem Certificate.bit (c : Certificate ports) (h : Fin (2 ^ hidden))
    (l : Fin (2 ^ active)) (i : Fin active) :
    finFunctionFinEquiv.symm (c.split (h, l)) (ports i) = finFunctionFinEquiv.symm l i := by
  obtain ⟨lb, rfl⟩ := finFunctionFinEquiv.surjective l
  obtain ⟨hb, rfl⟩ := finFunctionFinEquiv.surjective h
  change finFunctionFinEquiv.symm (basisPerm c.permutation
    (paddingIndex active hidden (finFunctionFinEquiv lb, finFunctionFinEquiv hb))) _ = _
  rw [← encode_append, ← c.placed i, basisPerm_bit, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Fin.append_left]

variable {P : Type*} [Fintype P] [DecidableEq P]

noncomputable def Certificate.block (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden)))) :=
  BlockEncoding.reindex full (Equiv.refl _) c.split

theorem Certificate.checks (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden)))) :
    (c.block full).checks = full.checks := by simp [Certificate.block, BlockEncoding.reindex]

noncomputable def Certificate.observation (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden)))) :=
  BlockObservation.observation (c.block full)

noncomputable def Certificate.initial (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden)))) :=
  BlockObservation.initial (c.block full) 0

theorem Certificate.initial_isometry (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden)))) :
    (c.initial full).conjTranspose * c.initial full = 1 :=
  BlockObservation.initial_isometry (c.block full) 0

theorem Certificate.initial_recovers (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden))))
    (ρ : Matrix (Fin (2 ^ active)) (Fin (2 ^ active)) ℂ) :
    (c.observation full).run (EncodingIsometry.encodeDensity (c.initial full) ρ) = ρ :=
  BlockObservation.initial_recovers (c.block full) 0 ρ

theorem Certificate.initial_codespace (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden))))
    (ρ : Matrix (Fin (2 ^ active)) (Fin (2 ^ active)) ℂ) :
    ∀ A ∈ full.checks,
      A * EncodingIsometry.encodeDensity (c.initial full) ρ =
        EncodingIsometry.encodeDensity (c.initial full) ρ ∧
      EncodingIsometry.encodeDensity (c.initial full) ρ * A.conjTranspose =
        EncodingIsometry.encodeDensity (c.initial full) ρ := by
  simpa only [c.checks full] using! BlockObservation.initial_codespace (c.block full) 0 ρ

theorem Certificate.trace (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden))))
    (ρ : Matrix P P ℂ) (h : ∀ A ∈ full.checks, A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace ((c.observation full).run ρ) = Matrix.trace ρ :=
  BlockObservation.trace (c.block full) ρ (by simpa only [c.checks full] using! h)

#verify_clean generate
#verify_clean generate_complete
#verify_clean Certificate.injective
#verify_clean Certificate.bit
#verify_clean Certificate.checks
#verify_clean Certificate.initial_isometry
#verify_clean Certificate.initial_recovers
#verify_clean Certificate.initial_codespace
#verify_clean Certificate.trace

end FormalRV.Compile.LogicalSubsystem
