import FormalRV.Compile.Register.Partial.PartialLogicalLayout

/-!
# Partial logical observation with zero-inserted source holes

This module decodes the bound source ports and explicitly inserts zero-state source slots elsewhere.
It defines the zero insertion `inclusion` (an isometry by `inclusion_isometry`) and `insert`, the
physical decoding `physicalBlock` and `physicalObservation`, and the composite `observation` and
`initial` state, with `observation_run`, `initial_recovers`, `trace` and `initial_codespace`. This is
the observation for a source input whose unbound scratch slots are initialized to zero; it does not
claim recovery of arbitrary independent inputs in those unallocated slots.
-/

namespace FormalRV.Compile.PartialLogicalObservation

open PartialLogicalLayout ObservedPreparationExecution EncodingIsometry
open scoped Matrix

variable {sourceWidth storageWidth : Nat}

noncomputable def sourceBlock (ports : Fin sourceWidth → Option (Fin storageWidth)) :=
  BlockEncoding.reindex (BlockEncoding.identity (Fin (2 ^ sourceWidth))) (Equiv.refl _)
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (source_capacity ports))))

noncomputable def inclusion (ports : Fin sourceWidth → Option (Fin storageWidth)) :=
  (sourceLayout ports).initial (sourceBlock ports)

theorem inclusion_isometry (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    (inclusion ports).conjTranspose * inclusion ports = 1 :=
  (sourceLayout ports).initial_isometry (sourceBlock ports)

def sourceIndex (ports : Fin sourceWidth → Option (Fin storageWidth)) :=
  (sourceLayout ports).split.trans
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (source_capacity ports))))

theorem inclusion_entry (ports : Fin sourceWidth → Option (Fin storageWidth))
    (i : Fin (2 ^ sourceWidth)) (j : Fin (2 ^ (support ports).length)) :
    inclusion ports i j = if i = sourceIndex ports (0, j) then 1 else 0 := by
  simp [inclusion, LogicalSubsystem.Certificate.initial, LogicalSubsystem.Certificate.block,
    sourceBlock, BlockObservation.initial, BlockEncoding.reindex, BlockEncoding.identity,
    sourceIndex, Matrix.one_apply]

variable {P : Type*} [Fintype P] [DecidableEq P]
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

noncomputable def physicalBlock (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth))) :=
  BlockEncoding.reindex full (Equiv.refl _)
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le c.physical_capacity)))

noncomputable def physicalObservation (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth))) :=
  c.physicalLayout.observation (physicalBlock c full)

noncomputable def initial (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth))) :=
  c.physicalLayout.initial (physicalBlock c full)

noncomputable def insert (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    Kraus (Fin (2 ^ (support ports).length)) (Fin (2 ^ sourceWidth)) :=
  ⟨1, fun _ ↦ inclusion ports⟩

theorem insert_run (ports : Fin sourceWidth → Option (Fin storageWidth))
    (ρ : Matrix (Fin (2 ^ (support ports).length)) (Fin (2 ^ (support ports).length)) ℂ) :
    (insert ports).run ρ = encodeDensity (inclusion ports) ρ :=
  Fin.sum_univ_one fun _ ↦ inclusion ports * ρ * (inclusion ports).conjTranspose

noncomputable def observation (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth))) :=
  (insert ports).compose (physicalObservation c full)

theorem observation_run (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth))) (ρ : Matrix P P ℂ) :
    (observation c full).run ρ =
      encodeDensity (inclusion ports) ((physicalObservation c full).run ρ) := by
  rw [observation, Kraus.run_compose, insert_run]

theorem initial_recovers (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth)))
    (ρ : Matrix (Fin (2 ^ (support ports).length)) (Fin (2 ^ (support ports).length)) ℂ) :
    (observation c full).run (encodeDensity (initial c full) ρ) =
      encodeDensity (inclusion ports) ρ := by
  rw [observation_run]
  exact congrArg (encodeDensity (inclusion ports))
    (c.physicalLayout.initial_recovers (physicalBlock c full) ρ)

theorem trace (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth))) (ρ : Matrix P P ℂ)
    (h : ∀ A ∈ full.checks, A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace ((observation c full).run ρ) = Matrix.trace ρ := by
  rw [observation_run, trace_encode _ (inclusion_isometry ports)]
  exact c.physicalLayout.trace (physicalBlock c full) ρ
    (by simpa [physicalBlock, BlockEncoding.reindex] using! h)

theorem initial_codespace (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth)))
    (ρ : Matrix (Fin (2 ^ (support ports).length)) (Fin (2 ^ (support ports).length)) ℂ) :
    ∀ A ∈ full.checks, A * encodeDensity (initial c full) ρ = encodeDensity (initial c full) ρ ∧
      encodeDensity (initial c full) ρ * A.conjTranspose = encodeDensity (initial c full) ρ := by
  simpa [initial, physicalBlock, BlockEncoding.reindex] using!
    c.physicalLayout.initial_codespace (physicalBlock c full) ρ

#verify_clean inclusion_isometry
#verify_clean inclusion_entry
#verify_clean insert_run
#verify_clean observation_run
#verify_clean initial_recovers
#verify_clean trace
#verify_clean initial_codespace

end FormalRV.Compile.PartialLogicalObservation
