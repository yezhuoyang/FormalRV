import FormalRV.Compile.Register.Partial.PartialLogicalObservation
import FormalRV.Compile.Register.Logical.LogicalSubsystemActions

/-!
# Operator actions at bound ports of a partial logical layout

This module proves that an operator acting at a bound storage port is observed at its exact source
slot, including sparse source registers. `inclusion_action`, `physical_action` and `observation_action`
transport an axis through the zero insertion, the physical decoding and the observation, and
`bound_action` combines them; `axis_cast` handles width casts. Zero insertion and partial trace use the
same generated support.
-/

namespace FormalRV.Compile.PartialLogicalActions

open PartialLogicalLayout PartialLogicalObservation
open FormalRV.PauliRotation FormalRV.PPM.Prog
open scoped Matrix

theorem axis_cast {n m : Nat} (h : n = m) (site : Nat) (kind : PKind) :
    (axisMat m [⟨site, kind⟩]).submatrix (finCongr (congrArg (2 ^ ·) h))
        (finCongr (congrArg (2 ^ ·) h)) = axisMat n [⟨site, kind⟩] := by
  subst m
  rfl

variable {sourceWidth storageWidth : Nat}
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

theorem inclusion_action (i : Fin (support ports).length) (kind : PKind) :
    axisMat sourceWidth [⟨(source ports i).val, kind⟩] * inclusion ports =
      inclusion ports * axisMat (support ports).length [⟨i.val, kind⟩] := by
  have he := BlockEncoding.reindex_intertwines
    (1 : Matrix (Fin (2 ^ sourceWidth)) (Fin (2 ^ sourceWidth)) ℂ)
    (axisMat sourceWidth [⟨(source ports i).val, kind⟩])
    (axisMat sourceWidth [⟨(source ports i).val, kind⟩])
    (by simp) (Equiv.refl _)
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (source_capacity ports))))
  rw [axis_cast (Nat.add_sub_of_le (source_capacity ports))] at he
  have hb := LogicalSubsystemActions.block_action (sourceLayout ports) (sourceBlock ports)
    _ i kind he
  exact BlockObservation.initial_action _ 0 _ _ hb

variable {P : Type*} [Fintype P] [DecidableEq P]

theorem physical_action (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth)))
    (A : Matrix P P ℂ) (i : Fin (support ports).length) (kind : PKind)
    (h : A * full.matrix =
      full.matrix * axisMat storageWidth [⟨(physical ports i).val, kind⟩])
    (hA : A.conjTranspose = A) (branch : Fin (physicalObservation c full).count) :
    (physicalObservation c full).operator branch * A =
      axisMat (support ports).length [⟨i.val, kind⟩] *
        (physicalObservation c full).operator branch := by
  have he := BlockEncoding.reindex_intertwines _ _ _ h (Equiv.refl _)
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le c.physical_capacity)))
  rw [axis_cast (Nat.add_sub_of_le c.physical_capacity)] at he
  exact (LogicalSubsystemActions.observation_action c.physicalLayout
    (physicalBlock c full) A i kind he hA branch).1

theorem observation_action (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth)))
    (A : Matrix P P ℂ) (i : Fin (support ports).length) (kind : PKind)
    (h : A * full.matrix =
      full.matrix * axisMat storageWidth [⟨(physical ports i).val, kind⟩])
    (hA : A.conjTranspose = A) (branch : Fin (observation c full).count) :
    (observation c full).operator branch * A =
      axisMat sourceWidth [⟨(source ports i).val, kind⟩] *
        (observation c full).operator branch := by
  change (inclusion ports * (physicalObservation c full).operator
    (finProdFinEquiv.symm branch).2) * A = _
  rw [Matrix.mul_assoc, physical_action c full A i kind h hA, ← Matrix.mul_assoc,
    ← inclusion_action]
  exact Matrix.mul_assoc _ _ _

theorem bound_action (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth)))
    (A : Matrix P P ℂ) (wire : Fin sourceWidth) (slot : Fin storageWidth)
    (bound : ports wire = some slot) (kind : PKind)
    (h : A * full.matrix = full.matrix * axisMat storageWidth [⟨slot.val, kind⟩])
    (hA : A.conjTranspose = A) (branch : Fin (observation c full).count) :
    (observation c full).operator branch * A =
      axisMat sourceWidth [⟨wire.val, kind⟩] * (observation c full).operator branch := by
  have hm : wire ∈ support ports := (mem_support ports wire).mpr (by simp [bound])
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  have hs : source ports i = wire := hi
  have hp : physical ports i = slot :=
    Option.some.inj ((physical_exact ports i).symm.trans (hs ▸ bound))
  simpa only [hs] using! observation_action c full A i kind (by simpa only [hp] using! h) hA branch

#verify_clean axis_cast
#verify_clean inclusion_action
#verify_clean physical_action
#verify_clean observation_action
#verify_clean bound_action

end FormalRV.Compile.PartialLogicalActions
