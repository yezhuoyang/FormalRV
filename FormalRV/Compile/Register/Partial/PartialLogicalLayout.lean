import FormalRV.Compile.Register.Logical.LogicalSubsystem

/-!
# Partial source-to-storage layout with explicit support

This module gives a partial source-to-storage map an explicit `support` (`support_nodup`,
`mem_support`). Unbound source slots are absent from that support; they never acquire a default
physical address. The `source` and `physical` support orders are generated together (`source_injective`,
`physical_exact`), allowing sparse source names without demanding storage for holes. `generate` returns
a `Certificate` for every injective map (`Injective`, `generate_complete`), and `sourceSelection`,
`Certificate.physicalSelection`, `sourceLayout` and `Certificate.physicalLayout` give the selections
and logical-subsystem layouts on both sides.
-/

namespace FormalRV.Compile.PartialLogicalLayout

variable {sourceWidth storageWidth : Nat}

def support (ports : Fin sourceWidth → Option (Fin storageWidth)) : List (Fin sourceWidth) :=
  (List.finRange sourceWidth).filter (fun i ↦ (ports i).isSome)

theorem support_nodup (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    (support ports).Nodup := (List.nodup_finRange sourceWidth).filter _

theorem mem_support (ports : Fin sourceWidth → Option (Fin storageWidth)) (i : Fin sourceWidth) :
    i ∈ support ports ↔ (ports i).isSome = true := by simp [support]

def source (ports : Fin sourceWidth → Option (Fin storageWidth))
    (i : Fin (support ports).length) : Fin sourceWidth := (support ports)[i]

theorem source_injective (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    Function.Injective (source ports) := by
  intro i j h
  exact (support_nodup ports).get_inj_iff.mp h

def physical (ports : Fin sourceWidth → Option (Fin storageWidth))
    (i : Fin (support ports).length) : Fin storageWidth :=
  (ports (source ports i)).get ((mem_support ports _).mp (List.getElem_mem i.isLt))

theorem physical_exact (ports : Fin sourceWidth → Option (Fin storageWidth))
    (i : Fin (support ports).length) : ports (source ports i) = some (physical ports i) :=
  (Option.some_get _).symm

def Injective (ports : Fin sourceWidth → Option (Fin storageWidth)) : Prop :=
  ∀ i j v, ports i = some v → ports j = some v → i = j

instance (ports : Fin sourceWidth → Option (Fin storageWidth)) : Decidable (Injective ports) :=
  inferInstanceAs (Decidable (∀ i j v, ports i = some v → ports j = some v → i = j))

structure Certificate (ports : Fin sourceWidth → Option (Fin storageWidth)) : Type where
  injective : Injective ports

def generate (ports : Fin sourceWidth → Option (Fin storageWidth)) : Option (Certificate ports) :=
  if h : Injective ports then some ⟨h⟩ else none

theorem generate_complete (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    (generate ports).isSome = true ↔ Injective ports := by
  unfold generate
  split <;> simp_all

variable {ports : Fin sourceWidth → Option (Fin storageWidth)}

theorem Certificate.physical_injective (c : Certificate ports) :
    Function.Injective (physical ports) := by
  intro i j h
  exact source_injective ports (c.injective _ _ _ (physical_exact ports i)
    ((physical_exact ports j).trans (congrArg some h.symm)))

theorem source_capacity (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    (support ports).length ≤ sourceWidth := by
  simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective _ (source_injective ports)

theorem Certificate.physical_capacity (c : Certificate ports) :
    (support ports).length ≤ storageWidth := by
  simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective _ c.physical_injective

def sourceSelection (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    Fin (support ports).length →
      Fin ((support ports).length + (sourceWidth - (support ports).length)) :=
  (finCongr (Nat.add_sub_of_le (source_capacity ports)).symm) ∘ source ports

def Certificate.physicalSelection (c : Certificate ports) :
    Fin (support ports).length →
      Fin ((support ports).length + (storageWidth - (support ports).length)) :=
  (finCongr (Nat.add_sub_of_le c.physical_capacity).symm) ∘ physical ports

def sourceLayout (ports : Fin sourceWidth → Option (Fin storageWidth)) :
    LogicalSubsystem.Certificate (sourceSelection ports) :=
  (LogicalSubsystem.generate (sourceSelection ports)).get
    ((LogicalSubsystem.generate_complete _).mpr
      ((finCongr _).injective.comp (source_injective ports)))

def Certificate.physicalLayout (c : Certificate ports) :
    LogicalSubsystem.Certificate c.physicalSelection :=
  (LogicalSubsystem.generate c.physicalSelection).get
    ((LogicalSubsystem.generate_complete _).mpr
      ((finCongr _).injective.comp c.physical_injective))

def Certificate.map (c : Certificate ports) (e : Fin storageWidth ↪ Fin extended) :
    Certificate (fun i ↦ (ports i).map e) where
  injective := by
    intro i j v hi hj
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨y, hy, hye⟩ := Option.map_eq_some_iff.mp hj
    have he : x = y := e.injective (hxe.trans hye.symm)
    exact c.injective i j x hx (he ▸ hy)

theorem support_map (ports : Fin sourceWidth → Option (Fin storageWidth))
    (e : Fin storageWidth ↪ Fin extended) :
    support (fun i ↦ (ports i).map e) = support ports := by simp [support]

#verify_clean support_nodup
#verify_clean mem_support
#verify_clean source_injective
#verify_clean physical_exact
#verify_clean generate_complete
#verify_clean Certificate.physical_injective
#verify_clean sourceLayout
#verify_clean Certificate.physicalLayout
#verify_clean Certificate.map
#verify_clean support_map

end FormalRV.Compile.PartialLogicalLayout
