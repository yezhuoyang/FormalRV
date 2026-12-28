import FormalRV.Compile.NativePlan.Resource.NativeResourceAudit

/-!
# Physical storage for admitted QEC reservations

This module gives physical storage for the admitted QEC reservations. Each encoded ancilla slot is a
complete code block, including for codes with several logical qubits (`expandBand`,
`expanded_width`). The ordinary physical ancilla bands already include the declared surgery and
extraction workspace. The construction (`physicalBands`, `reservedQubits`) places the data, encoded
ancillas and ordinary ancillas in disjoint virtual address ranges, and `physical_window` and
`physical_checked` bound the result in physical qubits from the same emitted allocation certificate.
It does not price an implementation's additional factory workspace, maintenance or runtime.
-/

namespace FormalRV.Compile.QecPhysicalCapacity

open TranslationValidation ReservationTraversal NativeResourceAudit

def expandBand (base size : Nat) (band : TargetExecution.Pair) : TargetExecution.Pair :=
  (base + size * band.1, base + size * band.2)

theorem expand_disjoint (base size : Nat) (separate : disjoint a b) :
    disjoint (expandBand base size a) (expandBand base size b) := by
  rcases separate with h | h
  · exact Or.inl (Nat.add_le_add_left (Nat.mul_le_mul_left size h) base)
  · exact Or.inr (Nat.add_le_add_left (Nat.mul_le_mul_left size h) base)

theorem expand_window (valid : Window lo hi bands) (base size : Nat) :
    Window (base + size * lo) (base + size * hi) (bands.map (expandBand base size)) := by
  refine ⟨?_, List.pairwise_map.mpr (valid.2.imp (expand_disjoint base size))⟩
  intro band member
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨lower, ordered, upper⟩ := valid.1 old oldMember
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left size lower) base,
    Nat.add_le_add_left (Nat.mul_le_mul_left size ordered) base,
    Nat.add_le_add_left (Nat.mul_le_mul_left size upper) base⟩

theorem widen_window (valid : Window lo hi bands) (bound : hi ≤ capacity) :
    Window lo capacity bands :=
  ⟨fun band member ↦ ⟨(valid.1 band member).1, (valid.1 band member).2.1,
    (valid.1 band member).2.2.trans bound⟩, valid.2⟩

def dataBlocks (header : ValidationTraversal.FileHeader) : Nat :=
  (header.sourceWidth + header.code.k - 1) / header.code.k

def dataQubits (header : ValidationTraversal.FileHeader) : Nat :=
  header.code.n * dataBlocks header

def encodedQubits (header : ValidationTraversal.FileHeader) : Nat :=
  header.code.n * header.logicalAncillas

def reservedQubits (c : Certificate source target env budget fuel) : Nat :=
  dataQubits c.header + encodedQubits c.header + env.eval c.physical

def physicalBands (c : Certificate source target env budget fuel) :
    List TargetExecution.Pair :=
  let bands := DynamicFileScope.collect (GuardedTargetExecution.atoms c.tree)
  [(0, dataQubits c.header)] ++
    bands.logical.map (expandBand (dataQubits c.header) c.header.code.n) ++
    bands.physical.map (expandBand (dataQubits c.header + encodedQubits c.header) 1)

/-- The same emitted allocation certificate gives a bound in physical qubits, with no
assumed physical layout and no second execution interpreter. -/
theorem physical_window (c : Certificate source target env budget fuel) :
    Window 0 (reservedQubits c) (physicalBands c) := by
  have data : Window 0 (dataQubits c.header) [(0, dataQubits c.header)] := by
    simp [Window]
  have logical := expand_window
    (widen_window c.windows.logical c.capacity.2.2.2) (dataQubits c.header) c.header.code.n
  have physical := expand_window
    (widen_window c.windows.physical c.capacity.1)
    (dataQubits c.header + encodedQubits c.header) 1
  simp only [Nat.mul_zero, Nat.add_zero] at logical
  simp only [Nat.mul_zero, Nat.add_zero, Nat.one_mul] at physical
  exact (data.append logical (Nat.zero_le _) (Nat.le_add_right _ _)).append physical
    (Nat.zero_le _) (Nat.le_add_right _ _)

theorem physical_checked (c : Certificate source target env budget fuel) :
    DynamicFileScope.checkBands (reservedQubits c) (physicalBands c) = true :=
  (physical_window c).checked le_rfl

/-- Expanding a reserved block interval charges every physical wire of every block. -/
theorem expanded_width (base size : Nat) (band : TargetExecution.Pair) :
    (expandBand base size band).2 - (expandBand base size band).1 =
      size * (band.2 - band.1) := by
  simp only [expandBand, Nat.mul_sub_left_distrib]
  omega

#verify_clean expand_disjoint
#verify_clean expand_window
#verify_clean widen_window
#verify_clean physical_window
#verify_clean physical_checked
#verify_clean expanded_width
end FormalRV.Compile.QecPhysicalCapacity
