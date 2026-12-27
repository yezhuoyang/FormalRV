import FormalRV.Compile.System.Protocol.AllocationExtent
import FormalRV.Compile.System.Protocol.SystemMagicPreparation

/-!
# Code-sized ports for batches of factory deliveries

This module defines code-sized ports for a parametric batch of typed factory deliveries: `width` (one
encoded block for T, three for CCZ), the counted operand `port` of each draw and the batch
`allocation`. Ownership is proved per batch slot (`port_contained`, `ports_disjoint`, `port_unique`,
`complete_cover`, with `port_size`, `batch_size` and `encoded_capacity`); callers reuse these interval
laws instead of expanding all physical qubits. These are address and allocation laws. The encoded state
produced by a factory remains its separate quantum contract, and its workspace/time/service costs remain
the system resource obligations.
-/

namespace FormalRV.Compile.SystemDeliveryPorts

open FormalRV.QParamQEC.Syntax FormalRV.System.SysProg
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamSpecSys

/-- One T state occupies one encoded block, and one CCZ state occupies three. -/
def width (code : CodeBlock) (species : MagicKind) : Nat :=
  SystemMagicPreparation.blocks species * code.n

/-- The actual counted operand of draw `index`, with a physical rather than logical base. -/
def port (code : CodeBlock) (species : MagicKind) (base index : IdxExpr) : Site :=
  SystemSites.encode .anc (.add base (.mul index (.lit (width code species))))
    (.lit (width code species))

/-- The batch's allocation count converts logical blocks to physical qubits once. -/
def allocation (code : CodeBlock) (species : MagicKind) (base count : IdxExpr) : Site :=
  SystemSites.encode .anc base (.mul count (.lit (width code species)))

theorem width_positive (code : CodeBlock) (species : MagicKind) (nonempty : 0 < code.n) :
    0 < width code species := by
  cases species <;> simp_all [width, SystemMagicPreparation.blocks]

theorem port_size (code : CodeBlock) (species : MagicKind) (base index : IdxExpr)
    (env : String → Nat) : (siteKeysAt env 1 (port code species base index)).length =
      SystemMagicPreparation.blocks species * code.n := by
  simp [port, SystemSites.encode_length, nexpr_eval, width]

theorem batch_size (code : CodeBlock) (species : MagicKind) (base count : IdxExpr)
    (env : String → Nat) : (siteKeysAt env 1 (allocation code species base count)).length =
      count.eval env * (SystemMagicPreparation.blocks species * code.n) := by
  simp [allocation, SystemSites.encode_length, nexpr_eval, width]

/-- Every physical output of an in-range draw belongs to the batch allocation. -/
theorem port_contained (code : CodeBlock) (species : MagicKind) (base count index : IdxExpr)
    (env : String → Nat) (inside : index.eval env < count.eval env) :
    siteKeysAt env 1 (port code species base index) ⊆
      siteKeysAt env 1 (allocation code species base count) := by
  intro key member
  simp only [port, allocation, SystemSites.mem_keys, nexpr_eval] at member ⊢
  have endBound := Nat.mul_le_mul_right (width code species) (Nat.succ_le_iff.mpr inside)
  rw [Nat.succ_mul] at endBound
  exact ⟨member.1, by omega, by omega⟩

/-- Distinct draws never alias output names, regardless of their execution times. -/
theorem ports_disjoint (code : CodeBlock) (species : MagicKind) (base left right : IdxExpr)
    (env : String → Nat) (ordered : left.eval env < right.eval env) :
    List.Disjoint (siteKeysAt env 1 (port code species base left))
      (siteKeysAt env 1 (port code species base right)) := by
  intro key lhs rhs
  simp only [port, SystemSites.mem_keys, nexpr_eval] at lhs rhs
  have endBound := Nat.mul_le_mul_right (width code species) (Nat.succ_le_iff.mpr ordered)
  rw [Nat.succ_mul] at endBound
  omega

/-- All factory-output identities are distinct within a draw as well as between draws. -/
theorem port_unique (code : CodeBlock) (species : MagicKind) (base index : IdxExpr)
    (env : String → Nat) : (siteKeysAt env 1 (port code species base index)).Nodup :=
  SystemSites.encode_unique env 1 .anc _ _

/-- Borrowing a proved logical prefix and converting to qubits preserves its ownership bound. -/
theorem encoded_capacity (code : CodeBlock) (allocation requested : Band) (env : String → Nat)
    (accepted : AllocationExtent.permits allocation requested = true) :
    (requested.hi.eval env - requested.lo.eval env) * code.n ≤
      (allocation.hi.eval env - allocation.lo.eval env) * code.n :=
  Nat.mul_le_mul_right code.n (AllocationExtent.permits_sound allocation requested env accepted).2

/-- Every allocated output is covered by a draw; the batch has neither holes nor lost outputs. -/
theorem complete_cover (code : CodeBlock) (species : MagicKind) (base count : IdxExpr)
    (env : String → Nat) (nonempty : 0 < code.n) (key : Reg × Nat) :
    key ∈ siteKeysAt env 1 (allocation code species base count) ↔
      ∃ index < count.eval env, key ∈ siteKeysAt env 1 (port code species base (.lit index)) := by
  constructor
  · intro member
    simp only [allocation, SystemSites.mem_keys, nexpr_eval] at member
    let offset := key.2 - base.eval env
    let index := offset / width code species
    have positive := width_positive code species nonempty
    have extent : offset < count.eval env * width code species := by dsimp [offset]; omega
    have inside : index < count.eval env := (Nat.div_lt_iff_lt_mul positive).mpr extent
    have remainder := Nat.mod_lt offset positive
    have decomposed := Nat.mod_add_div offset (width code species)
    refine ⟨index, inside, ?_⟩
    simp only [port, SystemSites.mem_keys, nexpr_eval]
    have offset_eq : base.eval env + offset = key.2 := by dsimp [offset]; omega
    have split : offset % width code species + index * width code species = offset := by
      simpa [index, Nat.mul_comm] using! decomposed
    exact ⟨member.1, by omega, by omega⟩
  · rintro ⟨index, inside, member⟩
    exact port_contained code species base count (.lit index) env inside member

#verify_clean complete_cover
#verify_clean width_positive
#verify_clean port_size
#verify_clean batch_size
#verify_clean port_contained
#verify_clean ports_disjoint
#verify_clean port_unique
#verify_clean encoded_capacity

end FormalRV.Compile.SystemDeliveryPorts
