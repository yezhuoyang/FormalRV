import FormalRV.Compile.Register.WireObservationOperators
import FormalRV.Compile.Register.AddressedTensorTransport
import FormalRV.Compile.System.Physical.EncoderMaintenance
import FormalRV.Compile.System.Physical.SystemPhysicalArena

/-! Arbitrary signed Pauli words under the existing wire-observation charts. Only bounded,
injective wire addresses are premises; operator equality and coherent spectator transport
follow from the existing tensor/permutation laws. No finite permutation search is executed. -/
namespace FormalRV.Compile.WireObservationPauli

open FormalRV.Framework.PauliSem AddressedPauliMatrix SignedPauliMatrix
open SystemTensorEmbedding SystemTensorPermutation
open scoped Kronecker
set_option autoImplicit false

theorem split {n extra : Nat} {ports : Fin n → Fin (n + extra)}
    (c : LogicalSubsystem.Certificate ports) (placement : Nat → Nat)
    (matching : ∀ i : Fin n, placement i.val = (ports i).val) (word : PauliString) :
    (signedMatrix (n + extra) (ambient (n + extra) n placement word)).submatrix
        c.split c.split =
      (1 : Matrix (Fin (2 ^ extra)) (Fin (2 ^ extra)) ℂ) ⊗ₖ signedMatrix n word := by
  have matrix := AddressedTensorTransport.addressed_matrix n extra n id placement
    (fun _ bounded ↦ bounded) (fun _ _ _ _ same ↦ same) c.permutation
    (fun i ↦ by simpa only [id_eq, c.placed i] using matching i) word
  rw [EncoderMaintenance.ambient_identity] at matrix
  rw [← matrix]
  ext ⟨h, l⟩ ⟨h', l'⟩
  change embed n extra (signedMatrix n word)
      ((basisPerm c.permutation).symm
        (basisPerm c.permutation (paddingIndex n extra (l, h))))
      ((basisPerm c.permutation).symm
        (basisPerm c.permutation (paddingIndex n extra (l', h')))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, embed_apply]
  exact mul_comm _ _

/-- The result is independent of how the chart names its inactive spectator coordinates. -/
theorem chart {n width : Nat} {ports : Fin n → Fin width}
    {H : Type*} [DecidableEq H] (a : WireObservationChart.Certificate ports H)
    (bounds : n ≤ width) (injective : Function.Injective ports) (placement : Nat → Nat)
    (matching : ∀ i : Fin n, placement i.val = (ports i).val) (word : PauliString) :
    (signedMatrix width (ambient width n placement word)).submatrix a.index a.index =
      (1 : Matrix H H ℂ) ⊗ₖ signedMatrix n word := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bounds
  obtain ⟨permutation, placed⟩ := LayoutSearch.extension_exists ports injective
  let c : LogicalSubsystem.Certificate ports := ⟨permutation, placed⟩
  exact WireObservationOperators.transport a (WireObservationOperators.subsystem c) _ _
    (split c placement matching word)

theorem contiguous {n : Nat} {space : SystemPhysicalArena.Space}
    {arena : SystemEncoder.Block n} (c : SystemPhysicalArena.Certificate space arena)
    (word : PauliString) :
    (signedMatrix space.width (ambient space.width (n + 2) (c.start + ·) word)).submatrix
        c.chart.index c.chart.index = (1 : Matrix _ _ ℂ) ⊗ₖ signedMatrix (n + 2) word :=
  chart c.chart (by have bound := c.bound; omega) c.ports_injective (c.start + ·)
    (fun _ ↦ rfl) word

#verify_clean split
#verify_clean chart
#verify_clean contiguous

end FormalRV.Compile.WireObservationPauli
