import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCoherentUse
import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex

/-!
# Lookup contract with arbitrary coherent spectators

This module consumes the parsed lookup contract with arbitrary coherent spectators. The row names every
wire on entry, so any basis input carrying the source's state on the owned wires is a family member at
its own spectator word, and a finite family of them is the parsed family at the collected amplitude: the
row applies directly, with no polarization. The output basis description `restore` writes only the
source-owned wires and restores the caller's spectator assignment everywhere else (`restore_owned`,
`restore_spectator`), and `label_restore` identifies the exit member at the input's spectator word with
the restored output.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLookupInput

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (collectAmplitude sum_collectAmplitude)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs)
open HoareLookupWriters HoareLookupContract HoareLookupCells HoareLookupCoherentUse LookupPP

/-- The source writer with the caller's actual spectator assignment restored. -/
noncomputable def restore (v : String → Nat) (f : BasisFn) (addr y : Nat) : BasisFn :=
  fun q ↦ if q ∈ owned v true then state v addr y q else f q

theorem restore_owned (v : String → Nat) (f : BasisFn) (addr y q : Nat)
    (hq : q ∈ owned v true) : restore v f addr y q = state v addr y q := by
  simp only [restore, ite_eq_left hq]

theorem restore_spectator (v : String → Nat) (f : BasisFn) (addr y q : Nat)
    (hq : q ∉ owned v true) : restore v f addr y q = f q := by
  simp only [restore, ite_eq_right hq]

/-- the exit member at the input's spectator word is the restored output -/
theorem label_restore (v : String → Nat) (h : Layout v) (f : BasisFn) (addr y : Nat) :
    f_to_vec (v "dim") (label v (bitWord f (v "dim")) addr y) =
      f_to_vec (v "dim") (restore v f addr y) := by
  apply f_to_vec_congr
  intro q hq
  have hpow := Nat.two_pow_pos (v "a")
  have hre : recEnd v = v "cb" + records v := rfl
  have hpc := h.product_records
  have hda := h.data_address
  have hap := h.address_product
  have hst := h.stride_pos
  by_cases hown : q ∈ owned v true
  · rw [restore_owned v f addr y q hown]
    by_cases hlow : q ∈ owned v false
    · exact label_owned v h _ addr y q hlow
    · have hrec : v "cb" ≤ q ∧ q < recEnd v := by
        rw [mem_owned] at hown hlow
        rcases hown with hq | hq | hq | ⟨_, j, hj, rfl⟩
        · exact absurd (Or.inl hq) hlow
        · exact absurd (Or.inr (Or.inl hq)) hlow
        · exact absurd (Or.inr (Or.inr (Or.inl hq))) hlow
        · exact ⟨by omega, by omega⟩
      have hpp : ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "a") := by omega
      have hp : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j := by
        intro j hj he
        have := Nat.mul_lt_mul_of_pos_left hj hst
        omega
      have ha : ∀ j < v "a", q ≠ v "addrBase" + j := by intro j hj he; omega
      rw [label_off v _ addr y q hpp hp ha, spect_rec v _ q hrec,
        state_above v h addr y q (by omega)]
  · rw [restore_spectator v f addr y q hown]
    rw [mem_owned] at hown
    push_neg at hown
    have hrec : ¬ (v "cb" ≤ q ∧ q < recEnd v) := by
      rintro ⟨hlo, hhi⟩
      exact hown.2.2.2 rfl (q - v "cb") (by omega) (by omega)
    have hpp : ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "a") := by
      rintro ⟨hlo, hhi⟩
      exact hown.2.2.1 (q - v "ppBase") (by omega) (by omega)
    have hp : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j :=
      fun j hj he ↦ hown.2.1 j hj he.symm
    have ha : ∀ j < v "a", q ≠ v "addrBase" + j := fun j hj he ↦ hown.1 j hj he.symm
    rw [label_off v _ addr y q hpp hp ha, spect_at v _ q hq (by omega)]
    exact testBit_bitWord f (v "dim") q hq


#verify_clean restore_owned
#verify_clean restore_spectator
#verify_clean label_restore

end FormalRV.Audit.Gidney2025.HoareLookupInput
