import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutInstrument
import FormalRV.QParamSpec.Hoare.Record.RecordFamily
import FormalRV.QParamSpec.Basis.BasisAct

/-!
# Classical reconstruction and selected branches of the X-readout instrument

This module shows that the actual X-readout instrument satisfies classical reconstruction
(`chain_family_classical`) and has the selected subnormalized branches that conditional `ensures` clauses
need (`recorded_family_selected`, `chain_family_selected`). It does not implement a parsed conditional row:
the source clause, the record-placement bridge and the row binding remain required.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareXReadoutBranches

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareReadoutContracts HoareXReadoutInstrument

theorem recorded_word (base stride cb W : Nat) (n : Fin (2 ^ W)) (f : BasisFn) :
    ewWord cb W (branch base stride cb W n.val f) = n.val := by
  apply (bitWord_eq_iff _ W n.val n.isLt).mpr
  intro k hk
  exact branch_record base stride cb W n.val f k hk

theorem recorded_family_selected {dim base stride cb W : Nat} (hr : cb + W ≤ dim)
    (m n : Fin (2 ^ W)) {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn) :
    RecordPartition.branch dim cb W m
        (superOf dim S a (fun i ↦ branch base stride cb W n.val (f i))) =
      if m = n then superOf dim S a (fun i ↦ branch base stride cb W n.val (f i)) else 0 := by
  rw [superOf_eq_ket, RecordPartition.branch_vector, RecordPartition.projector_family hr]
  have hi (i : I) : ewWord cb W (branch base stride cb W n.val (f i)) = n.val :=
    recorded_word base stride cb W n (f i)
  simp_rw [hi]
  by_cases hm : m = n
  · subst n
    simp
  · have hn : n.val ≠ m.val := fun he ↦ hm (Fin.ext he.symm)
    simp [hm, hn]

noncomputable def familyState (dim base stride cb W : Nat) {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → BasisFn) (m : Fin (2 ^ W)) : DensityMat dim :=
  superOf dim S (fun i ↦ a i * phase base stride W m.val (f i))
    (fun i ↦ branch base stride cb W m.val (f i))

theorem familyState_selected {dim base stride cb W : Nat} (hr : cb + W ≤ dim)
    (m n : Fin (2 ^ W)) {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn) :
    RecordPartition.branch dim cb W m (familyState dim base stride cb W S a f n) =
      if m = n then familyState dim base stride cb W S a f n else 0 := by
  exact recorded_family_selected hr m n S _ f

theorem chain_family_fin (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) :
    c_eval (mxChain dim base stride cb W) (superOf dim S a f) =
      ∑ m : Fin (2 ^ W), (1 / 2 : ℂ) ^ W • familyState dim base stride cb W S a f m := by
  rw [chain_family dim W base stride cb hst hdata hrec hsep S a f hf]
  simp only [familyState, Finset.smul_sum]
  exact (Fin.sum_univ_eq_sum_range (fun m ↦ (1 / 2 : ℂ) ^ W •
    superOf dim S (fun i ↦ a i * phase base stride W m (f i))
      (fun i ↦ branch base stride cb W m (f i))) (2 ^ W)).symm

theorem chain_family_classical (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) :
    RecordPartition.ClassicalOn dim cb W
      (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) := by
  have he (m : Fin (2 ^ W)) :
      RecordPartition.branch dim cb W m (familyState dim base stride cb W S a f m) =
        familyState dim base stride cb W S a f m := by
    simpa using! familyState_selected hrec m m S a f
  have hc := RecordPartition.weighted_branches_classical hrec (fun _ ↦ (1 / 2 : ℂ) ^ W)
    (familyState dim base stride cb W S a f)
  simp_rw [he] at hc
  rw [chain_family_fin dim W base stride cb hst hdata hrec hsep S a f hf]
  exact hc

theorem chain_family_selected (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hf : ∀ i ∈ S, ∀ k < W, f i (cb + k) = false) (m : Fin (2 ^ W)) :
    RecordPartition.branch dim cb W m (c_eval (mxChain dim base stride cb W) (superOf dim S a f)) =
      (1 / 2 : ℂ) ^ W • familyState dim base stride cb W S a f m := by
  rw [chain_family_fin dim W base stride cb hst hdata hrec hsep S a f hf,
    RecordPartition.branch_sum]
  simp_rw [RecordPartition.branch_smul, familyState_selected hrec]
  simp

#verify_clean recorded_word
#verify_clean recorded_family_selected
#verify_clean familyState_selected
#verify_clean chain_family_fin
#verify_clean chain_family_classical
#verify_clean chain_family_selected

end FormalRV.Audit.Gidney2025.HoareXReadoutBranches
