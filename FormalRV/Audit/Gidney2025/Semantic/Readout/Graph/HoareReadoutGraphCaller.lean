import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphReindex

/-!
# Readout graph row at a caller's retained label

This module lets a caller supply the measured word as a function of its retained physical label: it reads
the input and output bits at a label's canonical index (`canonical`, `input_bits`, `output_bits`), evaluates
the readout phase (`phase_value`), and proves the parsed readout row on a caller's graph family
(`row_on_graph`). `signedKet_basis` shows that the selected graph basis ket has the existing readout label
and its exact phase.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphCaller

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam.Ex1W
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareReadoutContracts (Geometry)
open HoareXReadoutInstrument (branch phase branch_data branch_record branch_off)
open HoareXReadoutBranches (familyState)
open ReadoutGraphValues (defs word word_nat)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)
open ReadoutGraphDensity (indices mem_indices)

noncomputable def canonical (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (branch (v "base") (v "stride") (v "cb") (v "W") 0 f) (v "dim")

theorem canonical_mem (v : String → Nat) (hg : Geometry v) (f : Nat → Bool) :
    canonical v f ∈ indices v := by
  rw [mem_indices]
  refine ⟨bitWord_lt _ _, ?_⟩
  intro k hk
  constructor
  · rw [canonical, testBit_bitWord _ _ _ (hg.data_fit k hk)]
    exact branch_data _ _ _ _ _ _ hg.stride_pos hg.separated k hk
  · rw [canonical, testBit_bitWord _ _ _ (by have := hg.record_fit; omega),
      branch_record _ _ _ _ _ _ k hk, Nat.zero_testBit]

theorem input_bits (v : String → Nat) (hg : Geometry v) (f : Nat → Bool)
    (beta : Nat → Nat) (hf : ∀ k < v "W", f (v "cb" + k) = false)
    (hw : ∀ k < v "W", f (v "base" + v "stride" * k) =
      (beta (canonical v f)).testBit k) (q : Nat) (hq : q < v "dim") :
    ReadoutGraphFamily.input (v "base") (v "stride") (v "W")
      (word (v "W") (beta (canonical v f) : ℂ)) (canonical v f) q = f q := by
  have hd := ((mem_indices v _).mp (canonical_mem v hg f)).2
  by_cases hD : ∃ k < v "W", q = v "base" + v "stride" * k
  · obtain ⟨k, hk, rfl⟩ := hD
    rw [ReadoutGraphFamily.data_value _ _ _ _ _ _ hg.stride_pos hk
      (fun j hj ↦ (hd j hj).1), word_nat _ _ _ hk, hw k hk]
  have hdo : ∀ k < v "W", q ≠ v "base" + v "stride" * k :=
    fun k hk he ↦ hD ⟨k, hk, he⟩
  rw [ReadoutGraphFamily.input, ReadoutGraphInsertion.packed_bits _ _ _ _
    (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hg.stride_pos (Nat.add_left_cancel he))
    (fun k hk ↦ (hd k hk).1), bandOverW_off _ _ _ _ _ hdo,
    canonical, testBit_bitWord _ _ _ hq]
  by_cases hR : ∃ k < v "W", q = v "cb" + k
  · obtain ⟨k, hk, rfl⟩ := hR
    rw [branch_record _ _ _ _ _ _ k hk, Nat.zero_testBit, hf k hk]
  · exact branch_off _ _ _ _ _ q _ hdo (fun k hk he ↦ hR ⟨k, hk, he⟩)

theorem output_bits (v : String → Nat) (hg : Geometry v) (f : Nat → Bool)
    (m q : Nat) (hq : q < v "dim") :
    ReadoutGraphFamily.output (v "cb") (v "W") m (canonical v f) q =
      branch (v "base") (v "stride") (v "cb") (v "W") m f q := by
  have hd := ((mem_indices v _).mp (canonical_mem v hg f)).2
  rw [ReadoutGraphFamily.output, ReadoutGraphInsertion.packed_bits _ _ _ _
    (fun _ _ _ _ he ↦ Nat.add_left_cancel he) (fun k hk ↦ (hd k hk).2)]
  by_cases hR : ∃ k < v "W", q = v "cb" + k
  · obtain ⟨k, hk, rfl⟩ := hR
    rw [bandOverW_at _ _ _ _ _ hk (fun _ _ _ _ he ↦ Nat.add_left_cancel he),
      branch_record _ _ _ _ _ _ k hk]
  have hro : ∀ k < v "W", q ≠ v "cb" + k := fun k hk he ↦ hR ⟨k, hk, he⟩
  rw [bandOverW_off _ _ _ _ _ hro, canonical, testBit_bitWord _ _ _ hq]
  by_cases hD : ∃ k < v "W", q = v "base" + v "stride" * k
  · obtain ⟨k, hk, rfl⟩ := hD
    rw [branch_data _ _ _ _ _ _ hg.stride_pos hg.separated k hk,
      branch_data _ _ _ _ _ _ hg.stride_pos hg.separated k hk]
  · have hdo : ∀ k < v "W", q ≠ v "base" + v "stride" * k :=
      fun k hk he ↦ hD ⟨k, hk, he⟩
    rw [branch_off _ _ _ _ _ _ _ hdo hro, branch_off _ _ _ _ _ _ _ hdo hro]

theorem phase_value (v : String → Nat) (f : Nat → Bool) (beta : Nat → Nat)
    (hw : ∀ k < v "W", f (v "base" + v "stride" * k) =
      (beta (canonical v f)).testBit k) (m : Nat) :
    phase (v "base") (v "stride") (v "W") m f =
      ReadoutGraphFamily.sign (v "W") m (word (v "W") (beta (canonical v f) : ℂ)) := by
  apply ReadoutGraphPhase.phase_word
  intro k hk
  rw [word_nat _ _ _ hk]
  exact hw k hk

theorem row_on_graph (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (f : ι → Nat → Bool) (beta : Nat → Nat)
    (hf : ∀ i ∈ S, ∀ k < v "W", f i (v "cb" + k) = false)
    (hw : ∀ i ∈ S, ∀ k < v "W", f i (v "base" + v "stride" * k) =
      (beta (canonical v (f i))).testBit k) :
    c_eval C (superOf (v "dim") S a f) = ∑ m : Fin (2 ^ v "W"),
      (1 / 2 : ℂ) ^ v "W" •
        familyState (v "dim") (v "base") (v "stride") (v "cb") (v "W") S a f m := by
  rw [ReadoutGraphReindex.row_on_superposition F c v hc hr hg ht C rows S a
    (fun i ↦ canonical v (f i)) (fun z ↦ (beta z : ℂ)) f
    (fun i _ ↦ canonical_mem v hg (f i)) (fun i hi ↦ ?_)]
  · apply Finset.sum_congr rfl
    intro m _
    congr 1
    unfold familyState
    rw [superOf_eq_ket, superOf_eq_ket]
    have hv : ∑ i ∈ S,
        (a i * ReadoutGraphFamily.sign (v "W") m.val
          (word (v "W") (beta (canonical v (f i)) : ℂ))) •
          f_to_vec (v "dim")
            (ReadoutGraphFamily.output (v "cb") (v "W") m.val (canonical v (f i))) =
        ∑ i ∈ S, (a i * phase (v "base") (v "stride") (v "W") m.val (f i)) •
          f_to_vec (v "dim")
            (branch (v "base") (v "stride") (v "cb") (v "W") m.val (f i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← phase_value v (f i) beta (hw i hi) m.val]
      congr 1
      apply FormalRV.QParamSpec.Hoare.f_to_vec_congr
      intro q hq
      exact output_bits v hg (f i) m.val q hq
    rw [hv]
  · apply FormalRV.QParamSpec.Hoare.f_to_vec_congr
    intro q hq
    exact (input_bits v hg (f i) beta (hf i hi) (hw i hi) q hq).symm

#verify_clean canonical_mem
#verify_clean input_bits
#verify_clean output_bits
#verify_clean phase_value
#verify_clean row_on_graph

open FormalRV.QParamSpec.SeqBasisWriter
open ReadoutGraphChannel (graphKet familyKet)

theorem graphKet_basis (v : String → Nat) (hg : Geometry v) (f : Nat → Bool)
    (beta : Nat → Nat) (hf : ∀ k < v "W", f (v "cb" + k) = false)
    (hw : ∀ k < v "W", f (v "base" + v "stride" * k) =
      (beta (canonical v f)).testBit k) :
    graphKet v (fun z ↦ (beta z : ℂ)) (Pi.single (canonical v f) 1) =
      f_to_vec (v "dim") f := by
  simp only [graphKet, familyKet, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (canonical v f)]
  · simp only [Pi.single_eq_same, one_smul]
    apply FormalRV.QParamSpec.Hoare.f_to_vec_congr
    exact input_bits v hg f beta hf hw
  · intro z hz hne
    simp [Pi.single_eq_of_ne hne]
  · exact fun hn ↦ (hn (canonical_mem v hg f)).elim

theorem graph_pair_expansion (v : String → Nat) (hg : Geometry v) (beta : Nat → Nat)
    (rho : DensityMat (v "dim"))
    (hs : ∀ i j : Fin (2 ^ v "dim"), rho i j ≠ 0 →
      (∀ k < v "W", labelOf (v "dim") i (v "cb" + k) = false) ∧
      (∀ k < v "W", labelOf (v "dim") i (v "base" + v "stride" * k) =
        (beta (canonical v (labelOf (v "dim") i))).testBit k) ∧
      (∀ k < v "W", labelOf (v "dim") j (v "cb" + k) = false) ∧
      (∀ k < v "W", labelOf (v "dim") j (v "base" + v "stride" * k) =
        (beta (canonical v (labelOf (v "dim") j))).testBit k)) :
    rho = ∑ ij : Fin (2 ^ v "dim") × Fin (2 ^ v "dim"), rho ij.1 ij.2 •
      (graphKet v (fun z ↦ (beta z : ℂ))
        (Pi.single (canonical v (labelOf (v "dim") ij.1)) 1) *
        (graphKet v (fun z ↦ (beta z : ℂ))
          (Pi.single (canonical v (labelOf (v "dim") ij.2)) 1))ᴴ) := by
  conv_lhs => rw [expand_outerOf (v "dim") rho]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : rho i j = 0
  · simp only [hz, zero_smul]
  · obtain ⟨hi, hwi, hj, hwj⟩ := hs i j hz
    rw [graphKet_basis v hg _ beta hi hwi, graphKet_basis v hg _ beta hj hwj]
    rfl

#verify_clean graphKet_basis
#verify_clean graph_pair_expansion

open ReadoutGraphChannel (signedKet)

/-- The selected graph basis ket has the existing readout label and its exact phase. -/
theorem signedKet_basis (v : String → Nat) (hg : Geometry v) (f : Nat → Bool)
    (beta : Nat → ℂ) (m : Fin (2 ^ v "W")) :
    signedKet v beta m (Pi.single (canonical v f) 1) =
      ReadoutGraphFamily.sign (v "W") m.val
        (ReadoutGraphValues.word (v "W") (beta (canonical v f))) •
        f_to_vec (v "dim") (HoareXReadoutInstrument.branch
          (v "base") (v "stride") (v "cb") (v "W") m.val f) := by
  simp only [signedKet, familyKet, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (canonical v f)]
  · simp only [Pi.single_eq_same, one_smul]
    congr 1
    apply f_to_vec_congr
    exact output_bits v hg f m.val
  · intro z hz hne
    simp [Pi.single_eq_of_ne hne]
  · exact fun hn ↦ (hn (canonical_mem v hg f)).elim

#verify_clean signedKet_basis

end ReadoutGraphCaller

end FormalRV.Audit.Gidney2025
