import FormalRV.QParamSpec.Hoare.Record.RecordFrame
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphBasis

/-!
# Spectator cells and graph entries from the coherent readout row

This module shows that the stronger coherent readout row also recovers the reset assertion on mixed
spectators. `reset_with_cells` retains fixed spectator cells by consuming the parsed readout assertion, with
the generic Kraus support rule supplying cross-term support; the later lemmas read branch marginals
(`cells_of_branch_marginal`, `branch_diagonal`, `branch_pair_cells`) and recover the graph entries of a
state from a reference or a marginal (`graph_entries_of_reference`, `graph_entries_of_marginal`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphSupport

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf superOf_singleton)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Audit.Gidney2025.HoareReadoutContracts (Geometry dataCells)
open FormalRV.Audit.Gidney2025.HoareXReadoutInstrument (branch branch_data branch_off)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphAssertions (Values)

theorem data_fit (v : String → Nat) (hg : Geometry v) (x : Nat) :
    ∀ p ∈ dataCells v x, p.1 < v "dim" := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact hg.data_fit k (List.mem_range.mp hk)

/-- Retain fixed spectator cells by consuming the parsed readout assertion.
The generic Kraus support rule supplies cross-term support; no callee body is inspected. -/
theorem reset_with_cells (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < v "dim")
    (hdis : ∀ p ∈ L, ∀ k < v "W",
      p.1 ≠ v "base" + v "stride" * k ∧ p.1 ≠ v "cb" + k) :
    Triple (satCells (v "dim") (zeroBandCells (v "cb") (v "W") ++ L)) C
      (satCells (v "dim") (dataCells v 0 ++ L)) := by
  have hfit : ∀ p ∈ zeroBandCells (v "cb") (v "W") ++ L, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have := hg.record_fit
      omega
    · exact hL p hp
  apply triple_of_basis_support C _ _ hfit
  intro f hf
  have hrec (k : Nat) (hk : k < v "W") : f (v "cb" + k) = false :=
    hf _ (List.mem_append_left _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  let x := bitWord (fun k ↦ f (v "base" + v "stride" * k)) (v "W")
  have he := ReadoutGraphBasis.row_on_basis_family F c v hc hr hg ht C rows
    ({0} : Finset Nat) (fun _ ↦ 1) (fun _ ↦ f) x (fun _ _ ↦ hrec)
    (fun _ _ k hk ↦
      (testBit_bitWord (fun j ↦ f (v "base" + v "stride" * j)) (v "W") k hk).symm)
  simp only [superOf_singleton] at he
  change satCells (v "dim") (dataCells v 0 ++ L)
    (c_eval C (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf (v "dim") f))
  rw [he]
  apply satCells_sum
  intro m _
  apply satCells_smul
  apply satCells_pure_of_meets _ _ (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact data_fit v hg 0 p hp
    · exact hL p hp)
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    rw [Nat.zero_testBit]
    exact branch_data _ _ _ _ _ _ hg.stride_pos hg.separated k (List.mem_range.mp hk)
  · rw [branch_off _ _ _ _ _ _ _ (fun k hk ↦ (hdis p hp k hk).1)
      (fun k hk ↦ (hdis p hp k hk).2)]
    exact hf p (List.mem_append_right _ hp)

theorem reset_support (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C) :
    Triple (satCells (v "dim") (zeroBandCells (v "cb") (v "W"))) C
      (satCells (v "dim") (dataCells v 0)) := by
  simpa only [List.append_nil] using! reset_with_cells F c v hc hr hg ht C rows []
    (fun p hp ↦ False.elim (List.not_mem_nil hp))
    (fun p hp ↦ False.elim (List.not_mem_nil hp))

#verify_clean data_fit
#verify_clean reset_with_cells
#verify_clean reset_support

open scoped ComplexOrder
open Matrix
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open RecordPartition (branch projector)
open ReadoutGraphCaller (canonical)

theorem cells_of_branch_marginal (dim base width : Nat) (rs : List Nat)
    (hr : ∀ w ∈ rs, w < dim)
    (hb : ∀ w ∈ rs, ∀ q ∈ strideWires base 1 width, q ≠ w)
    (rho sigma : DensityMat dim) (hpos : rho.PosSemidef)
    (he : forgetRest dim rs rho = forgetRest dim rs sigma)
    (m : Fin (2 ^ width)) (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (hd : ∀ p ∈ L, ∀ w ∈ rs, p.1 ≠ w)
    (hs : satCells dim L (branch dim base width m sigma)) :
    satCells dim L (branch dim base width m rho) := by
  apply satCells_of_forgetRest L rs hL hr hd _
    (hpos.mul_mul_conjTranspose_same (projector dim base width m))
  change satCells dim L (forgetRest dim rs (branch dim base width m rho))
  rw [RecordPartition.branch_marginal_transport dim base width rs hb m rho sigma he]
  exact satCells_forgetRest L rs hd _ hs

theorem column_zero_of_diag_zero {dim : Nat} (rho : DensityMat dim)
    (hpos : rho.PosSemidef) (j : Fin (2 ^ dim)) (hz : rho j j = 0) :
    ∀ i, rho i j = 0 := by
  have hv : rho *ᵥ Pi.single j 1 = 0 :=
    (hpos.dotProduct_mulVec_zero_iff (Pi.single j 1)).mp (by simpa using! hz)
  intro i
  have hi := congrFun hv i
  simpa using! hi

theorem diag_nonzero_of_entry {dim : Nat} (rho : DensityMat dim)
    (hpos : rho.PosSemidef) (i j : Fin (2 ^ dim)) (hij : rho i j ≠ 0) :
    rho i i ≠ 0 ∧ rho j j ≠ 0 := by
  constructor
  · intro hi
    have hji := column_zero_of_diag_zero rho hpos i hi j
    have hH := congrFun (congrFun hpos.1 i) j
    exact hij (hH.symm.trans (by simp only [Matrix.conjTranspose_apply, hji, star_zero]))
  · exact fun hj ↦ hij (column_zero_of_diag_zero rho hpos j hj i)

theorem branch_diagonal (dim base width : Nat) (hf : base + width ≤ dim)
    (rho : DensityMat dim) (i : Fin (2 ^ dim)) :
    branch dim base width
      ⟨ewWord base width (labelOf dim i), bitWord_lt _ _⟩ rho i i = rho i i := by
  have hws : ∀ w ∈ strideWires base 1 width, w < dim := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hk
    omega
  have hpattern : ∀ p ∈ (strideWires base 1 width).zipIdx,
      nat_to_funbool dim i.val p.1 =
        (ewWord base width (labelOf dim i)).testBit p.2 := by
    rw [strideWires_one_eq]
    apply (FormalRV.QParamSpec.BasisReadoutEvent.window_pattern_iff _ _ _ _).mpr
    intro k hk
    exact (testBit_bitWord (fun t ↦ labelOf dim i (base + t)) width k hk).symm
  simp only [RecordPartition.branch, projector,
    FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal dim _ _ hws,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.star_apply, ite_eq_left hpattern, star_one, mul_one, one_mul]

theorem meets_of_branch_support (dim base width : Nat) (hf : base + width ≤ dim)
    (rho : DensityMat dim) (i : Fin (2 ^ dim)) (hi : rho i i ≠ 0)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hs : satCells dim L (branch dim base width
      ⟨ewWord base width (labelOf dim i), bitWord_lt _ _⟩ rho)) :
    ∀ p ∈ L, labelOf dim i p.1 = p.2 := by
  apply (cellsInd_eq_one_iff _ _).mp
  by_contra hn
  have he := entries_of_stab dim _ _ (cellsProj_mul_f_to_vec dim L hL) _ hs i i
  rw [cellsInd_eq_zero_of_ne_one _ _ hn, zero_mul, zero_mul,
    branch_diagonal dim base width hf rho i] at he
  exact hi he

theorem correlation_of_marginal (dim base width : Nat) (hf : base + width ≤ dim)
    (rs : List Nat) (hr : ∀ w ∈ rs, w < dim)
    (hb : ∀ w ∈ rs, ∀ q ∈ strideWires base 1 width, q ≠ w)
    (rho sigma : DensityMat dim) (hpos : rho.PosSemidef)
    (he : forgetRest dim rs rho = forgetRest dim rs sigma)
    (L : Fin (2 ^ width) → List (Nat × Bool))
    (hL : ∀ m, ∀ p ∈ L m, p.1 < dim)
    (hd : ∀ m, ∀ p ∈ L m, ∀ w ∈ rs, p.1 ≠ w)
    (hs : ∀ m, satCells dim (L m) (branch dim base width m sigma))
    (i j : Fin (2 ^ dim)) (hij : rho i j ≠ 0) :
    (∀ p ∈ L ⟨ewWord base width (labelOf dim i), bitWord_lt _ _⟩,
      labelOf dim i p.1 = p.2) ∧
    (∀ p ∈ L ⟨ewWord base width (labelOf dim j), bitWord_lt _ _⟩,
      labelOf dim j p.1 = p.2) := by
  have hdiag := diag_nonzero_of_entry rho hpos i j hij
  constructor
  · exact meets_of_branch_support dim base width hf rho i hdiag.1 _ (hL _)
      (cells_of_branch_marginal dim base width rs hr hb rho sigma hpos he _ _
        (hL _) (hd _) (hs _))
  · exact meets_of_branch_support dim base width hf rho j hdiag.2 _ (hL _)
      (cells_of_branch_marginal dim base width rs hr hb rho sigma hpos he _ _
        (hL _) (hd _) (hs _))

theorem branch_family_cells {ι : Type} (dim base width : Nat) (hf : base + width ≤ dim)
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (m : Fin (2 ^ width))
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hl : ∀ x ∈ S, ewWord base width (lab x) = m.val → ∀ p ∈ L, lab x p.1 = p.2) :
    satCells dim L (branch dim base width m (superOf dim S a lab)) := by
  have he : branch dim base width m (superOf dim S a lab) =
      superOf dim S (fun x ↦ if ewWord base width (lab x) = m.val then a x else 0) lab := by
    rw [superOf_eq_ket, superOf_eq_ket]
    exact RecordPartition.branch_family hf m S a lab
  rw [he]
  unfold superOf
  apply satCells_sum
  intro x hx
  apply satCells_sum
  intro y hy
  by_cases hax : ewWord base width (lab x) = m.val
  · by_cases hay : ewWord base width (lab y) = m.val
    · exact satCells_smul _ (satCells_outerOf L hL _ _ (hl x hx hax) (hl y hy hay))
    · simp only [ite_eq_right hay, star_zero, mul_zero, zero_smul,
        satCells, Matrix.zero_mul]
  · simp only [ite_eq_right hax, zero_mul, zero_smul, satCells, Matrix.mul_zero]

theorem branch_pair_cells (dim base width : Nat) (hf : base + width ≤ dim)
    (f g : Nat → Bool) (m : Fin (2 ^ width))
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hl : ewWord base width f = m.val → ∀ p ∈ L, f p.1 = p.2)
    (hr : ewWord base width g = m.val → ∀ p ∈ L, g p.1 = p.2) :
    satCells dim L (branch dim base width m (outerOf dim f g)) := by
  unfold RecordPartition.branch
  rw [conj_outerOf_of_scalarAction dim _ _ (RecordPartition.projector_basis hf m)]
  by_cases hfm : ewWord base width f = m.val
  · by_cases hgm : ewWord base width g = m.val
    · exact satCells_smul _ (satCells_outerOf L hL f g (hl hfm) (hr hgm))
    · simp only [ite_eq_right hgm, star_zero, mul_zero, zero_smul, satCells, Matrix.zero_mul]
  · simp only [ite_eq_right hfm, zero_mul, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]

theorem graph_entries_of_reference (v : String → Nat) (hg : Geometry v)
    (addr aw : Nat) (ha : addr + aw ≤ v "dim") (rs : List Nat)
    (hr : ∀ w ∈ rs, w < v "dim")
    (haddr : ∀ w ∈ rs, ∀ q ∈ strideWires addr 1 aw, q ≠ w)
    (hdata : ∀ w ∈ rs, ∀ k < v "W", v "base" + v "stride" * k ≠ w)
    (hrec : ∀ w ∈ rs, ∀ k < v "W", v "cb" + k ≠ w)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    (sigma : DensityMat (v "dim"))
    (he : forgetRest (v "dim") rs rho = forgetRest (v "dim") rs sigma)
    (table beta : Nat → Nat)
    (hb : ∀ f, beta (canonical v f) = table (ewWord addr aw f))
    (hs : ∀ m : Fin (2 ^ aw),
      satCells (v "dim") (dataCells v (table m.val) ++ zeroBandCells (v "cb") (v "W"))
        (branch (v "dim") addr aw m sigma))
    (i j : Fin (2 ^ v "dim")) (hij : rho i j ≠ 0) :
    (∀ k < v "W", labelOf (v "dim") i (v "cb" + k) = false) ∧
    (∀ k < v "W", labelOf (v "dim") i (v "base" + v "stride" * k) =
      (beta (canonical v (labelOf (v "dim") i))).testBit k) ∧
    (∀ k < v "W", labelOf (v "dim") j (v "cb" + k) = false) ∧
    (∀ k < v "W", labelOf (v "dim") j (v "base" + v "stride" * k) =
      (beta (canonical v (labelOf (v "dim") j))).testBit k) := by
  let L (m : Fin (2 ^ aw)) := dataCells v (table m.val) ++ zeroBandCells (v "cb") (v "W")
  have hL (m : Fin (2 ^ aw)) : ∀ p ∈ L m, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact data_fit v hg _ p hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have := hg.record_fit
      omega
  have hd (m : Fin (2 ^ aw)) : ∀ p ∈ L m, ∀ w ∈ rs, p.1 ≠ w := by
    intro p hp w hwr
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact hdata w hwr k (List.mem_range.mp hk)
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      exact hrec w hwr k hk
  have h := correlation_of_marginal _ addr aw ha rs hr haddr rho
    sigma hpos he L hL hd hs i j hij
  have conv (z : Fin (2 ^ v "dim"))
      (hz : ∀ p ∈ L ⟨ewWord addr aw (labelOf (v "dim") z), bitWord_lt _ _⟩,
        labelOf (v "dim") z p.1 = p.2) :
      (∀ k < v "W", labelOf (v "dim") z (v "cb" + k) = false) ∧
      (∀ k < v "W", labelOf (v "dim") z (v "base" + v "stride" * k) =
        (beta (canonical v (labelOf (v "dim") z))).testBit k) := by
    constructor
    · intro k hk
      exact hz _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
    · intro k hk
      rw [hb]
      exact hz _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨k, List.mem_range.mpr hk, rfl⟩))
  exact ⟨(conv i h.1).1, (conv i h.1).2, (conv j h.2).1, (conv j h.2).2⟩

theorem graph_entries_of_marginal (v : String → Nat) (hg : Geometry v)
    (addr aw : Nat) (ha : addr + aw ≤ v "dim") (rs : List Nat)
    (hr : ∀ w ∈ rs, w < v "dim")
    (haddr : ∀ w ∈ rs, ∀ q ∈ strideWires addr 1 aw, q ≠ w)
    (hdata : ∀ w ∈ rs, ∀ k < v "W", v "base" + v "stride" * k ≠ w)
    (hrec : ∀ w ∈ rs, ∀ k < v "W", v "cb" + k ≠ w)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest (v "dim") rs rho = forgetRest (v "dim") rs (superOf (v "dim") S a lab))
    (table beta : Nat → Nat)
    (hb : ∀ f, beta (canonical v f) = table (ewWord addr aw f))
    (hf : ∀ x ∈ S, ∀ k < v "W", lab x (v "cb" + k) = false)
    (hw : ∀ x ∈ S, ∀ k < v "W", lab x (v "base" + v "stride" * k) =
      (table (ewWord addr aw (lab x))).testBit k)
    (i j : Fin (2 ^ v "dim")) (hij : rho i j ≠ 0) :
    (∀ k < v "W", labelOf (v "dim") i (v "cb" + k) = false) ∧
    (∀ k < v "W", labelOf (v "dim") i (v "base" + v "stride" * k) =
      (beta (canonical v (labelOf (v "dim") i))).testBit k) ∧
    (∀ k < v "W", labelOf (v "dim") j (v "cb" + k) = false) ∧
    (∀ k < v "W", labelOf (v "dim") j (v "base" + v "stride" * k) =
      (beta (canonical v (labelOf (v "dim") j))).testBit k) := by
  apply graph_entries_of_reference v hg addr aw ha rs hr haddr hdata hrec rho hpos
    (superOf (v "dim") S a lab) he table beta hb ?_ i j hij
  intro m
  apply branch_family_cells _ addr aw ha S a lab m _ (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact data_fit v hg _ p hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have := hg.record_fit
      omega)
  intro x hx hxword p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    rw [hw x hx k (List.mem_range.mp hk), hxword]
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    exact hf x hx k hk

#verify_clean cells_of_branch_marginal
#verify_clean column_zero_of_diag_zero
#verify_clean diag_nonzero_of_entry
#verify_clean branch_diagonal
#verify_clean meets_of_branch_support
#verify_clean correlation_of_marginal
#verify_clean branch_family_cells
#verify_clean branch_pair_cells
#verify_clean graph_entries_of_reference
#verify_clean graph_entries_of_marginal

section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
open FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-- A nonzero matrix entry has both basis labels in the asserted cell support. -/
theorem meets_of_satCells_entry {dim : Nat} (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (rho : DensityMat dim) (h : satCells dim L rho)
    (i j : Fin (2 ^ dim)) (hne : rho i j ≠ 0) :
    (∀ p ∈ L, labelOf dim i p.1 = p.2) ∧ (∀ p ∈ L, labelOf dim j p.1 = p.2) := by
  have he := entries_of_stab dim _ _ (cellsProj_mul_f_to_vec dim L hL) rho h i j
  rw [star_cellsInd] at he
  constructor <;> apply (cellsInd_eq_one_iff _ _).mp <;> by_contra hn
  · rw [cellsInd_eq_zero_of_ne_one _ _ hn, zero_mul, zero_mul] at he
    exact hne he
  · rw [cellsInd_eq_zero_of_ne_one _ _ hn, mul_zero, zero_mul] at he
    exact hne he

#verify_clean meets_of_satCells_entry

end

end ReadoutGraphSupport

end FormalRV.Audit.Gidney2025
