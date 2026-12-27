import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Triple.SpecTripleCallFrame

/-!
# Reusing the cell-state backbone through the canonical Hoare judgment

`CellStep` now specializes `Triple` definitionally. This adapter performs the remaining
conversion from parsed basis writers to cell predicates, once for all source-bound callers.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisRail
open Matrix

theorem cellStep_iff_triple {dim : Nat} (C : BaseCom dim) (L M : List (Nat × Bool)) :
    CellStep dim C L M ↔ Triple (satCells dim L) C (satCells dim M) := Iff.rfl

/-- Combine two fixed-cell assertions on the same matrix using their existing projectors. -/
theorem satCells_append {dim : Nat} {L M : List (Nat × Bool)} {ρ : DensityMat dim}
    (hL : satCells dim L ρ) (hM : satCells dim M ρ) : satCells dim (L ++ M) ρ := by
  unfold satCells at *
  rw [cellsProj_append, Matrix.conjTranspose_mul]
  calc
    _ = cellsProj dim L * (cellsProj dim M * ρ * (cellsProj dim M)ᴴ) *
        (cellsProj dim L)ᴴ := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hM, hL]

/-- Two cell lists whose wires lie below `dim` append to one whose wires lie below `dim`. -/
theorem fit_app {dim : Nat} {A B : List (Nat × Bool)} (hA : ∀ p ∈ A, p.1 < dim)
    (hB : ∀ p ∈ B, p.1 < dim) : ∀ p ∈ A ++ B, p.1 < dim := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hA p hp
  · exact hB p hp

/-- A range writer only names wires strictly below its interpreted upper endpoint. -/
theorem zeroRange_cell_bound (de : DefEnv) (fuel : Nat) (c : Ctx) (lo hi : SExpr)
    (p : Nat × Bool) (hp : p ∈ writerCells de fuel c (.ketConst false (.range .q lo hi))) :
    p.1 < toN (SExpr.evalF de fuel c hi) := by
  simp only [writerCells, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [Band.wires, List.length_map, List.length_range, Nat.zero_add] at hlt
  simp only [Band.wires, List.getElem_map, List.getElem_range, Nat.sub_zero] at hget
  dsimp at hget ⊢
  omega

/-- Interpret two parsed basis writers using their existing support predicates. -/
theorem blockAt_of_cellStep {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {pre post : Assertion} {wp wq : Writer}
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpre : pre.ket = .w wp) (hpost : post.ket = .w wq)
    (hwp : isBasisWriter wp = true) (hwq : isBasisWriter wq = true)
    (h : CellStep dim C (writerCells de fuel c wp) (writerCells de fuel c wq)) :
    BlockAt b de fuel c dim C := by
  intro ρ hρ
  have hin : satisfiesWriter de fuel c dim wp ρ := by
    simpa only [AssertionHolds, postHolds, hA, Assertion.asWriter, hpre] using! hρ
  have hout := h ρ ((satisfiesWriter_iff_satCells de fuel c dim wp hwp ρ).mp hin)
  have hp := (satisfiesWriter_iff_satCells de fuel c dim wq hwq _).mpr hout
  simpa only [AssertionHolds, postHolds, hE, Assertion.asWriter, hpost] using! hp

/-- Consume a proved parsed basis contract at the cell interface used by caller handoffs. -/
theorem cellStep_of_blockAt {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {pre post : Assertion} {wp wq : Writer}
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpre : pre.ket = .w wp) (hpost : post.ket = .w wq)
    (hwp : isBasisWriter wp = true) (hwq : isBasisWriter wq = true)
    (h : BlockAt b de fuel c dim C) :
    CellStep dim C (writerCells de fuel c wp) (writerCells de fuel c wq) := by
  intro ρ hρ
  have hp := (satisfiesWriter_iff_satCells de fuel c dim wp hwp ρ).mpr hρ
  have hq := h ρ (by
    simpa only [AssertionHolds, postHolds, hA, Assertion.asWriter, hpre] using! hp)
  apply (satisfiesWriter_iff_satCells de fuel c dim wq hwq _).mp
  simpa only [AssertionHolds, postHolds, hE, Assertion.asWriter, hpost] using! hq

/-- A canonical basis input determines the local contract when the pair action is local.
The canonical-output fact is supplied by existing row or action proofs. -/
theorem blockAt_of_basis_meets {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {pre post : Assertion} {wp wq : Writer}
    {π : BasisFn → BasisFn}
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpre : pre.ket = .w wp) (hpost : post.ket = .w wq)
    (hwp : isBasisWriter wp = true) (hwq : isBasisWriter wq = true)
    (hpair : IsPairChannel dim C π)
    (hL : ∀ p ∈ writerCells de fuel c wp, p.1 < dim)
    (hM : ∀ p ∈ writerCells de fuel c wq, p.1 < dim)
    (hcons : Consistent (writerCells de fuel c wp))
    (hloc : WindowLocal (fun q ↦ ∃ p ∈ writerCells de fuel c wp, p.1 = q) π)
    (hcovered : ∀ p ∈ writerCells de fuel c wq,
      ∃ q ∈ writerCells de fuel c wp, q.1 = p.1)
    (hmeets : ∀ p ∈ writerCells de fuel c wq,
      π (basisOf de fuel c wp (fun _ ↦ false)) p.1 = p.2) :
    BlockAt b de fuel c dim C := by
  apply blockAt_of_cellStep hA hE hpre hpost hwp hwq
  refine CellStep.ofCall C π hpair _ hloc.1 hloc.2
    (writerCells de fuel c wp) (writerCells de fuel c wq)
    (writerCells de fuel c wp) (basisOf de fuel c wp (fun _ ↦ false)) hL hM
    (fun _ h ↦ h) (fun _ h ↦ h) (basisOf_meets de fuel c wp hwp hcons _) ?_ ?_
  · intro p hp _
    exact hmeets p hp
  · intro p hp hout
    exact (hout (hcovered p hp)).elim

/-- Reuse a prepared basis row on arbitrary caller states after proving its missing locality.
The structural obligations are interpreted separately at every admitted binder assignment. -/
theorem block_of_basis_specTriple {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {pre post : Assertion} {wp wq : Writer}
    {π : BasisFn → BasisFn}
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpre : pre.ket = .w wp) (hpost : post.ket = .w wq)
    (hwp : isBasisWriter wp = true) (hwq : isBasisWriter wq = true)
    (hpair : IsPairChannel dim C π) (hrow : specTriple b de fuel c dim C)
    (hstruct : underBinders de fuel b.binders c (fun cc ↦
      SProp'.holds de fuel cc b.requires →
        (∀ p ∈ writerCells de fuel cc wp, p.1 < dim) ∧
        (∀ p ∈ writerCells de fuel cc wq, p.1 < dim) ∧
        Consistent (writerCells de fuel cc wp) ∧
        WindowLocal (fun q ↦ ∃ p ∈ writerCells de fuel cc wp, p.1 = q) π ∧
        (∀ p ∈ writerCells de fuel cc wq,
          ∃ q ∈ writerCells de fuel cc wp, q.1 = p.1))) :
    Block b de fuel c dim C := by
  have hmeets := specTriple_meets hA hpre hwp hE hpost hwq hpair hrow
  refine underBinders_mp2 de fuel b.binders c _ _ _ ?_ hmeets hstruct
  intro cc hm hs hreq
  obtain ⟨hL, hM, hcons, hloc, hcovered⟩ := hs hreq
  exact blockAt_of_basis_meets hA hE hpre hpost hwp hwq hpair
    hL hM hcons hloc hcovered (hm hM)

#verify_clean satCells_append
#verify_clean cellStep_of_blockAt

end FormalRV.QParamSpec.Hoare
