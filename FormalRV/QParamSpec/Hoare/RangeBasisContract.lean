import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QParamSpec.GateLocality

/-!
# Interval basis rows through the pair-channel interface

This module proves `block_of_range_basis`, which lifts full interval basis rows to a source block
through the pair-channel and gate-locality interface.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter

/-- A prepared interval row is local when its implementation reads and writes only that interval.
The actual source guard is retained at each binder; no spectator initialization is inferred. -/
theorem block_of_range_basis {b : SpecBlock} {de : DefEnv} {F dim W : Nat} {c : Ctx}
    {C : BaseCom dim} {π : BasisFn → BasisFn} {bound before after : SExpr}
    (hA : b.assumes = some { ket := .w (.ketE before (.range .q (.lit 0) bound)) })
    (hE : b.ensures = some { ket := .w (.ketE after (.range .q (.lit 0) bound)) })
    (hpair : IsPairChannel dim C π) (hrow : specTriple b de F c dim C)
    (hfit : W ≤ dim) (hloc : WindowLocal (fun q ↦ q < W) π)
    (hbound : underBinders de F b.binders c (fun cc ↦
      SProp'.holds de F cc b.requires → SExpr.evalF de F cc bound = (W : ℂ))) :
    Block b de F c dim C := by
  apply block_of_basis_specTriple hA hE rfl rfl rfl rfl hpair hrow
  apply underBinders_mp1 de F b.binders c _ _ ?_ hbound
  intro cc hb hr
  have hw : Band.wires de F cc (.range .q (.lit 0) bound) = strideWires 0 1 W := by
    simpa only [Nat.sub_zero] using! wires_range_q de F cc (.lit 0) bound 0 W
      (evalF_lit_any _ _ _ _) (hb hr)
  have cells (e : SExpr) : writerCells de F cc (.ketE e (.range .q (.lit 0) bound)) =
      (List.range W).map (fun i ↦ (i, (toN (SExpr.evalF de F cc e)).testBit i)) := by
    simpa only [Nat.one_mul, Nat.zero_add] using!
      cellsEq_ketE_stride de F cc e (.range .q (.lit 0) bound) 0 1 W _ hw rfl
  rw [cells before, cells after]
  have mem_bound (v : Nat) (p : Nat × Bool)
      (hp : p ∈ (List.range W).map (fun i ↦ (i, v.testBit i))) : p.1 < W := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mp hi
  have covered (q : Nat) (hq : q < W) :
      ∃ p ∈ (List.range W).map
        (fun i ↦ (i, (toN (SExpr.evalF de F cc before)).testBit i)), p.1 = q :=
    ⟨_, List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩, rfl⟩
  refine ⟨fun p hp ↦ lt_of_lt_of_le (mem_bound _ p hp) hfit,
    fun p hp ↦ lt_of_lt_of_le (mem_bound _ p hp) hfit, ?_, ?_,
    fun p hp ↦ covered p.1 (mem_bound _ p hp)⟩
  · intro p hp q hq he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    simp only [show i = j from he]
  · exact hloc.mono covered

#verify_clean block_of_range_basis

end FormalRV.QParamSpec.Hoare
