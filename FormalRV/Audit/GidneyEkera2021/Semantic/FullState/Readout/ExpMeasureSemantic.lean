import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ReadoutRow

/-!
# The whole row of `gExpAllMeasure` with its outcomes

This module proves the authored row of `gExpAllMeasure`, `outcomes` included, for the leaf's own command
(`er_semantic`). At each word the row's input is that word alone (`valid_allCells`), so the leaf's output
is the post word and the records read the exponent word with probability `1` (`bandReadsProb_word`,
`er_outcomes`). The record band is read from the row's record base and the gadget's declared width.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gExpAllMeasure`'s whole row: `ensures` and `outcomes` on valid inputs

At each word the row's input is that word alone (a valid state on every cell of it), so the leaf's
output is the post word: the records read the exponent word with probability `1`. The record band
`c[cb − (expWire + n), cb + n − (expWire + n))` is read from the row's record base, the gadget's
declared width `expWire + n`. -/

namespace GEFullStatePilot

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open GEWordContract
open Matrix

/-- a valid state on every cell of a word is that word -/
theorem valid_allCells {dim e : Nat} (he : e < 2 ^ dim) {ρ : DensityMat dim}
    (hv : ValidState ρ) (h : satCells dim (allCells dim e) ρ) :
    ρ = word dim e * (word dim e)ᴴ := by
  have hs := satCells_allCells he h
  have htr := congrArg Matrix.trace hs
  rw [Matrix.trace_smul, trace_word_outer dim e he, smul_eq_mul, mul_one, hv.2] at htr
  rw [hs, ← htr, one_smul]

/-- a word reads its own band with probability `1` -/
theorem bandReadsProb_word {dim : Nat} (b n x w : Nat) (hb : b + n ≤ dim)
    (h : ∀ i, i < n → x.testBit (b + i) = w.testBit i) :
    bandReadsProb dim ((List.range n).map (fun j ↦ b + j)) w (word dim x * (word dim x)ᴴ) = 1 := by
  have hc : ∀ p ∈ ((List.range n).map (fun j ↦ b + j)).zipIdx,
      Nat.testBit x p.1 = Nat.testBit w p.2 := by
    intro p hp
    rw [← strideWires_one_eq, zipIdx_strideWires] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    simp only [Nat.one_mul]
    exact h i (List.mem_range.mp hi)
  change bandReadsProb dim _ w (FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim
    (Nat.testBit x) (Nat.testBit x)) = 1
  rw [FormalRV.QParamSpec.BasisExpMeasureReadout.bandReadsProb_outerOf dim _ _ _ _
    (fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have := List.mem_range.mp hj
      omega)]
  exact if_pos ⟨hc, rfl⟩

theorem er_outcomes :
    newEM.outcomes = .prCmp (.range .c ((SExpr.var "cb").sub ((SExpr.var "expWire").add emN))
      (((SExpr.var "cb").add emN).sub ((SExpr.var "expWire").add emN))) emE .eq (.lit 1) := rfl

/-- **`gExpAllMeasure`'s authored row, `outcomes` included**, for the leaf's own command. -/
theorem er_semantic (F dim wE xw nM cb : Nat) (c : Ctx)
    (hc : Binds c (erBinds dim wE xw nM cb)) (hrb : c.recBase = xw + nM * wE) :
    underBinders newDefs (F + 3) newEM.binders c (fun cc ↦
      SProp'.holds newDefs (F + 3) cc newEM.requires →
        SemanticAt newEM newDefs (F + 3) cc dim (erCom dim xw cb (nM * wE))) := by
  rw [er_binders]
  intro z hz hreq
  have hd := hc.get "dim" dim
  rw [pow_dim_value newDefs (F + 3) dim c hd] at hz
  have hcz := hc.bind "z" (by simp) (z : ℂ)
  have G := er_geom (F + 3) _ hcz hreq
  have ⟨hpos, hec, hfit⟩ := G
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := hcz.get "dim" dim
  have hpl := erPN_lt (cb := cb) (n := nM * wE) hz hfit
  have hql := erQN_lt (xw := xw) (cb := cb) (n := nM * wE) hz (by omega) hfit
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, fun ρ hρ ↦ ?_⟩
  have hs := (basis_holds_iff newDefs (F + 3) dim _ erP _ hd' (er_P (F + 1) c hc z) _ rfl ρ).mp
    hρ.2.1
  have hout : c_eval (erCom dim xw cb (nM * wE)) ρ =
      word dim (erQN xw cb (nM * wE) z) * (word dim (erQN xw cb (nM * wE) z))ᴴ := by
    rw [valid_allCells hpl hρ.1 hs, er_action G z]
  rw [hout]
  refine ⟨⟨Matrix.posSemidef_self_mul_conjTranspose _, trace_word_outer dim _ hql⟩,
    ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [er_ensures, basis_holds_iff newDefs (F + 3) dim _ erQ _ hd' (er_Q (F + 1) c hc z) _ rfl]
    simpa only [one_smul] using satCells_allCells_smul hql 1
  · rw [er_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · unfold specOutcomes
    rw [er_outcomes]
    simp only [outcomesHolds]
    have hcz' := hcz
    have vn := emN_value (F + 3) _ (hcz'.get "wExp" wE) (hcz'.get "numMults" nM)
    have vrn := evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcz'.get "expWire" xw)) vn
    have vlo := valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcz'.get "cb" cb)) vrn (by omega)
    have vhi := valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (hcz'.get "cb" cb)) vn) vrn (by omega)
    have hw : Band.wires newDefs (F + 3) (c.withVar "z" (z : ℂ))
        (.range .c ((SExpr.var "cb").sub ((SExpr.var "expWire").add emN))
          (((SExpr.var "cb").add emN).sub ((SExpr.var "expWire").add emN))) =
        (List.range (nM * wE)).map (fun j ↦ cb + j) := by
      simp only [Band.wires, valN_toN vlo, valN_toN vhi]
      have hrb' : (c.withVar "z" (z : ℂ)).recBase = xw + nM * wE := hrb
      simp only [hrb', beq_self_eq_true, if_true]
      rw [show cb + nM * wE - (xw + nM * wE) - (cb - (xw + nM * wE)) = nM * wE by omega]
      refine List.map_congr_left (fun j _ ↦ by omega)
    rw [hw, valN_toN (er_E (F + 2) c hc z)]
    rw [bandReadsProb_word cb (nM * wE) _ _ hfit (fun i hi ↦ by
      rw [erQN_bit, if_pos (by omega), testBit_getRegN]
      simp [hi, show cb + i - cb = i by omega])]
    simp [CmpOp.relR, SExpr.evalF]

#verify_clean er_semantic

end GEFullStatePilot
