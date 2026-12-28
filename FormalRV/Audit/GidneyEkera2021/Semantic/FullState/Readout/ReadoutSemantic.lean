import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ExpMeasureSemantic

/-!
# The whole row of `readout` with its records and outcomes

This module proves the authored row of `readout`, records and `outcomes` included, for the leaf's
own command (`ro_semantic`). At each word the row's input is that word alone, so the leaf's output
is the post word: the records hold the active register's word and read it with probability `1`
(`ro_ensures_eq`, `ro_outcomes`). The record band is read from the row's record base and the
gadget's declared width.
-/

set_option autoImplicit false

/-! ## `readout`'s whole row: `ensures` (records included) and `outcomes` on valid inputs

At each word the row's input is that word alone, so the leaf's output is the post word: the
records hold the active register's word, and read it with probability `1`. The record band is
read from the row's record base, the gadget's declared width `wBase + regWidth`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisReadout (roChain)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

def roCBandE : Band :=
  .range .c ((SExpr.var "cb").sub ((SExpr.var "wBase").add roRW))
    (((SExpr.var "cb").add roRW).sub ((SExpr.var "wBase").add roRW))

theorem ro_ensures_eq : newRO.ensures = some { ket := basisKet roQ, creg := [(roCBandE, roU)] } :=
  rfl
theorem ro_outcomes : newRO.outcomes = .prCmp roCBandE roU .eq (.lit 1) := rfl

theorem ro_cwires (F : Nat) (c : Ctx) {dim bits g L pb wb nM cb : Nat}
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (hrb : c.recBase = wb + roWS bits g L)
    (G : ROGeomS dim bits g L pb wb cb) :
    roCBandE.wires newDefs (F + 5) c = strideWires cb 1 (roWS bits g L) := by
  have ⟨_, _, hwc, _⟩ := G
  have vw := roRW_value (F + 2) c hc
  have vwb := evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "wBase" wb)) vw
  have vlo := valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "cb" cb)) vwb (by omega)
  have vhi := valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hc.get "cb" cb)) vw) vwb (by omega)
  simp only [roCBandE, Band.wires, valN_toN vlo, valN_toN vhi, hrb, beq_self_eq_true, ite_true]
  rw [strideWires_one_eq,
    show cb + roWS bits g L - (wb + roWS bits g L) - (cb - (wb + roWS bits g L)) = roWS bits g L
      by omega]
  exact List.map_congr_left (fun j _ ↦ by omega)

/-- **`readout`'s authored row, records and `outcomes` included**, for the leaf's own
command. -/
theorem ro_semantic (F dim bits g L pb wb nM cb : Nat) (c : Ctx)
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (hrb : c.recBase = wb + roWS bits g L) :
    underBinders newDefs (F + 5) newRO.binders c (fun cc ↦
      SProp'.holds newDefs (F + 5) cc newRO.requires →
        SemanticAt newRO newDefs (F + 5) cc dim
          (roChain dim (roA pb wb nM) cb (roWS bits g L))) := by
  rw [ro_binders]
  intro z hz hreq
  have hd := hc.get "dim" dim
  rw [pow_dim_value newDefs (F + 5) dim c hd] at hz
  have hcz := hc.bind "z" (by simp) (z : ℂ)
  have G := ro_geom (F + 2) _ hcz hreq
  have ⟨_, hpw, hwc, hfit⟩ := G
  have hA := roA_le (nM := nM) (show pb ≤ wb by omega)
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := hcz.get "dim" dim
  have hpl := roPN_lt (cb := cb) (n := roWS bits g L) hz hfit
  have hql := roQN_lt (ab := roA pb wb nM) (cb := cb) (n := roWS bits g L) hz hfit
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, fun ρ hρ ↦ ?_⟩
  have hs := (basis_holds_iff newDefs (F + 5) dim _ roP _ hd' (ro_P F c hc z) _ rfl ρ).mp
    hρ.2.1
  have hout : c_eval (roChain dim (roA pb wb nM) cb (roWS bits g L)) ρ =
      word dim (roQN (roA pb wb nM) cb (roWS bits g L) z) *
        (word dim (roQN (roA pb wb nM) cb (roWS bits g L) z))ᴴ := by
    rw [valid_allCells hpl hρ.1 hs, ro_actionN G z]
  rw [hout]
  have hrb' : (c.withVar "z" (z : ℂ)).recBase = wb + roWS bits g L := hrb
  have hwires := ro_cwires F _ hcz hrb' G
  have hval : toN (SExpr.evalF newDefs (F + 5) (c.withVar "z" (z : ℂ)) roU) =
      getRegN z (roA pb wb nM) (roWS bits g L) :=
    valN_toN (getReg_value newDefs new_getReg_lookup (F + 4) _ _ _ _ z _ _
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (roAB_value _ _ hcz (by omega))
      (roRW_value (F + 1) _ hcz))
  have hbits : ∀ i, i < roWS bits g L →
      (roQN (roA pb wb nM) cb (roWS bits g L) z).testBit (cb + i) =
        (getRegN z (roA pb wb nM) (roWS bits g L)).testBit i := fun i hi ↦ by
    unfold roQN
    rw [testBit_setRegN_in (by omega) (by omega), show cb + i - cb = i by omega]
  refine ⟨⟨Matrix.posSemidef_self_mul_conjTranspose _, trace_word_outer dim _ hql⟩,
    ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [ro_ensures_eq, basis_holds_iff newDefs (F + 5) dim _ roQ _ hd' (ro_Q F c hc (by omega) z)
      _ rfl]
    simpa only [one_smul] using satCells_allCells_smul hql 1
  · rw [ro_ensures_eq]
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    dsimp only
    rw [hwires, hval]
    have hproj := bandProj_stride_mul_f_to_vec (EW := cb) (n := roWS bits g L) (dim := dim)
      (by omega) (getRegN z (roA pb wb nM) (roWS bits g L)) (getRegN_lt _ _ _)
      (Nat.testBit (roQN (roA pb wb nM) cb (roWS bits g L) z))
    have hew : ewWord cb (roWS bits g L) (Nat.testBit (roQN (roA pb wb nM) cb (roWS bits g L) z)) =
        getRegN z (roA pb wb nM) (roWS bits g L) := by
      apply Nat.eq_of_testBit_eq
      intro i
      unfold ewWord
      by_cases hi : i < roWS bits g L
      · rw [testBit_bitWord _ _ i hi, hbits i hi]
      · have hp : 2 ^ roWS bits g L ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitWord_lt _ _) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (getRegN_lt _ _ _) hp)]
    rw [ite_eq_left hew, one_smul] at hproj
    show bandProj dim (strideWires cb 1 (roWS bits g L)) _ * (word dim _ * (word dim _)ᴴ) = _
    rw [← Matrix.mul_assoc]
    exact congrArg (· * (word dim _)ᴴ) hproj
  · unfold specOutcomes
    rw [ro_outcomes]
    simp only [outcomesHolds]
    rw [hwires, hval, strideWires_one_eq, bandReadsProb_word cb (roWS bits g L) _ _ hfit hbits]
    simp [CmpOp.relR, SExpr.evalF]

#verify_clean ro_semantic

end FormalRV.Audit.GidneyEkera2021.FullState
