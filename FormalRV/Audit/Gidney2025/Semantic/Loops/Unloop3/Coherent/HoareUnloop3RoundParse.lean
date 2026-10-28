import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundFacts

/-!
# Round row's parsed assumes and ensures as finite superpositions

This module reads the round row's parsed `assumes` and `ensures` as finite superpositions over the members
`(z, dlog)`: the member labels are `inLab`/`outLab` (`rd_in_basis`, `rd_out_basis`), the `ensures` coefficient
carries `(-1)^(l3PhaseRound + Σ_k saved bits)`, the `assumes` names every wire and the `ensures` leaves
exactly the round's record band unnamed. `rd_fam_vector` and `rd_amp` give the two-index family's vector and
amplitude.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareLookupWriters (clearBand)

/-! ### The two-index family -/

/-- A wire named alike by every term of a sum is named by the sum (the loop-3 footprint
lemma `HoareLoop3A2Footprint.sum_mem_const`, restated here). -/
theorem sum_mem_constR (defs : DefEnv) (F : Nat) (c : Ctx) (name : String)
    (bound : SExpr) (body : Ket) (n q : Nat) (P : Prop)
    (hn : SExpr.evalF defs F c bound = (n : ℂ)) (hpos : 0 < n)
    (hbody : ∀ i < n, q ∈ Ket.wires defs F (c.withVar name (i : ℂ)) body ↔ P) :
    q ∈ Ket.wires defs F c (.sum name bound body) ↔ P := by
  simp only [Ket.wires, valN_toN hn, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hq⟩
    simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact (hbody i hi).mp hq
  · intro hp
    refine ⟨0, ?_, ?_⟩
    · simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, hpos, by simp⟩
    · simpa only [Nat.cast_zero] using (hbody 0 hpos).mpr hp

def S0R (v : String → Nat) : Finset (Nat × Nat) :=
  (Finset.range (2 ^ v "dim")) ×ˢ (Finset.range (2 ^ (v "W3a" * v "w3")))

def ctxR (c : Ctx) (p : Nat × Nat) : Ctx := (c.withVar "z" (p.1 : ℂ)).withVar "dlog" (p.2 : ℂ)

def valsR (w : String → Nat) (p : Nat × Nat) : String → Nat :=
  bindValues (bindValues w "z" p.1) "dlog" p.2

theorem ctxR_values (c : Ctx) (w : String → Nat) (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (p : Nat × Nat) : ∀ s, (ctxR c p).lookupVar s = (valsR w p s : ℂ) :=
  bind_values _ _ (bind_values c w hv _ _) _ _

theorem valsR_ne (w : String → Nat) (p : Nat × Nat) (s : String) (h1 : s ≠ "z")
    (h2 : s ≠ "dlog") : valsR w p s = w s := by
  simp [valsR, bindValues, h1, h2]

theorem rd_fam_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef : SExpr)
    (W : Writer) (hW : isBasisWriter W = true) :
    Ket.toVec l3Defs F c (v "dim") (rdFam coef W) =
      ∑ p ∈ S0R v, SExpr.evalF l3Defs F (ctxR c p) coef •
        f_to_vec (v "dim") (basisOf l3Defs F (ctxR c p) W (fun _ ↦ false)) := by
  rw [rdFam, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [S0R, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have ha : (c.withVar "z" (z : ℂ)).lookupVar "W3a" = (v "W3a" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "W3a"
  have hw3 : (c.withVar "z" (z : ℂ)).lookupVar "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "w3"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "W3a" * v "w3") (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hw3)))]
  apply Finset.sum_congr rfl
  intro d _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hW]
  rfl

theorem rd_fam_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef : SExpr) (W : Writer) (q : Nat) (P : Prop)
    (hw : ∀ p ∈ S0R v, q ∈ Writer.wires l3Defs F (ctxR c p) W ↔ P) :
    q ∈ Ket.wires l3Defs F c (rdFam coef W) ↔ P := by
  unfold rdFam
  apply sum_mem_constR l3Defs F c "z" _ _ (2 ^ v "dim") q P
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))
    (Nat.two_pow_pos _)
  intro z hz
  have ha : (c.withVar "z" (z : ℂ)).lookupVar "W3a" = (v "W3a" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "W3a"
  have hw3 : (c.withVar "z" (z : ℂ)).lookupVar "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "w3"
  apply sum_mem_constR l3Defs F _ "dlog" _ _ (2 ^ (v "W3a" * v "w3")) q P
    (valN_pow _ _ _ _ _ 2 (v "W3a" * v "w3") (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hw3)))
    (Nat.two_pow_pos _)
  intro d hd
  exact hw (z, d) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz, Finset.mem_range.mpr hd⟩)

theorem rd_amp (fl : Nat) (c : Ctx) (w : String → Nat) (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (p : Nat × Nat) :
    SExpr.evalF l3Defs fl (ctxR c p) (.amp "α" rdIdx) =
      c.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2) := by
  have hw := ctxR_values c w hv p
  have vv (s : String) := valN_var l3Defs fl _ s _ (hw s)
  have hi : SExpr.evalF l3Defs fl (ctxR c p) rdIdx =
      ((valsR w p "z" + 2 ^ valsR w p "dim" * valsR w p "dlog" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "z") (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (vv "dim")) (vv "dlog"))
  rw [evalF_amp, hi, toN_natCast]
  simp [valsR, bindValues, ctxR, lookupAmp_withVar]

/-! ### The member labels at the member values -/

section vals
variable (T : Tables) (w : String → Nat) (p : Nat × Nat)

theorem recPosW_vals : recPosW (valsR w p) = recPosW w := by
  funext t
  simp [recPosW, recPosN, cbFN, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN, bandWidth, valsR, bindValues]

theorem inLab_vals : inLab T (valsR w p) = inLab T w := by
  funext z d
  unfold inLab recWires
  rw [recPosW_vals]
  simp [inIn, recNN, RWn, valsR, bindValues, slotA, flag, bandWidth]

theorem outLab_vals : outLab T (valsR w p) = outLab T w := by
  funext z d
  unfold outLab recWires
  rw [recPosW_vals]
  simp [outIn, recNN, RWn, valsR, bindValues, slotA, flag, bandWidth]

end vals

section parse
variable (F : Nat) (c : Ctx) (w : String → Nat) (hv : ∀ s, c.lookupVar s = (w s : ℂ))
  (g : RdGeo w) (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr (w "i"))
  (hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3"))
  (hF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ F)
include hv g hT hp1 hcap hF

theorem vals_facts (p : Nat × Nat) :
    (∀ s, (ctxR c p).lookupVar s = (valsR w p s : ℂ)) ∧ 2 ≤ valsR w p "W3a" ∧
    valsR w p "u2" * (2 * valsR w p "W3b" * bandWidth (valsR w p)) + CWFN (valsR w p) +
      HoareUnloop3RecordSource.fourthWidth (valsR w p) ≤ valsR w p "cb" ∧
    2 ≤ valsR w p "W3a" - 1 - valsR w p "u2" := by
  have hh := g.hl.all
  have ht := g.top_ok
  refine ⟨ctxR_values c w hv p, ?_, ?_, ?_⟩
  · rw [valsR_ne w p "W3a" (by decide) (by decide)]; omega
  · have e1 : CWFN (valsR w p) = CWFN w := by simp [CWFN, lkN, owN, swN, valsR, bindValues]
    have e2 : HoareUnloop3RecordSource.fourthWidth (valsR w p) = HoareUnloop3RecordSource.fourthWidth w := by simp [HoareUnloop3RecordSource.fourthWidth, valsR, bindValues]
    have e3 : bandWidth (valsR w p) = bandWidth w := by simp [bandWidth, valsR, bindValues]
    rw [e1, e2, e3, valsR_ne w p "u2" (by decide) (by decide),
      valsR_ne w p "W3b" (by decide) (by decide), valsR_ne w p "cb" (by decide) (by decide)]
    omega
  · rw [valsR_ne w p "W3a" (by decide) (by decide), valsR_ne w p "u2" (by decide) (by decide)]
    exact hh.2.2.2.2.1

theorem rd_in_basis (p : Nat × Nat) :
    basisOf l3Defs (F + 1) (ctxR c p) rdInW (fun _ ↦ false) = inLab T w p.1 p.2 := by
  obtain ⟨hw, ha, htop, hj⟩ := vals_facts F c w hv g T hT hp1 hcap hF p
  obtain ⟨b0, -, -, bd, br, bb, brec⟩ := rd_bands F (ctxR c p) (valsR w p) hw ha htop
  obtain ⟨-, -, -, -, -, ba, bp, b0r, b1r, b2r, bf, -, bs⟩ :=
    ha_bands (F + 1) (ctxR c p) (valsR w p) hw hj
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl (ctxR c p) s _ (hw s)
  have hold : SExpr.evalF l3Defs (F + 1) (ctxR c p) (oldAppE uInE) =
      ((oldN T (valsR w p "w3") (valsR w p "i") (valsR w p "dlog")
        (valsR w p "W3a" - 2 - valsR w p "u2") : Nat) : ℂ) := by
    have hcap' : T.pr (valsR w p "i") ≤ 2 ^ (valsR w p "W3b" * valsR w p "w3") := by
      simpa [valsR, bindValues] using hcap
    have hp1' : 1 < T.pr (valsR w p "i") := by simpa [valsR, bindValues] using hp1
    apply l3Old_value_ge _ (F + 1) _ _ _ _ _ _ _ _ _ _
      (by rw [valsR_ne w p "W3a" (by decide) (by decide),
        valsR_ne w p "W3b" (by decide) (by decide)]; omega)
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv _ "W3a") (evalF_lit_any _ _ _ 2) ha)
        (vv _ "u2") (by omega)) (vv _ "w3") (vv _ "W3b") (vv _ "i") (vv _ "dlog") T hT hp1'
      hcap'
  rw [← inLab_vals T w p]
  simp only [rdInW, basisOf, evalF_var_any, hw, toN_natCast, b0, bd, br, bb, brec, ba, bp, b0r,
    b1r, b2r, bf, bs, hold, inLab, inIn, clearBand]
  simp [valsR, bindValues]

theorem rd_out_basis (p : Nat × Nat) :
    basisOf l3Defs (F + 1) (ctxR c p) rdOutW (fun _ ↦ false) = outLab T w p.1 p.2 := by
  obtain ⟨hw, ha, htop, hj⟩ := vals_facts F c w hv g T hT hp1 hcap hF p
  obtain ⟨-, bl, bhi, bd, br, -, brec⟩ := rd_bands F (ctxR c p) (valsR w p) hw ha htop
  obtain ⟨-, -, -, -, -, ba, bp, b0r, b1r, b2r, bf, -, bs⟩ :=
    ha_bands (F + 1) (ctxR c p) (valsR w p) hw hj
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl (ctxR c p) s _ (hw s)
  have hold : SExpr.evalF l3Defs (F + 1) (ctxR c p) (oldAppE uOutE) =
      ((oldN T (valsR w p "w3") (valsR w p "i") (valsR w p "dlog")
        (valsR w p "W3a" - 3 - valsR w p "u2") : Nat) : ℂ) := by
    have hcap' : T.pr (valsR w p "i") ≤ 2 ^ (valsR w p "W3b" * valsR w p "w3") := by
      simpa [valsR, bindValues] using hcap
    have hp1' : 1 < T.pr (valsR w p "i") := by simpa [valsR, bindValues] using hp1
    apply l3Old_value_ge _ (F + 1) _ _ _ _ _ _ _ _ _ _
      (by rw [valsR_ne w p "W3a" (by decide) (by decide),
        valsR_ne w p "W3b" (by decide) (by decide)]; omega)
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv _ "W3a") (evalF_lit_any _ _ _ 3)
        (by omega)) (vv _ "u2") (by omega)) (vv _ "w3") (vv _ "W3b") (vv _ "i") (vv _ "dlog")
      T hT hp1' hcap'
  have hz := valN_shr l3Defs (F + 1) (ctxR c p) (.var "z") ((SExpr.var "cb").add bw2E) _ _
    (vv _ "z") (evalF_add_nat _ _ _ _ _ _ _ (vv _ "cb") (bw2E_value _ _ _ hw))
  rw [← outLab_vals T w p]
  simp only [rdOutW, basisOf, evalF_var_any, hw, toN_natCast, bl, bhi, bd, br, brec, ba, bp, b0r,
    b1r, b2r, bf, bs, hold, valN_toN hz, Nat.shiftRight_eq_div_pow, outLab, outIn, clearBand]
  simp [valsR, bindValues]

end parse

#verify_clean rd_fam_vector
#verify_clean rd_fam_mem
#verify_clean rd_amp
#verify_clean inLab_vals
#verify_clean rd_in_basis
#verify_clean rd_out_basis

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
