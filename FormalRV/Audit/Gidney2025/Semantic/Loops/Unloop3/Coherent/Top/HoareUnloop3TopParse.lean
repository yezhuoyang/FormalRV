import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Top.HoareUnloop3TopLabels

/-!
# Top row's parsed assumes and ensures as finite superpositions

This module reads the top row's parsed `assumes` and `ensures` as finite superpositions over the members
`(z, dlog)`: the labels are `tpIn`/`tpOut` (`tp_in_vector`, `tp_out_vector`), the `assumes` residue is
`pyLoop3 = l3Old(W3a-2)` (`py_value`), the `ensures` coefficient carries the rounds' sign; the `assumes` names
every wire (`tp_in_rest`) and the `ensures` leaves the top's record region unnamed (`tp_out_region`).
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
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareLoop3Values (lookup3c_app_value)
open HoareLoop3Outer (outer_app_value)
open HoareUnloop3StepCells (bandWidth relW addrBand carryBand flagBand rail0Band rail1Band)
open HoareUnloop3StepLowering (flag)
open HoareLoop4LawNumeric (bind_values)
open HoareLookupWriters (clearBand)
open HoareUnloop3RoundsCells (withU2)

/-! ### The top's values -/

section vals
variable (fl : Nat) (ck : Ctx) (v : String → Nat) (hw : ∀ s, ck.lookupVar s = (v s : ℂ))
include hw

theorem relE_value :
    SExpr.evalF l3Defs fl ck HoareUnloop3StepCells.relE = ((2 * relW v : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (v s) (hw s)
  have h1 : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  exact evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (valN_sub _ _ _ _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3")) (vv "w3") h1.le)
    (evalF_lit_any _ _ _ 1) (by omega))

theorem topEndE_value (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb") :
    SExpr.evalF l3Defs fl ck topEndE = ((v "cb" + topW v : Nat) : ℂ) := by
  have e : v "cb" + topW v = v "cb" + allW v + 2 * v "ell" + 2 + 2 * relW v := by
    unfold topW; ring
  rw [e]
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "cb")) (allE_value ck v hw ha htop0 fl))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (valN_var _ _ _ _ _ (hw "ell"))))
    (evalF_lit_any _ _ _ 2)) (relE_value fl ck v hw)

end vals

/-- `pyLoop3(w3, W3a, W3b, i, dlog)` at the `l3Defs` table is the forward residue after
`W3a-2` rounds. -/
theorem py_value (G : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ha : 2 ≤ v "W3a") (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr (v "i"))
    (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3"))
    (hG : 2 * (v "W3a" - 2) + v "W3b" + 10 ≤ G) :
    SExpr.evalF l3Defs G c pyE =
      ((oldN T (v "w3") (v "i") (v "dlog") (v "W3a" - 2) : Nat) : ℂ) := by
  obtain ⟨H, hH⟩ : ∃ H, G = (H + 2 * (v "W3a" - 2) + v "W3b" + 9) + 1 :=
    ⟨G - (2 * (v "W3a" - 2) + v "W3b" + 10), by omega⟩
  have vv (s : String) := valN_var l3Defs (H + 2 * (v "W3a" - 2) + v "W3b" + 9) c s (v s) (hv s)
  rw [hH, pyE, evalF_app_any l3Defs (H + 2 * (v "W3a" - 2) + v "W3b" + 9) c "pyLoop3" "pyLoop3"
    _ _ pyLoop3_body]
  simp only [List.map_cons, List.map_nil, vv "w3", vv "W3a", vv "W3b", vv "i", vv "dlog"]
  let cc : Ctx := { c with vars := [("wW", (v "w3" : ℂ)), ("WA", (v "W3a" : ℂ)),
    ("WB", (v "W3b" : ℂ)), ("i", (v "i" : ℂ)), ("dlog", (v "dlog" : ℂ))] ++ c.vars }
  change SExpr.evalF l3Defs (H + 2 * (v "W3a" - 2) + v "W3b" + 9) cc _ = _
  rw [evalF_l3n _ _ _ (by simp [SExpr.appsOf, l3Names])]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (v "w3" : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vA (f : Nat) : SExpr.evalF gDefs f cc (.var "WA") = (v "W3a" : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vb (f : Nat) : SExpr.evalF gDefs f cc (.var "WB") = (v "W3b" : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (v "i" : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vd (f : Nat) : SExpr.evalF gDefs f cc (.var "dlog") = (v "dlog" : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vU (f : Nat) : SExpr.evalF gDefs f cc ((SExpr.var "WA").sub (.lit 2)) =
      ((v "W3a" - 2 : Nat) : ℂ) := valN_sub _ _ _ _ _ _ _ (vA f) (evalF_lit_any _ _ _ 2) ha
  have vlo (f : Nat) : SExpr.evalF gDefs f cc
      ((SExpr.var "dlog").mod ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))) =
      ((v "dlog" % 2 ^ (2 * v "w3") : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ _ (vd f)
      (valN_pow _ _ _ _ _ 2 (2 * v "w3") (evalF_lit_any _ _ _ _)
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vw f))) (Nat.two_pow_pos _)
  have hinit := lookup3c_app_value (H + 2 * (v "W3a" - 2) + v "W3b" + 4) cc _ _ (v "i")
    (v "dlog" % 2 ^ (2 * v "w3")) (vi _) (vlo _) T hT hp1
  have hout := outer_app_value (v "W3a" - 2) (H + 3) cc ((SExpr.var "WA").sub (.lit 2))
    (.var "wW") (.var "WB") (.var "i") (.var "dlog") (.app "lookup3cVal" [.var "i",
      (SExpr.var "dlog").mod ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))])
    (v "w3") (v "W3b") (v "i") (v "dlog") T hT hp1 (vU _) (vw _) (vb _) (vi _) (vd _) (by
      rw [show H + 3 + 2 * (v "W3a" - 2) + v "W3b" + 5 =
        H + 2 * (v "W3a" - 2) + v "W3b" + 4 + 4 by omega]
      exact hinit) hcap
  rw [show H + 3 + 2 * (v "W3a" - 2) + v "W3b" + 6 = H + 2 * (v "W3a" - 2) + v "W3b" + 9 by
    omega] at hout
  exact hout

/-! ### The top's two further bands -/

section bands
variable (F : Nat) (ck : Ctx) (v : String → Nat) (hw : ∀ s, ck.lookupVar s = (v s : ℂ))
  (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
include hw ha htop0

theorem tp_bands :
    topBand.wires l3Defs (F + 1) ck = strideWires (v "cb") 1 (topW v) ∧
    (Band.range .q topEndE (.var "dim")).wires l3Defs (F + 1) ck =
      strideWires (v "cb" + topW v) 1 (v "dim" - (v "cb" + topW v)) := by
  have hE := topEndE_value (F + 1) ck v hw ha htop0
  refine ⟨?_, wires_range_q l3Defs (F + 1) ck _ _ _ _ hE (valN_var _ _ _ _ _ (hw "dim"))⟩
  have := wires_range_q l3Defs (F + 1) ck _ _ _ _ (valN_var _ _ _ _ _ (hw "cb")) hE
  rw [show v "cb" + topW v - v "cb" = topW v by omega] at this
  exact this

end bands

/-! ### The labels at the member values -/

section tvals
variable (T : Tables) (v : String → Nat) (p : Nat × Nat)

theorem tpIn_vals : tpIn T (valsR v p) = tpIn T v := by
  funext z d
  unfold tpIn
  rw [recWires0_vals]
  simp [tpInIn, RWn, valsR, Symbolic.Env.update, slotA, flag, bandWidth, allW, topW, relW]

theorem tpOut_vals : tpOut T (valsR v p) = tpOut T v := by
  funext z d
  unfold tpOut
  rw [recWires0_vals]
  simp [tpOutIn, RWn, valsR, Symbolic.Env.update, slotA, flag, bandWidth, allW, topW, relW]

end tvals

/-! ### The parsed kets -/

section parse
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
  (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr (v "i"))
  (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3"))
  (hF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ F)
include hv ha htop0 hT hp1 hcap hF

theorem tp_in_basis (p : Nat × Nat) :
    basisOf l3Defs (F + 1) (ctxR c p) tpInW (fun _ ↦ false) = tpIn T v p.1 p.2 := by
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨b0, -, -, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  obtain ⟨bt, -⟩ := tp_bands F (ctxR c p) (valsR v p) hw ha' ht'
  have hcap' : T.pr (valsR v p "i") ≤ 2 ^ (valsR v p "W3b" * valsR v p "w3") := by
    simpa [valsR, Symbolic.Env.update] using! hcap
  have hp1' : 1 < T.pr (valsR v p "i") := by simpa [valsR, Symbolic.Env.update] using! hp1
  have hpy := py_value (F + 1) (ctxR c p) (valsR v p) hw ha' T hT hp1' hcap'
    (by rw [valsR_ne v p "W3a" (by decide) (by decide),
      valsR_ne v p "W3b" (by decide) (by decide)]; omega)
  rw [← tpIn_vals T v p]
  simp only [tpInW, basisOf, evalF_var_any, hw, toN_natCast, b0, bd, br, bt, brec, ba, bp, b0r,
    b1r, b2r, bf, bs, hpy, tpIn, tpInIn, clearBand]
  simp [valsR, Symbolic.Env.update]

theorem tp_out_basis (p : Nat × Nat) :
    basisOf l3Defs (F + 1) (ctxR c p) tpOutW (fun _ ↦ false) = tpOut T v p.1 p.2 := by
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨-, bl, -, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  obtain ⟨-, bhi⟩ := tp_bands F (ctxR c p) (valsR v p) hw ha' ht'
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl (ctxR c p) s _ (hw s)
  have hz := valN_shr l3Defs (F + 1) (ctxR c p) (.var "z") topEndE _ _
    (vv _ "z") (topEndE_value _ _ _ hw ha' ht')
  rw [← tpOut_vals T v p]
  simp only [tpOutW, basisOf, evalF_var_any, hw, toN_natCast, bl, bhi, bd, br, brec, ba, bp, b0r,
    b1r, b2r, bf, bs, valN_toN hz, Nat.shiftRight_eq_div_pow, tpOut, tpOutIn, clearBand]
  simp [valsR, Symbolic.Env.update]

theorem tp_in_vector :
    Ket.toVec l3Defs (F + 1) c (v "dim") tpInKet = ∑ p ∈ S0R v,
      c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) • f_to_vec (v "dim") (tpIn T v p.1 p.2) := by
  rw [tpInKet, rd_fam_vector _ c v hv _ _ rfl]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [rd_amp _ c v hv p, tp_in_basis F c v hv ha htop0 T hT hp1 hcap hF p]

theorem tp_out_vector :
    Ket.toVec l3Defs (F + 1) c (v "dim") tpOutKet = ∑ p ∈ S0R v,
      (c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) * sgnS T v p.2) •
        f_to_vec (v "dim") (tpOut T v p.1 p.2) := by
  rw [tpOutKet, rd_fam_vector _ c v hv _ _ rfl]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [evalF_mul_any, rd_amp _ c v hv p, rs_sign_value F c v hv ha htop0 T hT hp1 hcap hF p,
    tp_out_basis F c v hv ha htop0 T hT hp1 hcap hF p]

theorem tp_in_rest : restWires (v "dim") (Ket.wires l3Defs (F + 1) c tpInKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [tpInKet, rd_fam_mem (F + 1) c v hv _ tpInW q True (fun p _ ↦ ?_)]
  · trivial
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨b0, -⟩ := rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  simp only [tpInW, Writer.wires, List.mem_append, iff_true]
  iterate 11 left
  rw [b0, mem_stride1, valsR_ne v p "dim" (by decide) (by decide)]
  omega

/-- The top's record region is left unnamed by the `ensures`. -/
theorem tp_out_region (tanf tb : Nat → Nat) (N : TopNum T v tanf tb) (q : Nat) (hlo : v "cb" ≤ q)
    (hhi : q < v "cb" + topW v) :
    q ∈ restWires (v "dim") (Ket.wires l3Defs (F + 1) c tpOutKet) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    top_all v tanf tb N
  unfold restWires
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp only [decide_eq_true_eq]
  rw [tpOutKet, rd_fam_mem (F + 1) c v hv _ tpOutW q False (fun p _ ↦ ?_)]
  · exact id
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨-, bl, -, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  obtain ⟨-, bhi⟩ := tp_bands F (ctxR c p) (valsR v p) hw ha' ht'
  have e (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") := valsR_ne v p s h1 h2
  have eRW : RWn (valsR v p) = RWn v := by simp [RWn, valsR, Symbolic.Env.update]
  have eTW : topW (valsR v p) = topW v := by
    simp [topW, allW, relW, bandWidth, valsR, Symbolic.Env.update]
  have eFl : flag (valsR v p) = flag v := by simp [flag, valsR, Symbolic.Env.update]
  have eSl : slotA (valsR v p) = slotA v := by simp [slotA, valsR, Symbolic.Env.update]
  simp only [tpOutW, Writer.wires, List.mem_append, bl, bhi, bd, br, brec, ba, bp, b0r, b1r, b2r,
    bf, bs, eRW, eTW, eFl, eSl, recWires0_vals, e "cb" (by decide) (by decide),
    e "dim" (by decide) (by decide), e "W3b" (by decide) (by decide),
    e "dlogBase" (by decide) (by decide), e "W3a" (by decide) (by decide),
    e "w3" (by decide) (by decide), e "resBase" (by decide) (by decide),
    e "addrBase" (by decide) (by decide), e "ppBase" (by decide) (by decide),
    e "helpBase" (by decide) (by decide), e "ell" (by decide) (by decide),
    mem_stride1, mem_strideWires, List.mem_singleton, iff_false]
  rintro (((((((((((h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) | ⟨i, hi, h⟩) |
    ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) | h)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    have := top_rec_where v tanf tb N t (List.mem_range.mp ht)
    omega

end parse

#verify_clean py_value
#verify_clean tp_in_basis
#verify_clean tp_out_basis
#verify_clean tp_in_vector
#verify_clean tp_out_vector
#verify_clean tp_in_rest
#verify_clean tp_out_region

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
