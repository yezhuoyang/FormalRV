import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.FoldColumns

/-!
# Runway resource columns: inserting the runways and preparing a runway register

This module proves the resource columns of `geInsertRunway`, `geInsertRunways` and `gePrepareRunways`
(`geInsertRunway_R_count_parsed_holds`, `geInsertRunways_R_count_parsed_holds`,
`gePrepareRunways_R_count_parsed_holds`). `geInsertRunway` shifts the upper pieces, puts the fresh runway in
superposition and subtracts it (`insCost`); `geInsertRunways` repeats it for each runway, the shifted width
shrinking with the runway's index (`insAllCost`); and `gePrepareRunways` is the existing coset preparation
at width `bits + cm` followed by it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource columns: inserting the runways and preparing a runway register

`geInsertRunway` shifts the upper pieces, puts the fresh runway in superposition and subtracts it;
`geInsertRunways` repeats it for each runway (the shifted width shrinks with the runway's index);
`gePrepareRunways` is the existing coset preparation at width `bits + cm` followed by it. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq popcN)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (hadamardsCost cosetPrepLowCost
  mulFromLowCliffN)
open GEWordContract

qparmspec_def rsIns from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geInsertRunway"
qparmspec_def rsInsAll from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geInsertRunways"
qparmspec_def rsPrep from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gePrepareRunways"

/-! ### `geInsertRunway` -/

abbrev insN (B C G Pp : GExpr) : GExpr := .add (.mul (.sub (.sub (pcE B G) Pp) (.lit 1)) G) C
abbrev insBase (C G Pp RB : GExpr) : GExpr := .add (.add RB (.mul Pp (.add G C))) G

abbrev insBody (B C G Pp RB AB : GExpr) : Circ :=
  Circ.seq (Circ.call "geShiftUp" [insN B C G Pp, C, insBase C G Pp RB] (MapExpr.gen (.var "#i")))
    (Circ.seq (Circ.call "hadamards" [insBase C G Pp RB, C] (MapExpr.gen (.var "#i")))
      (Circ.call "geSubRunway" [insN B C G Pp, C, insBase C G Pp RB,
        .add RB (.mul (.add Pp (.lit 1)) (.add G C)), AB] (MapExpr.gen (.var "#i"))))

theorem geInsertRunway_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geInsertRunway" = some d
      ∧ d.params = ["bits", "cm", "gSep", "p", "regBase", "addBase"]
      ∧ d.body = insBody (.var "bits") (.var "cm") (.var "gSep") (.var "p") (.var "regBase")
          (.var "addBase") :=
  ⟨_, rfl, rfl, rfl⟩

/-- one runway: the shift, `cm` Hadamards and the subtraction, over `n` shifted wires -/
def insCost (n cm : Nat) : Cost := { t := 14 * n, toff := 2 * n, cliff := 9 * n + 3 * cm }

/-- the shifted width of runway `p` -/
abbrev rsInsW (bits cm G p : Nat) : Nat := ((bits + G - 1) / G - p - 1) * G + cm

theorem geInsertRunway_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE cE gE pE rE aE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt ResourceProof.geGadgets aenv (f + 16) eenv
        (Circ.call "geInsertRunway" [bE, cE, gE, pE, rE, aE] m)).costN? 0 lenv aenv
      = some (insCost (rsInsW (bE.eval eenv aenv) (cE.eval eenv aenv) (gE.eval eenv aenv)
          (pE.eval eenv aenv)) (cE.eval eenv aenv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := geInsertRunway_defines
  have hsub : d.body.substE (d.params.zip
      ([bE, cE, gE, pE, rE, aE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = insBody (.lit (bE.eval eenv aenv)) (.lit (cE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
          (.lit (pE.eval eenv aenv)) (.lit (rE.eval eenv aenv)) (.lit (aE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt ResourceProof.geGadgets aenv (f + 15 + 1) eenv
    (Circ.call "geInsertRunway" [bE, cE, gE, pE, rE, aE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + 15) eenv hfind [bE, cE, gE,
      pE, rE, aE]
      hm, hsub, show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq]
  set b := bE.eval eenv aenv
  set cmv := cE.eval eenv aenv
  set g := gE.eval eenv aenv
  set pv := pE.eval eenv aenv
  refine Eq.trans (cost_seq
    (geShiftUp_elab_cost eenv lenv (f + 6) _ _ _ (MapExpr.gen (.var "#i")) rfl (rsInsW b cmv g pv)
      (by simp [nexpr_eval, rsInsW, b, cmv, g, pv]))
    (cost_seq (ResourceProof.hadamards_elab_cost eenv lenv (f + 10) _ _ (MapExpr.gen (.var "#i"))
        rfl cmv
      (by simp [nexpr_eval, cmv]))
      (geSubRunway_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (rsInsW b cmv g pv) cmv (by simp [nexpr_eval, rsInsW, b, cmv, g, pv])
        (by simp [nexpr_eval, cmv])))) ?_
  simp only [Option.some_inj, insCost, shiftCost, hadamardsCost, subRwCost, cost_add_eq,
    Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! ### `geInsertRunways` -/

theorem geInsertRunways_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geInsertRunways" = some d
      ∧ d.params = ["bits", "cm", "gSep", "regBase", "addBase"]
      ∧ d.body = Circ.forRange "p" (.lit 0) (.sub (pcE (.var "bits") (.var "gSep")) (.lit 1))
          (Circ.call "geInsertRunway" [.var "bits", .var "cm", .var "gSep", .var "p",
            .var "regBase", .var "addBase"] (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- all `P − 1` runways -/
def insAllCost (bits cm G : Nat) : Cost :=
  { t := ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), 14 * rsInsW bits cm G k,
    toff := ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), 2 * rsInsW bits cm G k,
    cliff := ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), (9 * rsInsW bits cm G k + 3 * cm) }

theorem geInsertRunways_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE cE gE rE aE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt ResourceProof.geGadgets aenv (f + 18) eenv
        (Circ.call "geInsertRunways" [bE, cE, gE, rE, aE] m)).costN? 0 lenv aenv
      = some (insAllCost (bE.eval eenv aenv) (cE.eval eenv aenv) (gE.eval eenv aenv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := geInsertRunways_defines
  have hsub : d.body.substE (d.params.zip
      ([bE, cE, gE, rE, aE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (.sub (pcE (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))) (.lit 1))
          (Circ.call "geInsertRunway" [.lit (bE.eval eenv aenv), .lit (cE.eval eenv aenv),
            .lit (gE.eval eenv aenv), .var "p", .lit (rE.eval eenv aenv),
            .lit (aE.eval eenv aenv)] (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := ResourceProof.geGadgets) (aenv := aenv) eenv lenv (f + 16) hfind [bE, cE, gE, rE,
        aE] hm rfl hsub
    (fun k ↦ insCost (rsInsW (bE.eval eenv aenv) (cE.eval eenv aenv) (gE.eval eenv aenv) k)
      (cE.eval eenv aenv))
    (fun k ↦ by
      have h := geInsertRunway_elab_cost (("p", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv f
        (.lit (bE.eval eenv aenv)) (.lit (cE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
        (.var "p") (.lit (rE.eval eenv aenv)) (.lit (aE.eval eenv aenv))
        (MapExpr.gen (.var "#i")) rfl (aenv := aenv)
      simpa [nexpr_eval] using h)) ?_
  simp only [nexpr_eval, Option.some_inj, insAllCost, insCost, Cost.mk.injEq, Finset.sum_const_zero]
  and_intros <;> first | trivial | rfl | simp

/-! ### The insertion defines, evaluated -/

def insTBody : SExpr :=
  .sum "p" (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1))
    (.app "toffRelocAdder" [.add (.mul (.sub (.sub (.app "pieceCount" [.var "bits", .var "gSep"])
      (.var "p")) (.lit 1)) (.var "gSep")) (.var "cm")])

def insCBody : SExpr :=
  .sum "p" (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1))
    (.add (.mul (.lit 9) (.add (.mul (.sub (.sub (.app "pieceCount" [.var "bits", .var "gSep"])
      (.var "p")) (.lit 1)) (.var "gSep")) (.var "cm"))) (.mul (.lit 3) (.var "cm")))

theorem res_toffIns_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "toffInsertRunways") =
    some ("toffInsertRunways", { params := ["bits", "cm", "gSep"], body := insTBody }) := rfl

theorem res_cliffIns_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "cliffInsertRunways") =
    some ("cliffInsertRunways", { params := ["bits", "cm", "gSep"], body := insCBody }) := rfl

/-- the shifted width inside the insertion sums -/
theorem insW_value (F : Nat) (c : Ctx) (bits cm G k : Nat) (hG : 0 < G) (hb : 0 < bits)
    (hk : k < (bits + G - 1) / G - 1)
    (hB : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "bits") = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "cm") = ((cm : ℕ) : ℂ))
    (hGv : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "gSep") = ((G : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "p") = ((k : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 2) c (.add (.mul (.sub (.sub (.app "pieceCount"
      [.var "bits", .var "gSep"]) (.var "p")) (.lit 1)) (.var "gSep")) (.var "cm")) =
      ((rsInsW bits cm G k : ℕ) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (res_pc_value F c bits G hG hB hGv) (hP _) (by omega))
    (evalF_lit_any _ _ _ _) (by omega)) (hGv _)) (hC _)

/-- the context of a define's body, with the three insertion parameters -/
theorem insCtx_vars (c : Ctx) (bits cm G : Nat) :
    let c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) ::
      ("gSep", ((G : ℕ) : ℂ)) :: c.vars }
    (∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ)) ∧
      (∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ)) ∧
      (∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "gSep") = ((G : ℕ) : ℂ)) := by
  intro c1
  refine ⟨fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩ <;> rw [evalF_var_any] <;> simp [c1, Ctx.lookupVar]

theorem withVar_p (c : Ctx) (k : Nat) (s : String) (hs : s ≠ "p") (x : Nat)
    (h : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ)) :
    ∀ f, SExpr.evalF ResourceProof.geDefs f (c.withVar "p" ((k : ℕ) : ℂ)) (.var s) = ((x : ℕ) :
        ℂ) := by
  intro f
  have := h f
  rw [evalF_var_any] at this ⊢
  rw [lookupVar_withVar_ne' _ "p" s _ (fun h ↦ hs h.symm)]
  exact this

theorem toffIns_value (F : Nat) (c : Ctx) (Bs Cs Gs : SExpr) (bits cm G : Nat) (hG : 0 < G)
    (hb : 0 < bits) (hB : SExpr.evalF ResourceProof.geDefs (F + 3) c Bs = ((bits : ℕ) : ℂ))
    (hC : SExpr.evalF ResourceProof.geDefs (F + 3) c Cs = ((cm : ℕ) : ℂ))
    (hGv : SExpr.evalF ResourceProof.geDefs (F + 3) c Gs = ((G : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 4) c (.app "toffInsertRunways" [Bs, Cs, Gs]) =
      ((∑ k ∈ Finset.range ((bits + G - 1) / G - 1), 2 * rsInsW bits cm G k : ℕ) : ℂ) := by
  rw [evalF_app_any ResourceProof.geDefs (F + 3) c _ _ _ _ res_toffIns_lookup]
  simp only [List.map_cons, List.map_nil, hB, hC, hGv, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  obtain ⟨lb, lc, lg⟩ := insCtx_vars c bits cm G
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) ::
    ("gSep", ((G : ℕ) : ℂ)) :: c.vars } with hc1
  unfold insTBody
  rw [valN_sum _ _ _ "p" _ _ ((bits + G - 1) / G - 1) (fun k ↦ 2 * rsInsW bits cm G k)
    (valN_sub _ _ _ _ _ _ _ (res_pc_value (F + 1) _ bits G hG lb lg) (evalF_lit_any _ _ _ _)
      (Nat.div_pos (by omega) hG)) ?_, foldl_range_add_eq_sum]
  intro k hk
  have hp : ∀ f, SExpr.evalF ResourceProof.geDefs f (c1.withVar "p" ((k : ℕ) : ℂ)) (.var "p") =
      ((k : ℕ) : ℂ) := fun f ↦ by rw [evalF_var_any]; simp [Ctx.withVar, Ctx.lookupVar]
  exact app_lin_value "toffRelocAdder" 2 FormalRV.Audit.GidneyEkera2021.ResourceProof.toffRelocAdder_lookup (F + 2) _ _ _
    (insW_value F _ bits cm G k hG hb hk (withVar_p _ k _ (by decide) _ lb)
      (withVar_p _ k _ (by decide) _ lc) (withVar_p _ k _ (by decide) _ lg) (hp))

theorem cliffIns_value (F : Nat) (c : Ctx) (Bs Cs Gs : SExpr) (bits cm G : Nat) (hG : 0 < G)
    (hb : 0 < bits) (hB : SExpr.evalF ResourceProof.geDefs (F + 3) c Bs = ((bits : ℕ) : ℂ))
    (hC : SExpr.evalF ResourceProof.geDefs (F + 3) c Cs = ((cm : ℕ) : ℂ))
    (hGv : SExpr.evalF ResourceProof.geDefs (F + 3) c Gs = ((G : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 4) c (.app "cliffInsertRunways" [Bs, Cs, Gs]) =
      ((∑ k ∈ Finset.range ((bits + G - 1) / G - 1), (9 * rsInsW bits cm G k + 3 * cm) : ℕ) : ℂ) :=
          by
  rw [evalF_app_any ResourceProof.geDefs (F + 3) c _ _ _ _ res_cliffIns_lookup]
  simp only [List.map_cons, List.map_nil, hB, hC, hGv, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  obtain ⟨lb, lc, lg⟩ := insCtx_vars c bits cm G
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) ::
    ("gSep", ((G : ℕ) : ℂ)) :: c.vars } with hc1
  unfold insCBody
  rw [valN_sum _ _ _ "p" _ _ ((bits + G - 1) / G - 1) (fun k ↦ 9 * rsInsW bits cm G k + 3 * cm)
    (valN_sub _ _ _ _ _ _ _ (res_pc_value (F + 1) _ bits G hG lb lg) (evalF_lit_any _ _ _ _)
      (Nat.div_pos (by omega) hG)) ?_, foldl_range_add_eq_sum]
  intro k hk
  have hp : ∀ f, SExpr.evalF ResourceProof.geDefs f (c1.withVar "p" ((k : ℕ) : ℂ)) (.var "p") =
      ((k : ℕ) : ℂ) := fun f ↦ by rw [evalF_var_any]; simp [Ctx.withVar, Ctx.lookupVar]
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 9)
    (insW_value (F + 1) _ bits cm G k hG hb hk (withVar_p _ k _ (by decide) _ lb)
      (withVar_p _ k _ (by decide) _ lc) (withVar_p _ k _ (by decide) _ lg) hp))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (withVar_p _ k _ (by decide) _ lc _))

/-! ### The insertion columns -/

theorem rsIns_resource_is_the_parse :
    rsIns.resource =
      [ (ResKey.toffoli, .app "toffRelocAdder" [.add (.mul (.sub (.sub (.app "pieceCount"
          [.var "bits", .var "gSep"]) (.var "p")) (.lit 1)) (.var "gSep")) (.var "cm")])
      , (ResKey.t, .mul (.lit 7) (.app "toffRelocAdder" [.add (.mul (.sub (.sub (.app "pieceCount"
          [.var "bits", .var "gSep"]) (.var "p")) (.lit 1)) (.var "gSep")) (.var "cm")]))
      , (ResKey.clifford, .add (.mul (.lit 9) (.add (.mul (.sub (.sub (.app "pieceCount"
          [.var "bits", .var "gSep"]) (.var "p")) (.lit 1)) (.var "gSep")) (.var "cm")))
          (.mul (.lit 3) (.var "cm")))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem geInsertRunway_R_count_parsed (dim bits cm G p : Nat) (hb : 0 < bits) (hG : 0 < G)
    (hp : p < (bits + G - 1) / G - 1) :
    specCostOK rsIns ResourceProof.geDefs 64
      (ctxOf rsIns dim [("bits", bits), ("cm", cm), ("gSep", G), ("p", p)])
      (insCost (rsInsW bits cm G p) cm) := by
  set c := ctxOf rsIns dim [("bits", bits), ("cm", cm), ("gSep", G), ("p", p)]
  have lv : ∀ (s : String) (x : Nat), c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ) :=
          fun s x h f ↦ valN_var _ _ _ _ _ h
  have lb := lv "bits" bits (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lc := lv "cm" cm (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lg := lv "gSep" G (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lp := lv "p" p (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have hw := insW_value 61 c bits cm G p hG hb hp lb lc lg lp
  have ht := app_lin_value "toffRelocAdder" 2 FormalRV.Audit.GidneyEkera2021.ResourceProof.toffRelocAdder_lookup 63 c _ _ hw
  intro key val hmem
  rw [rsIns_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq ht
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) ht]; simp only [insCost]; congr 1; ring)
  · exact toI_of_natCast_eq (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ 9 _ (evalF_lit_any _ _ _ _) (insW_value 62 c bits cm G p hG hb hp lb lc lg lp))
      (evalF_mul_nat _ _ _ _ _ 3 cm (evalF_lit_any _ _ _ _) (lc 64)))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

/-- the `geInsertRunway` column -/
theorem geInsertRunway_R_count_parsed_holds (dim bits cm G p : Nat) (hb : 0 < bits)
    (hG : 0 < G) (hp : p < (bits + G - 1) / G - 1) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (bE cE gE pE rE aE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bE.eval env aenv = bits) (hcE : cE.eval env aenv = cm) (hgE : gE.eval env aenv = G)
    (hpE : pE.eval env aenv = p) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 16) env
        (Circ.call "geInsertRunway" [bE, cE, gE, pE, rE, aE] m))
      rsIns ResourceProof.geDefs 64 (ctxOf rsIns dim [("bits", bits), ("cm", cm), ("gSep", G),
          ("p", p)]) := by
  have h := geInsertRunway_elab_cost env env off bE cE gE pE rE aE m hm (aenv := aenv)
  rw [hbE, hcE, hgE, hpE] at h
  exact Meaning.SpecCost.intro h (geInsertRunway_R_count_parsed dim bits cm G p hb hG hp)

theorem rsInsAll_resource_is_the_parse :
    rsInsAll.resource =
      [ (ResKey.toffoli, .app "toffInsertRunways" [.var "bits", .var "cm", .var "gSep"])
      , (ResKey.t, .mul (.lit 7) (.app "toffInsertRunways" [.var "bits", .var "cm", .var "gSep"]))
      , (ResKey.clifford, .app "cliffInsertRunways" [.var "bits", .var "cm", .var "gSep"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem geInsertRunways_R_count_parsed (dim bits cm G : Nat) (hb : 0 < bits) (hG : 0 < G) :
    specCostOK rsInsAll ResourceProof.geDefs 64
      (ctxOf rsInsAll dim [("bits", bits), ("cm", cm), ("gSep", G)]) (insAllCost bits cm G) := by
  set c := ctxOf rsInsAll dim [("bits", bits), ("cm", cm), ("gSep", G)]
  have lv : ∀ (s : String) (x : Nat), c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ) :=
          fun s x h f ↦ valN_var _ _ _ _ _ h
  have lb := lv "bits" bits (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lc := lv "cm" cm (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lg := lv "gSep" G (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have ht := toffIns_value 60 c _ _ _ bits cm G hG hb (lb _) (lc _) (lg _)
  have hc := cliffIns_value 60 c _ _ _ bits cm G hG hb (lb _) (lc _) (lg _)
  intro key val hmem
  rw [rsInsAll_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq ht
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) ht]; simp only [insAllCost]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ ↦ by ring))
  · exact toI_of_natCast_eq hc
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

/-- the `geInsertRunways` column -/
theorem geInsertRunways_R_count_parsed_holds (dim bits cm G : Nat) (hb : 0 < bits) (hG : 0 < G)
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) (bE cE gE rE aE : GExpr) (m : MapExpr)
    (hm : m.isId = true) (hbE : bE.eval env aenv = bits) (hcE : cE.eval env aenv = cm)
    (hgE : gE.eval env aenv = G) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 18) env
        (Circ.call "geInsertRunways" [bE, cE, gE, rE, aE] m))
      rsInsAll ResourceProof.geDefs 64 (ctxOf rsInsAll dim [("bits", bits), ("cm", cm), ("gSep",
          G)]) := by
  have h := geInsertRunways_elab_cost env env off bE cE gE rE aE m hm (aenv := aenv)
  rw [hbE, hcE, hgE] at h
  exact Meaning.SpecCost.intro h (geInsertRunways_R_count_parsed dim bits cm G hb hG)

theorem geInsertRunway_circuit_costs_sixteen_toffoli :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 60 []
      (Circ.call "geInsertRunway" [.lit 9, .lit 2, .lit 3, .lit 0, .lit 0, .lit 40] MapExpr.idM)) =
      some { t := 112, toff := 16, cliff := 78 } := rfl

theorem geInsertRunways_circuit_costs_twentysix_toffoli :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 60 []
      (Circ.call "geInsertRunways" [.lit 9, .lit 2, .lit 3, .lit 0, .lit 40] MapExpr.idM)) =
      some { t := 182, toff := 26, cliff := 129 } := rfl

/-! ### `gePrepareRunways` -/

theorem gePrepareRunways_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "gePrepareRunways" = some d
      ∧ d.params = ["bits", "cm", "N", "Ninv", "k", "gSep", "regBase", "accBase", "addBase"]
      ∧ d.body = Circ.seq
          (Circ.call "cosetPrepFromZero" [.add (.var "bits") (.var "cm"), .var "cm", .var "N",
            .var "Ninv", .var "k", .var "regBase", .var "accBase", .var "addBase"]
            (MapExpr.gen (.var "#i")))
          (Circ.call "geInsertRunways" [.var "bits", .var "cm", .var "gSep", .var "regBase",
            .var "addBase"] (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

def prepRwCost (bits cm N Ninv k G : Nat) : Cost :=
  cosetPrepLowCost (bits + cm) cm N Ninv k + insAllCost bits cm G

theorem gePrepareRunways_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE cE nE iE kE gE rE acE adE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt ResourceProof.geGadgets aenv (f + 22) eenv
        (Circ.call "gePrepareRunways" [bE, cE, nE, iE, kE, gE, rE, acE, adE] m)).costN?
        0 lenv aenv
      = some (prepRwCost (bE.eval eenv aenv) (cE.eval eenv aenv) (nE.eval eenv aenv)
          (iE.eval eenv aenv) (kE.eval eenv aenv) (gE.eval eenv aenv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gePrepareRunways_defines
  have hsub : d.body.substE (d.params.zip
      ([bE, cE, nE, iE, kE, gE, rE, acE, adE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cosetPrepFromZero" [.add (.lit (bE.eval eenv aenv)) (.lit (cE.eval eenv
              aenv)),
            .lit (cE.eval eenv aenv), .lit (nE.eval eenv aenv), .lit (iE.eval eenv aenv),
            .lit (kE.eval eenv aenv), .lit (rE.eval eenv aenv), .lit (acE.eval eenv aenv),
            .lit (adE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.call "geInsertRunways" [.lit (bE.eval eenv aenv), .lit (cE.eval eenv aenv),
            .lit (gE.eval eenv aenv), .lit (rE.eval eenv aenv), .lit (adE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt ResourceProof.geGadgets aenv (f + 21 + 1) eenv
    (Circ.call "gePrepareRunways" [bE, cE, nE, iE, kE, gE, rE, acE, adE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + 21) eenv hfind
      [bE, cE, nE, iE, kE, gE, rE, acE, adE] hm, hsub, show f + 21 = f + 20 + 1 from rfl,
    FormalRV.QParam.elab_seq]
  have hi := geInsertRunways_elab_cost eenv lenv (f + 2) (.lit (bE.eval eenv aenv))
    (.lit (cE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (rE.eval eenv aenv))
    (.lit (adE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl (aenv := aenv)
  simp only [nexpr_eval] at hi
  exact cost_seq (ResourceProof.cosetPrepFromZero_elab_cost eenv lenv f _ _ _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl
    (bE.eval eenv aenv + cE.eval eenv aenv) (cE.eval eenv aenv) (nE.eval eenv aenv)
    (iE.eval eenv aenv) (kE.eval eenv aenv) (by simp [nexpr_eval]) (by simp [nexpr_eval])
    (by simp [nexpr_eval]) (by simp [nexpr_eval]) (by simp [nexpr_eval])) hi

theorem rsPrep_resource_head :
    rsPrep.resource.take 5 =
      [ (ResKey.toffoli, .app "toffPrepRunways" [.var "bits", .var "cm", .var "gSep"])
      , (ResKey.t, .mul (.lit 7) (.app "toffPrepRunways" [.var "bits", .var "cm", .var "gSep"]))
      , (ResKey.clifford, .app "cliffPrepRunways" [.var "bits", .var "cm", .var "gSep", .var "N",
          .var "Ninv", .var "k"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem rsPrep_resource_tail : ∀ p ∈ rsPrep.resource.drop 5, p.1 = ResKey.qubits := by
  decide

def prepTBody : SExpr :=
  .add (.app "toffCosetPrep" [.add (.var "bits") (.var "cm"), .var "cm"])
    (.app "toffInsertRunways" [.var "bits", .var "cm", .var "gSep"])

def prepCBody : SExpr :=
  .add (.app "cliffCosetPrep" [.add (.var "bits") (.var "cm"), .var "cm", .var "N", .var "Ninv",
      .var "k"]) (.app "cliffInsertRunways" [.var "bits", .var "cm", .var "gSep"])

theorem res_toffPrep_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "toffPrepRunways") =
    some ("toffPrepRunways", { params := ["bits", "cm", "gSep"], body := prepTBody }) := rfl

theorem res_cliffPrep_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "cliffPrepRunways") =
    some ("cliffPrepRunways",
      { params := ["bits", "cm", "gSep", "N", "Ninv", "k"], body := prepCBody }) := rfl

theorem rsPrep_resource_is_the_parse :
    rsPrep.resource =
      [ (ResKey.toffoli, .app "toffPrepRunways" [.var "bits", .var "cm", .var "gSep"])
      , (ResKey.t, .mul (.lit 7) (.app "toffPrepRunways" [.var "bits", .var "cm", .var "gSep"]))
      , (ResKey.clifford, .app "cliffPrepRunways" [.var "bits", .var "cm", .var "gSep", .var "N",
          .var "Ninv", .var "k"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.add (.mul (.app "pieceCount" [.var "bits", .var "gSep"])
          (.add (.var "gSep") (.var "cm"))) (.mul (.lit 2) (.add (.var "bits") (.var "cm"))))
          (.lit 1)) ] := rfl

theorem gePrepareRunways_R_count_parsed (dim bits cm N Ninv k G : Nat) (hb : 0 < bits)
    (hG : 0 < G) (hle : Ninv ≤ 2 ^ (bits + cm)) :
    specCostOK rsPrep ResourceProof.geDefs 64
      (ctxOf rsPrep dim [("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), ("k", k),
        ("gSep", G)])
      (prepRwCost bits cm N Ninv k G) := by
  set c := ctxOf rsPrep dim [("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), ("k", k),
    ("gSep", G)]
  have lv : ∀ (s : String) (x : Nat), c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ) :=
          fun s x h f ↦ valN_var _ _ _ _ _ h
  have lb := lv "bits" bits (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lc := lv "cm" cm (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have ln := lv "N" N (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have li := lv "Ninv" Ninv (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lk := lv "k" k (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lg := lv "gSep" G (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  -- `toffPrepRunways`
  have htp : SExpr.evalF ResourceProof.geDefs 64 c (.app "toffPrepRunways" [.var "bits", .var "cm",
      .var "gSep"])
      = (((cosetPrepLowCost (bits + cm) cm N Ninv k).toff + (insAllCost bits cm G).toff : ℕ) :
        ℂ) := by
    rw [show (64 : Nat) = 63 + 1 from rfl, evalF_app_any ResourceProof.geDefs 63 c _ _ _ _
        res_toffPrep_lookup]
    simp only [List.map_cons, List.map_nil, lb 63, lc 63, lg 63, List.zip_cons_cons,
      List.zip_nil_right, List.cons_append, List.nil_append]
    obtain ⟨l2b, l2c, l2g⟩ := insCtx_vars c bits cm G
    set c2 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) ::
      ("gSep", ((G : ℕ) : ℂ)) :: c.vars } with hc2
    have g2 : ∀ (s : String) (x : Nat), c2.lookupVar s = (x : ℂ) →
        ∀ f, SExpr.evalF ResourceProof.geDefs f c2 (.var s) = ((x : ℕ) : ℂ) :=
      fun s x h f ↦ valN_var _ _ _ _ _ h
    have gb := g2 "bits" bits (by simp [c2, Ctx.lookupVar])
    have gc := g2 "cm" cm (by simp [c2, Ctx.lookupVar])
    unfold prepTBody
    refine evalF_add_nat _ _ _ _ _ _ _ ?_
      (toffIns_value 59 c2 _ _ _ bits cm G hG hb (l2b _) (l2c _) (l2g _))
    rw [ResourceProof.toffCosetPrep_value 59 c2 (.add (.var "bits") (.var "cm")) (.var "cm")
        (bits + cm) cm (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (gb f) (gc f)) gc]
    simp only [cosetPrepLowCost]
  -- `cliffPrepRunways`
  have hcp : SExpr.evalF ResourceProof.geDefs 64 c (.app "cliffPrepRunways" [.var "bits", .var
      "cm", .var "gSep",
      .var "N", .var "Ninv", .var "k"])
      = (((cosetPrepLowCost (bits + cm) cm N Ninv k).cliff + (insAllCost bits cm G).cliff : ℕ) :
        ℂ) := by
    rw [show (64 : Nat) = 63 + 1 from rfl, evalF_app_any ResourceProof.geDefs 63 c _ _ _ _
        res_cliffPrep_lookup]
    simp only [List.map_cons, List.map_nil, lb 63, lc 63, lg 63, ln 63, li 63, lk 63,
      List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    set c3 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) ::
      ("gSep", ((G : ℕ) : ℂ)) :: ("N", ((N : ℕ) : ℂ)) :: ("Ninv", ((Ninv : ℕ) : ℂ)) ::
      ("k", ((k : ℕ) : ℂ)) :: c.vars } with hc3
    have s3 : ∀ (s : String) (x : Nat), c3.lookupVar s = (x : ℂ) →
        ∀ f, SExpr.evalF ResourceProof.geDefs f c3 (.var s) = ((x : ℕ) : ℂ) :=
            fun s x h f ↦ valN_var _ _ _ _ _ h
    have g3 : ∀ (s : String) (x : Nat), c3.lookupVar s = (x : ℂ) →
        ∀ f, SExpr.evalF ResourceProof.geDefs f c3 (.var s) = ((x : ℕ) : ℂ) :=
      fun s x h f ↦ valN_var _ _ _ _ _ h
    have gb := g3 "bits" bits (by simp [c3, Ctx.lookupVar])
    have gc := g3 "cm" cm (by simp [c3, Ctx.lookupVar])
    have gn := g3 "N" N (by simp [c3, Ctx.lookupVar])
    have gi := g3 "Ninv" Ninv (by simp [c3, Ctx.lookupVar])
    have gk := g3 "k" k (by simp [c3, Ctx.lookupVar])
    unfold prepCBody
    refine evalF_add_nat _ _ _ _ _ _ _ ?_
      (cliffIns_value 59 c3 _ _ _ bits cm G hG hb (s3 "bits" bits (by simp [c3, Ctx.lookupVar]) _)
        (s3 "cm" cm (by simp [c3, Ctx.lookupVar]) _) (s3 "gSep" G (by simp [c3, Ctx.lookupVar]) _))
    rw [ResourceProof.cliffCosetPrep_value 57 c3 (.add (.var "bits") (.var "cm")) (.var "cm")
        (.var "N") (.var "Ninv") (.var "k") (bits + cm) cm N Ninv k hle
        (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (gb f) (gc f)) gc gn gi gk]
    simp only [cosetPrepLowCost]
  intro key val hmem
  rw [rsPrep_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (by rw [htp]; simp only [prepRwCost, cost_add_eq])
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) htp]
      simp only [prepRwCost, cost_add_eq, cosetPrepLowCost, insAllCost]; congr 1
      rw [Nat.mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ ↦ by ring))
  · exact toI_of_natCast_eq (by rw [hcp]; simp only [prepRwCost, cost_add_eq])
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · trivial

/-- the `gePrepareRunways` column -/
theorem gePrepareRunways_R_count_parsed_holds (dim bits cm N Ninv k G : Nat) (hb : 0 < bits)
    (hG : 0 < G) (hle : Ninv ≤ 2 ^ (bits + cm)) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (bE cE nE iE kE gE rE acE adE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bE.eval env aenv = bits) (hcE : cE.eval env aenv = cm) (hnE : nE.eval env aenv = N)
    (hiE : iE.eval env aenv = Ninv) (hkE : kE.eval env aenv = k) (hgE : gE.eval env aenv = G) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 22) env
        (Circ.call "gePrepareRunways" [bE, cE, nE, iE, kE, gE, rE, acE, adE] m))
      rsPrep ResourceProof.geDefs 64 (ctxOf rsPrep dim [("bits", bits), ("cm", cm), ("N", N),
          ("Ninv", Ninv),
        ("k", k), ("gSep", G)]) := by
  have h := gePrepareRunways_elab_cost env env off bE cE nE iE kE gE rE acE adE m hm (aenv := aenv)
  rw [hbE, hcE, hnE, hiE, hkE, hgE] at h
  exact Meaning.SpecCost.intro h (gePrepareRunways_R_count_parsed dim bits cm N Ninv k G hb hG hle)

end GERunway

#verify_clean GERunway.geInsertRunway_R_count_parsed_holds
#verify_clean GERunway.geInsertRunways_R_count_parsed_holds
#verify_clean GERunway.gePrepareRunways_R_count_parsed_holds
