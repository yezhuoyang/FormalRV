import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.StepColumns

/-!
# Runway resource columns: folding and unfolding all runways

This module proves the resource columns of `geFoldRunways` and `geUnfoldRunways`
(`geFoldRunways_R_count_parsed_holds`, `geUnfoldRunways_R_count_parsed_holds`): `geFoldRunways` repeats
`geFoldOne` over the `P − 1` runways and `geUnfoldRunways` repeats `geUnfoldOne` in descending order, every
trip costing one runway's fold (`foldAllCost`, `unfoldAllCost`). `fold_res_values` evaluates the two
columns' shared `resource` defines.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource columns: folding and unfolding all runways

`geFoldRunways` repeats `geFoldOne` over the `P − 1` runways, `geUnfoldRunways` repeats
`geUnfoldOne` in descending order; every trip costs the same, one runway's fold. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq popcN)
open FormalRV.Audit.GidneyEkera2021
open GEWordContract

qparmspec_def rsFoldAll from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geFoldRunways"
qparmspec_def rsUnfoldAll from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geUnfoldRunways"

/-! ### Resource defines, read in the source table -/

/-- `pieceCount(bits, gSep)` in any context holding both -/
theorem res_pc_value (F : Nat) (c : Ctx) (bits G : Nat) (hG : 0 < G)
    (hB : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "bits") = ((bits : ℕ) : ℂ))
    (hGv : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "gSep") = ((G : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 2) c (.app "pieceCount" [.var "bits", .var "gSep"]) =
      (((bits + G - 1) / G : ℕ) : ℂ) :=
  pieceCount_value ResourceProof.geDefs ResourceProof.pieceCount_lookup
    ResourceProof.ceilDiv_lookup F c _ _ bits G (hB _) (hGv _) hG

/-! ### `geFoldRunways` and `geUnfoldRunways` -/

abbrev pcE (B G : GExpr) : GExpr := .div (.sub (.add B G) (.lit 1)) G

abbrev foldArgs (B G L R O : GExpr) : List GExpr :=
  [.sub L G, .add (.add R (.mul (.var "p") L)) G, .add R (.mul (.add (.var "p") (.lit 1)) L),
    .add (.add R (.mul (pcE B G) L)) (.var "p"), O]

theorem geFoldRunways_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geFoldRunways" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "R", "outBase"]
      ∧ d.body = Circ.forRange "p" (.lit 0) (.sub (pcE (.var "bits") (.var "gSep")) (.lit 1))
          (Circ.call "geFoldOne" (foldArgs (.var "bits") (.var "gSep") (.var "pieceLen") (.var "R")
            (.var "outBase")) (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem geUnfoldRunways_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geUnfoldRunways" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "R", "outBase"]
      ∧ d.body = Circ.forRangeDown "p" (.sub (pcE (.var "bits") (.var "gSep")) (.lit 1))
          (Circ.call "geUnfoldOne"
            (foldArgs (.var "bits") (.var "gSep") (.var "pieceLen") (.var "R") (.var "outBase"))
            (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- `P − 1` folds of `L − G` runway wires each -/
def foldAllCost (P G L : Nat) : Cost :=
  { t := (P - 1) * (14 * (L - G + 1)), toff := (P - 1) * (2 * (L - G + 1)),
    cliff := (P - 1) * (6 + 2 * (L - G) + 4 * (L - G + 1)) }

def unfoldAllCost (P G L : Nat) : Cost :=
  { t := (P - 1) * (14 * (L - G + 1)), toff := (P - 1) * (2 * (L - G + 1)),
    cliff := (P - 1) * (8 + 4 * (L - G) + 4 * (L - G + 1)) }

theorem geFoldRunways_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE gE lE rE oE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt ResourceProof.geGadgets aenv (f + 15) eenv (Circ.call "geFoldRunways"
        [bE, gE, lE, rE, oE] m)).costN?
        0 lenv aenv
      = some (foldAllCost ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv)
          (gE.eval eenv aenv) (lE.eval eenv aenv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := geFoldRunways_defines
  have hsub : d.body.substE (d.params.zip
      ([bE, gE, lE, rE, oE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (.sub (pcE (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))) (.lit 1))
          (Circ.call "geFoldOne" (foldArgs (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
            (.lit (lE.eval eenv aenv)) (.lit (rE.eval eenv aenv)) (.lit (oE.eval eenv aenv)))
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := ResourceProof.geGadgets) (aenv := aenv) eenv lenv (f + 13) hfind [bE, gE, lE,
        rE, oE] hm rfl hsub
    (fold1Cost (lE.eval eenv aenv - gE.eval eenv aenv))
    ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv - 1)
    (by simp [nexpr_eval])
    (fun k ↦ geFoldOne_elab_cost _ lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl _
      (by simp [nexpr_eval]))) ?_
  simp only [Option.some_inj, foldAllCost, fold1Cost, Cost.mk.injEq]
  and_intros <;> first | trivial | ring

theorem geUnfoldRunways_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE gE lE rE oE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt ResourceProof.geGadgets aenv (f + 16) eenv (Circ.call "geUnfoldRunways"
        [bE, gE, lE, rE, oE] m)).costN?
        0 lenv aenv
      = some (unfoldAllCost ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv)
          (gE.eval eenv aenv) (lE.eval eenv aenv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := geUnfoldRunways_defines
  have hsub : d.body.substE (d.params.zip
      ([bE, gE, lE, rE, oE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRangeDown "p"
          (.sub (pcE (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))) (.lit 1))
          (Circ.call "geUnfoldOne" (foldArgs (.lit (bE.eval eenv aenv))
            (.lit (gE.eval eenv aenv)) (.lit (lE.eval eenv aenv)) (.lit (rE.eval eenv aenv))
            (.lit (oE.eval eenv aenv))) (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt ResourceProof.geGadgets aenv (f + 15 + 1) eenv
    (Circ.call "geUnfoldRunways" [bE, gE, lE, rE, oE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + 15) eenv hfind [bE, gE, lE,
      rE, oE] hm, hsub,
    show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0
      (fun _ ↦ unfold1Cost (lE.eval eenv aenv - gE.eval eenv aenv))
      (fun k ↦ geUnfoldOne_elab_cost _ lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl _
        (by simp [nexpr_eval]))]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Option.some_inj, unfoldAllCost,
    unfold1Cost, Cost.mk.injEq]
  simp only [nexpr_eval]
  and_intros <;> first | trivial | ring

theorem rsFoldAll_resource_is_the_parse :
    rsFoldAll.resource =
      [ (ResKey.toffoli, .mul (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1))
          (.app "toffRelocAdder" [.add (.sub (.var "pieceLen") (.var "gSep")) (.lit 1)]))
      , (ResKey.t, .mul (.mul (.lit 7) (.sub (.app "pieceCount" [.var "bits", .var "gSep"])
          (.lit 1))) (.app "toffRelocAdder" [.add (.sub (.var "pieceLen") (.var "gSep")) (.lit 1)]))
      , (ResKey.clifford, .mul (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1))
          (.add (.mul (.lit 6) (.sub (.var "pieceLen") (.var "gSep"))) (.lit 10)))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem rsUnfoldAll_resource_is_the_parse :
    rsUnfoldAll.resource =
      [ (ResKey.toffoli, .mul (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1))
          (.app "toffRelocAdder" [.add (.sub (.var "pieceLen") (.var "gSep")) (.lit 1)]))
      , (ResKey.t, .mul (.mul (.lit 7) (.sub (.app "pieceCount" [.var "bits", .var "gSep"])
          (.lit 1))) (.app "toffRelocAdder" [.add (.sub (.var "pieceLen") (.var "gSep")) (.lit 1)]))
      , (ResKey.clifford, .mul (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1))
          (.add (.mul (.lit 8) (.sub (.var "pieceLen") (.var "gSep"))) (.lit 12)))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

/-- the shared evaluation of the two fold columns' `resource` lines -/
theorem fold_res_values (dim bits G L : Nat) (b : SpecBlock) (hb : 0 < bits) (hG : 0 < G)
    (hGL : G ≤ L) :
    let c := ctxOf b dim [("bits", bits), ("gSep", G), ("pieceLen", L)]
    let P := (bits + G - 1) / G
    SExpr.evalF ResourceProof.geDefs 64 c (.sub (.app "pieceCount" [.var "bits", .var "gSep"])
        (.lit 1)) =
        ((P - 1 : ℕ) : ℂ) ∧
      SExpr.evalF ResourceProof.geDefs 64 c
        (.app "toffRelocAdder" [.add (.sub (.var "pieceLen") (.var "gSep")) (.lit 1)]) =
        ((2 * (L - G + 1) : ℕ) : ℂ) ∧
      (∀ k : Nat, SExpr.evalF ResourceProof.geDefs 64 c (.add (.mul (.lit k) (.sub (.var "pieceLen")
        (.var "gSep"))) (.lit (k + 4))) = ((k * (L - G) + (k + 4) : ℕ) : ℂ)) := by
  intro c P
  have lb : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "bits") = ((bits : ℕ) : ℂ) := fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  have lg : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "gSep") = ((G : ℕ) : ℂ) := fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  have ll : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "pieceLen") = ((L : ℕ) : ℂ) :=
      fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  have hP1 : 1 ≤ P := Nat.div_pos (by omega) hG
  have hLG : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.sub (.var "pieceLen") (.var "gSep")) =
      ((L - G : ℕ) : ℂ) := fun f ↦ valN_sub _ _ _ _ _ _ _ (ll f) (lg f) hGL
  refine ⟨valN_sub _ _ _ _ _ _ _ (res_pc_value 62 c bits G hG lb lg) (evalF_lit_any _ _ _ _) hP1,
    app_lin_value "toffRelocAdder" 2 FormalRV.Audit.GidneyEkera2021.ResourceProof.toffRelocAdder_lookup 63 c _ _
      (evalF_add_nat _ _ _ _ _ _ _ (hLG 63) (evalF_lit_any _ _ _ _)), fun k ↦ ?_⟩
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hLG 64))
    (evalF_lit_any _ _ _ _)

theorem geFoldRunways_R_count_parsed (dim bits G L : Nat) (hb : 0 < bits) (hG : 0 < G)
    (hGL : G ≤ L) :
    specCostOK rsFoldAll ResourceProof.geDefs 64
      (ctxOf rsFoldAll dim [("bits", bits), ("gSep", G), ("pieceLen", L)])
      (foldAllCost ((bits + G - 1) / G) G L) := by
  obtain ⟨hp, ht, hk⟩ := fold_res_values dim bits G L rsFoldAll hb hG hGL
  intro key val hmem
  rw [rsFoldAll_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ _ _ hp ht)
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 7) hp) ht]
      simp only [foldAllCost]; congr 1; ring)
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ _ _ hp (hk 6)]; simp only [foldAllCost]; congr 1; ring)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

theorem geUnfoldRunways_R_count_parsed (dim bits G L : Nat) (hb : 0 < bits) (hG : 0 < G)
    (hGL : G ≤ L) :
    specCostOK rsUnfoldAll ResourceProof.geDefs 64
      (ctxOf rsUnfoldAll dim [("bits", bits), ("gSep", G), ("pieceLen", L)])
      (unfoldAllCost ((bits + G - 1) / G) G L) := by
  obtain ⟨hp, ht, hk⟩ := fold_res_values dim bits G L rsUnfoldAll hb hG hGL
  intro key val hmem
  rw [rsUnfoldAll_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ _ _ hp ht)
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 7) hp) ht]
      simp only [unfoldAllCost]; congr 1; ring)
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ _ _ hp (hk 8)]; simp only [unfoldAllCost]; congr 1; ring)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

/-- the `geFoldRunways` column -/
theorem geFoldRunways_R_count_parsed_holds (dim bits G L : Nat) (hb : 0 < bits) (hG : 0 < G)
    (hGL : G ≤ L) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (bE gE lE rE oE : GExpr)
    (m : MapExpr)
    (hm : m.isId = true) (hbE : bE.eval env aenv = bits) (hgE : gE.eval env aenv = G)
    (hlE : lE.eval env aenv = L) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 15) env
        (Circ.call "geFoldRunways" [bE, gE, lE, rE, oE] m))
      rsFoldAll ResourceProof.geDefs 64 (ctxOf rsFoldAll dim [("bits", bits), ("gSep", G),
          ("pieceLen", L)]) := by
  have h := geFoldRunways_elab_cost env env off bE gE lE rE oE m hm (aenv := aenv)
  rw [hbE, hgE, hlE] at h
  exact Meaning.SpecCost.intro h (geFoldRunways_R_count_parsed dim bits G L hb hG hGL)

/-- the `geUnfoldRunways` column -/
theorem geUnfoldRunways_R_count_parsed_holds (dim bits G L : Nat) (hb : 0 < bits) (hG : 0 < G)
    (hGL : G ≤ L) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (bE gE lE rE oE : GExpr)
    (m : MapExpr)
    (hm : m.isId = true) (hbE : bE.eval env aenv = bits) (hgE : gE.eval env aenv = G)
    (hlE : lE.eval env aenv = L) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 16) env
        (Circ.call "geUnfoldRunways" [bE, gE, lE, rE, oE] m))
      rsUnfoldAll ResourceProof.geDefs 64
        (ctxOf rsUnfoldAll dim [("bits", bits), ("gSep", G), ("pieceLen", L)]) := by
  have h := geUnfoldRunways_elab_cost env env off bE gE lE rE oE m hm (aenv := aenv)
  rw [hbE, hgE, hlE] at h
  exact Meaning.SpecCost.intro h (geUnfoldRunways_R_count_parsed dim bits G L hb hG hGL)

theorem geFoldRunways_circuit_costs_twelve_toffoli :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 60 []
      (Circ.call "geFoldRunways" [.lit 9, .lit 3, .lit 5, .lit 0, .lit 40] MapExpr.idM)) =
      some { t := 84, toff := 12, cliff := 44 } := rfl

theorem geUnfoldRunways_circuit_costs_twelve_toffoli :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 60 []
      (Circ.call "geUnfoldRunways" [.lit 9, .lit 3, .lit 5, .lit 0, .lit 40] MapExpr.idM)) =
      some { t := 84, toff := 12, cliff := 56 } := rfl

end GERunway

#verify_clean GERunway.geFoldRunways_R_count_parsed_holds
#verify_clean GERunway.geUnfoldRunways_R_count_parsed_holds
