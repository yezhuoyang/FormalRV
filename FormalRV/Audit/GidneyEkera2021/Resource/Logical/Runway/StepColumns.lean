import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.Basics
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Summary.ResourceProof

/-!
# Runway resource columns: subtraction, shift, fold and unfold of one runway

This module proves the GE2021 runway resource columns for one runway's subtraction (`geSubRunway`),
the shift (`geShiftUp`), and one fold and unfold (`geFoldOne`, `geUnfoldOne`). Each column is the
pair the resource proof proves for its gadgets: the elaborated call prices to an explicit cost
(`*_elab_cost`, for example `geSubRunway_elab_cost`), and the parsed `resource` line evaluates to
that cost (`geSubRunway_R_count_parsed_holds`, `geShiftUp_R_count_parsed_holds`,
`geFoldOne_R_count_parsed_holds`, `geUnfoldOne_R_count_parsed_holds`). The kept leaves
(`cPrepConst`, `cxCascade`, `relocAdder`, `accYSwapG`) enter through their existing pricing lemmas,
read against the source gadget table.
-/

set_option autoImplicit false

/-! ## Resource columns: one runway's subtraction, the shift, and one fold and unfold

Each column is the pair the resource proof proves for its gadgets: the elaborated call
prices to an explicit cost (`*_elab_cost`), and the parsed `resource` line evaluates to that cost
(`*_R_count_parsed`). The kept leaves (`cPrepConst`, `cxCascade`, `relocAdder`, `accYSwapG`) enter
through their existing pricing lemmas, read against the source gadget table. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq popcN)
open FormalRV.QParamSpec.GenvCongr
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (relocAdderCost cxCascadeCost cPrepCost
  accYSwapCost)

qparmspec_def rsSub from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geSubRunway"
qparmspec_def rsShift from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geShiftUp"
qparmspec_def rsFold1 from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geFoldOne"
qparmspec_def rsUnfold1 from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geUnfoldOne"

/-! ### The kept leaves, read against the source table -/

theorem popcN_all_ones (n : Nat) : popcN (2 ^ n - 1) n = n := by
  unfold popcN
  rw [Finset.sum_congr rfl (fun k hk ↦ by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true (Finset.mem_range.mp hk), ite_eq_left rfl])]
  simp

/-! ### Evaluating the resource defines -/

/-- a one-parameter define `k·n` -/
theorem app_lin_value (nm : String) (k : Nat)
    (hlk : ResourceProof.geDefs.find? (fun p => p.1 == nm) =
      some (nm, { params := ["n"], body := .mul (.lit k) (.var "n") }))
    (F : Nat) (c : Ctx) (A : SExpr) (a : Nat) (hA : SExpr.evalF ResourceProof.geDefs F c A = (a :
        ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 1) c (.app nm [A]) = ((k * a : Nat) : ℂ) := by
  rw [evalF_app_any ResourceProof.geDefs F c nm nm _ _ hlk]
  simp only [List.map_cons, List.map_nil, hA, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  exact evalF_mul_nat _ _ _ _ _ k a (evalF_lit_any _ _ _ _) (valN_var _ _ _ "n" a rfl)

/-! ### `geSubRunway` -/

abbrev subRwBody (N CM RB UB AB : GExpr) : Circ :=
  Circ.seq (Circ.call "cPrepConst" [UB, .sub (.pow (.lit 2) N) (.lit 1), N] (MapExpr.gen
      (.var "#i")))
    (Circ.seq (Circ.call "cxCascade" [CM, .lit 1, RB, .lit 1, AB] (MapExpr.gen (.var "#i")))
      (Circ.seq (Circ.call "relocAdder" [N, UB, AB] (MapExpr.gen (.var "#i")))
        (Circ.seq (Circ.call "cxCascade" [CM, .lit 1, RB, .lit 1, AB] (MapExpr.gen (.var "#i")))
          (Circ.call "cPrepConst" [UB, .sub (.pow (.lit 2) N) (.lit 1), N]
            (MapExpr.gen (.var "#i"))))))

theorem geSubRunway_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geSubRunway" = some d
      ∧ d.params = ["n", "cm", "rBase", "uBase", "addBase"]
      ∧ d.body = subRwBody (.var "n") (.var "cm") (.var "rBase") (.var "uBase") (.var "addBase") :=
  ⟨_, rfl, rfl, rfl⟩

def subRwCost (n cm : Nat) : Cost :=
  { t := 14 * n, toff := 2 * n, cliff := 2 * n + 2 * cm + 4 * n }

theorem geSubRunway_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cmE rE uE aE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv cmv : Nat)
    (hn : nE.eval eenv aenv = nv) (hcm : cmE.eval eenv aenv = cmv) :
    (elabAt ResourceProof.geGadgets aenv (f + 13) eenv
        (Circ.call "geSubRunway" [nE, cmE, rE, uE, aE] m)).costN? 0 lenv aenv
      = some (subRwCost nv cmv) := by
  subst hn hcm
  obtain ⟨d, hfind, hparams, hbody⟩ := geSubRunway_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, cmE, rE, uE, aE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = subRwBody (.lit (nE.eval eenv aenv)) (.lit (cmE.eval eenv aenv))
          (.lit (rE.eval eenv aenv)) (.lit (uE.eval eenv aenv)) (.lit (aE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt ResourceProof.geGadgets aenv (f + 12 + 1) eenv
    (Circ.call "geSubRunway" [nE, cmE, rE, uE, aE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + 12) eenv hfind [nE, cmE, rE,
      uE, aE] hm,
    hsub, show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq]
  set nv := nE.eval eenv aenv
  set cmv := cmE.eval eenv aenv
  refine Eq.trans (cost_seq
    (ResourceProof.cPrepConst_elab_cost eenv lenv (f + 7) _ _ _ (MapExpr.gen (.var "#i")) rfl
      (2 ^ nv - 1) nv (by simp [nexpr_eval, nv]) (by simp [nexpr_eval, nv]))
    (cost_seq (ResourceProof.cxCascade_elab_cost eenv lenv (f + 7) _ _ _ _ _ (MapExpr.gen
        (.var "#i")) rfl cmv
      (by simp [nexpr_eval, cmv]))
      (cost_seq (ResourceProof.relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl
          nv
        (by simp [nexpr_eval, nv]))
        (cost_seq (ResourceProof.cxCascade_elab_cost eenv lenv (f + 5) _ _ _ _ _ (MapExpr.gen
            (.var "#i")) rfl
          cmv (by simp [nexpr_eval, cmv]))
          (ResourceProof.cPrepConst_elab_cost eenv lenv (f + 4) _ _ _ (MapExpr.gen (.var "#i")) rfl
            (2 ^ nv - 1) nv (by simp [nexpr_eval, nv]) (by simp [nexpr_eval, nv])))))) ?_
  simp only [Option.some_inj, subRwCost, cPrepCost, cxCascadeCost, relocAdderCost, popcN_all_ones,
    cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem rsSub_resource_is_the_parse :
    rsSub.resource =
      [ (ResKey.toffoli, .app "toffRelocAdder" [.var "n"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRelocAdder" [.var "n"]))
      , (ResKey.clifford, .add (.add (.mul (.lit 2) (.var "n")) (.mul (.lit 2) (.var "cm")))
          (.app "cliffRelocAdder" [.var "n"]))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem geSubRunway_R_count_parsed (dim n cm : Nat) :
    specCostOK rsSub ResourceProof.geDefs 64 (ctxOf rsSub dim [("n", n), ("cm", cm)]) (subRwCost n
        cm) := by
  set c := ctxOf rsSub dim [("n", n), ("cm", cm)]
  have ln : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "n") = ((n : ℕ) : ℂ) := fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  have lc : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "cm") = ((cm : ℕ) : ℂ) := fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  have ht := app_lin_value "toffRelocAdder" 2
    FormalRV.Audit.GidneyEkera2021.ResourceProof.toffRelocAdder_lookup 63 c _ n (ln 63)
  have hc := app_lin_value "cliffRelocAdder" 4
    FormalRV.Audit.GidneyEkera2021.ResourceProof.cliffRelocAdder_lookup 63 c _ n (ln 63)
  intro key val hmem
  rw [rsSub_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq ht
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ 7 (2 * n) (evalF_lit_any _ _ _ _) ht]
      simp only [subRwCost]; congr 1
      ring)
  · exact toI_of_natCast_eq (by
      rw [evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (ln 64))
        (evalF_mul_nat _ _ _ _ _ 2 cm (evalF_lit_any _ _ _ _) (lc 64))) hc]; simp only [subRwCost])
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

/-- the `geSubRunway` column: the elaborated call prices to the parsed `resource` -/
theorem geSubRunway_R_count_parsed_holds (dim n cm : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (nE cmE rE uE aE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hn : nE.eval env aenv = n) (hcm : cmE.eval env aenv = cm) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 13) env
        (Circ.call "geSubRunway" [nE, cmE, rE, uE, aE] m))
      rsSub ResourceProof.geDefs 64 (ctxOf rsSub dim [("n", n), ("cm", cm)]) :=
  Meaning.SpecCost.intro (geSubRunway_elab_cost env env off nE cmE rE uE aE m hm n cm hn hcm)
    (geSubRunway_R_count_parsed dim n cm)

theorem geSubRunway_circuit_costs_fourteen_toffoli :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 40 []
      (Circ.call "geSubRunway" [.lit 7, .lit 2, .lit 0, .lit 10, .lit 20] MapExpr.idM)) =
      some { t := 98, toff := 14, cliff := 46 } := rfl

/-! ### `geShiftUp` -/

abbrev shiftCell (N S B : GExpr) : Circ :=
  Circ.call "accYSwapG" [.lit 1, .sub (.sub (.add B N) (.lit 1)) (.var "j"), .lit 1,
    .add (.sub (.sub (.add B N) (.lit 1)) (.var "j")) S, .lit 1] (MapExpr.gen (.var "#i"))

theorem geShiftUp_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geShiftUp" = some d
      ∧ d.params = ["n", "s", "base"]
      ∧ d.body = Circ.forRange "j" (.lit 0) (.var "n")
          (shiftCell (.var "n") (.var "s") (.var "base")) :=
  ⟨_, rfl, rfl, rfl⟩

def shiftCost (n : Nat) : Cost := { cliff := 3 * n }

theorem geShiftUp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE sE bE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hn : nE.eval eenv aenv = nv) :
    (elabAt ResourceProof.geGadgets aenv (f + 8) eenv (Circ.call "geShiftUp" [nE, sE, bE]
        m)).costN? 0 lenv aenv
      = some (shiftCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := geShiftUp_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, sE, bE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (nE.eval eenv aenv))
          (shiftCell (.lit (nE.eval eenv aenv)) (.lit (sE.eval eenv aenv))
            (.lit (bE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := ResourceProof.geGadgets) (aenv := aenv) eenv lenv (f + 6) hfind [nE, sE,
        bE] hm rfl hsub
    (accYSwapCost 1) nv (by simpa [nexpr_eval] using hn)
    (fun k ↦ ResourceProof.accYSwapG_elab_cost _ lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl 1
      (by simp [nexpr_eval]))) ?_
  simp only [Option.some_inj, shiftCost, accYSwapCost, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem rsShift_resource_is_the_parse :
    rsShift.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .mul (.lit 3) (.var "n"))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem geShiftUp_R_count_parsed (dim n : Nat) :
    specCostOK rsShift ResourceProof.geDefs 64 (ctxOf rsShift dim [("n", n)]) (shiftCost n) := by
  set c := ctxOf rsShift dim [("n", n)]
  have ln : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "n") = ((n : ℕ) : ℂ) := fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  intro key val hmem
  rw [rsShift_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (ln 64))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

/-- the `geShiftUp` column -/
theorem geShiftUp_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (nE sE bE : GExpr) (m : MapExpr) (hm : m.isId = true) (hn : nE.eval env aenv = n) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 8) env (Circ.call "geShiftUp"
        [nE, sE, bE] m))
      rsShift ResourceProof.geDefs 64 (ctxOf rsShift dim [("n", n)]) :=
  Meaning.SpecCost.intro (geShiftUp_elab_cost env env off nE sE bE m hm n hn)
    (geShiftUp_R_count_parsed dim n)

theorem geShiftUp_circuit_costs_fifteen_clifford :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 40 []
      (Circ.call "geShiftUp" [.lit 5, .lit 2, .lit 0] MapExpr.idM)) =
      some { cliff := 15 } := rfl

/-! ### `geFoldOne` and `geUnfoldOne` -/

abbrev swapCell (AB CM ZP : GExpr) : Circ :=
  Circ.call "accYSwapG" [.lit 1, .add AB CM, .lit 1, ZP, .lit 1] (MapExpr.gen (.var "#i"))
abbrev cmCasc (CM RB AD : GExpr) : Circ :=
  Circ.call "cxCascade" [CM, .lit 1, RB, .lit 1, AD] (MapExpr.gen (.var "#i"))
abbrev foldAdd (CM AB AD : GExpr) : Circ :=
  Circ.call "relocAdder" [.add CM (.lit 1), AB, AD] (MapExpr.gen (.var "#i"))
abbrev onesPrep (CM AB : GExpr) : Circ :=
  Circ.call "cPrepConst" [AB, .sub (.pow (.lit 2) (.add CM (.lit 1))) (.lit 1), .add CM (.lit 1)]
    (MapExpr.gen (.var "#i"))

abbrev fold1Body (CM RB AB ZP AD : GExpr) : Circ :=
  Circ.seq (swapCell AB CM ZP) (Circ.seq (cmCasc CM RB AD) (Circ.seq (foldAdd CM AB AD)
    (Circ.seq (cmCasc CM RB AD) (swapCell AB CM ZP))))

abbrev unfold1Body (CM RB AB ZP AD : GExpr) : Circ :=
  Circ.seq (swapCell AB CM ZP) (Circ.seq (onesPrep CM AB) (Circ.seq (cmCasc CM RB AD)
    (Circ.seq (foldAdd CM AB AD) (Circ.seq (cmCasc CM RB AD)
      (Circ.seq (onesPrep CM AB) (swapCell AB CM ZP))))))

theorem geFoldOne_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geFoldOne" = some d
      ∧ d.params = ["cm", "rBase", "accBase", "zPos", "addBase"]
      ∧ d.body = fold1Body (.var "cm") (.var "rBase") (.var "accBase") (.var "zPos")
          (.var "addBase") :=
  ⟨_, rfl, rfl, rfl⟩

theorem geUnfoldOne_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geUnfoldOne" = some d
      ∧ d.params = ["cm", "rBase", "accBase", "zPos", "addBase"]
      ∧ d.body = unfold1Body (.var "cm") (.var "rBase") (.var "accBase") (.var "zPos")
          (.var "addBase") :=
  ⟨_, rfl, rfl, rfl⟩

def fold1Cost (cm : Nat) : Cost :=
  { t := 14 * (cm + 1), toff := 2 * (cm + 1), cliff := 6 + 2 * cm + 4 * (cm + 1) }

def unfold1Cost (cm : Nat) : Cost :=
  { t := 14 * (cm + 1), toff := 2 * (cm + 1), cliff := 8 + 4 * cm + 4 * (cm + 1) }

theorem geFoldOne_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cmE rE aE zE dE : GExpr) (m : MapExpr) (hm : m.isId = true) (cmv : Nat)
    (hcm : cmE.eval eenv aenv = cmv) :
    (elabAt ResourceProof.geGadgets aenv (f + 13) eenv
        (Circ.call "geFoldOne" [cmE, rE, aE, zE, dE] m)).costN? 0 lenv aenv
      = some (fold1Cost cmv) := by
  subst hcm
  obtain ⟨d, hfind, hparams, hbody⟩ := geFoldOne_defines
  have hsub : d.body.substE (d.params.zip
      ([cmE, rE, aE, zE, dE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = fold1Body (.lit (cmE.eval eenv aenv)) (.lit (rE.eval eenv aenv))
          (.lit (aE.eval eenv aenv)) (.lit (zE.eval eenv aenv)) (.lit (dE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt ResourceProof.geGadgets aenv (f + 12 + 1) eenv
    (Circ.call "geFoldOne" [cmE, rE, aE, zE, dE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + 12) eenv hfind [cmE, rE, aE,
      zE, dE] hm,
    hsub, show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq]
  set cmv := cmE.eval eenv aenv
  refine Eq.trans (cost_seq
    (ResourceProof.accYSwapG_elab_cost eenv lenv (f + 5) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl 1
      (by simp [nexpr_eval]))
    (cost_seq (ResourceProof.cxCascade_elab_cost eenv lenv (f + 7) _ _ _ _ _ (MapExpr.gen
        (.var "#i")) rfl cmv
      (by simp [nexpr_eval, cmv]))
      (cost_seq (ResourceProof.relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl
          (cmv + 1)
        (by simp [nexpr_eval, cmv]))
        (cost_seq (ResourceProof.cxCascade_elab_cost eenv lenv (f + 5) _ _ _ _ _ (MapExpr.gen
            (.var "#i")) rfl
          cmv (by simp [nexpr_eval, cmv]))
          (ResourceProof.accYSwapG_elab_cost eenv lenv (f + 2) _ _ _ _ _ (MapExpr.gen (.var "#i"))
              rfl 1
            (by simp [nexpr_eval])))))) ?_
  simp only [Option.some_inj, fold1Cost, accYSwapCost, cxCascadeCost, relocAdderCost,
    cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem geUnfoldOne_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cmE rE aE zE dE : GExpr) (m : MapExpr) (hm : m.isId = true) (cmv : Nat)
    (hcm : cmE.eval eenv aenv = cmv) :
    (elabAt ResourceProof.geGadgets aenv (f + 14) eenv
        (Circ.call "geUnfoldOne" [cmE, rE, aE, zE, dE] m)).costN? 0 lenv aenv
      = some (unfold1Cost cmv) := by
  subst hcm
  obtain ⟨d, hfind, hparams, hbody⟩ := geUnfoldOne_defines
  have hsub : d.body.substE (d.params.zip
      ([cmE, rE, aE, zE, dE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = unfold1Body (.lit (cmE.eval eenv aenv)) (.lit (rE.eval eenv aenv))
          (.lit (aE.eval eenv aenv)) (.lit (zE.eval eenv aenv)) (.lit (dE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt ResourceProof.geGadgets aenv (f + 13 + 1) eenv
    (Circ.call "geUnfoldOne" [cmE, rE, aE, zE, dE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + 13) eenv hfind [cmE, rE, aE,
      zE, dE] hm,
    hsub, show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq]
  set cmv := cmE.eval eenv aenv
  refine Eq.trans (cost_seq
    (ResourceProof.accYSwapG_elab_cost eenv lenv (f + 6) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl 1
      (by simp [nexpr_eval]))
    (cost_seq (ResourceProof.cPrepConst_elab_cost eenv lenv (f + 7) _ _ _ (MapExpr.gen (.var "#i"))
        rfl
      (2 ^ (cmv + 1) - 1) (cmv + 1) (by simp [nexpr_eval, cmv]) (by simp [nexpr_eval, cmv]))
      (cost_seq (ResourceProof.cxCascade_elab_cost eenv lenv (f + 7) _ _ _ _ _ (MapExpr.gen
          (.var "#i")) rfl cmv
        (by simp [nexpr_eval, cmv]))
        (cost_seq (ResourceProof.relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i"))
            rfl (cmv + 1)
          (by simp [nexpr_eval, cmv]))
          (cost_seq (ResourceProof.cxCascade_elab_cost eenv lenv (f + 5) _ _ _ _ _ (MapExpr.gen
              (.var "#i")) rfl
            cmv (by simp [nexpr_eval, cmv]))
            (cost_seq (ResourceProof.cPrepConst_elab_cost eenv lenv (f + 3) _ _ _ (MapExpr.gen
                (.var "#i")) rfl
              (2 ^ (cmv + 1) - 1) (cmv + 1) (by simp [nexpr_eval, cmv])
              (by simp [nexpr_eval, cmv]))
              (ResourceProof.accYSwapG_elab_cost eenv lenv (f + 1) _ _ _ _ _ (MapExpr.gen
                  (.var "#i")) rfl 1
                (by simp [nexpr_eval])))))))) ?_
  simp only [Option.some_inj, unfold1Cost, accYSwapCost, cxCascadeCost, relocAdderCost, cPrepCost,
    popcN_all_ones, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem rsFold1_resource_is_the_parse :
    rsFold1.resource =
      [ (ResKey.toffoli, .app "toffRelocAdder" [.add (.var "cm") (.lit 1)])
      , (ResKey.t, .mul (.lit 7) (.app "toffRelocAdder" [.add (.var "cm") (.lit 1)]))
      , (ResKey.clifford, .add (.add (.lit 6) (.mul (.lit 2) (.var "cm")))
          (.app "cliffRelocAdder" [.add (.var "cm") (.lit 1)]))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem rsUnfold1_resource_is_the_parse :
    rsUnfold1.resource =
      [ (ResKey.toffoli, .app "toffRelocAdder" [.add (.var "cm") (.lit 1)])
      , (ResKey.t, .mul (.lit 7) (.app "toffRelocAdder" [.add (.var "cm") (.lit 1)]))
      , (ResKey.clifford, .add (.add (.lit 8) (.mul (.lit 4) (.var "cm")))
          (.app "cliffRelocAdder" [.add (.var "cm") (.lit 1)]))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem geFoldOne_R_count_parsed (dim cm : Nat) :
    specCostOK rsFold1 ResourceProof.geDefs 64 (ctxOf rsFold1 dim [("cm", cm)]) (fold1Cost cm) := by
  set c := ctxOf rsFold1 dim [("cm", cm)]
  have lc : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "cm") = ((cm : ℕ) : ℂ) := fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  have l1 : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.add (.var "cm") (.lit 1)) = ((cm + 1 : ℕ) :
      ℂ) :=
    fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (lc f) (evalF_lit_any _ _ _ _)
  have ht := app_lin_value "toffRelocAdder" 2
    FormalRV.Audit.GidneyEkera2021.ResourceProof.toffRelocAdder_lookup 63 c _ _ (l1 63)
  have hc := app_lin_value "cliffRelocAdder" 4
    FormalRV.Audit.GidneyEkera2021.ResourceProof.cliffRelocAdder_lookup 63 c _ _ (l1 63)
  intro key val hmem
  rw [rsFold1_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq ht
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) ht]; simp only [fold1Cost]
      congr 1; ring)
  · exact toI_of_natCast_eq (by
      rw [evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 6)
        (evalF_mul_nat _ _ _ _ _ 2 cm (evalF_lit_any _ _ _ _) (lc 64))) hc]; simp only [fold1Cost])
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

theorem geUnfoldOne_R_count_parsed (dim cm : Nat) :
    specCostOK rsUnfold1 ResourceProof.geDefs 64 (ctxOf rsUnfold1 dim [("cm", cm)]) (unfold1Cost
        cm) := by
  set c := ctxOf rsUnfold1 dim [("cm", cm)]
  have lc : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var "cm") = ((cm : ℕ) : ℂ) := fun f ↦ by
    rw [evalF_var_any]; simp [c, Ctx.lookupVar, ctxOf, natEnv]
  have l1 : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.add (.var "cm") (.lit 1)) = ((cm + 1 : ℕ) :
      ℂ) :=
    fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (lc f) (evalF_lit_any _ _ _ _)
  have ht := app_lin_value "toffRelocAdder" 2
    FormalRV.Audit.GidneyEkera2021.ResourceProof.toffRelocAdder_lookup 63 c _ _ (l1 63)
  have hc := app_lin_value "cliffRelocAdder" 4
    FormalRV.Audit.GidneyEkera2021.ResourceProof.cliffRelocAdder_lookup 63 c _ _ (l1 63)
  intro key val hmem
  rw [rsUnfold1_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq ht
  · exact toI_of_natCast_eq (by
      rw [evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) ht]; simp only [unfold1Cost]
      congr 1; ring)
  · exact toI_of_natCast_eq (by
      rw [evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 8)
        (evalF_mul_nat _ _ _ _ _ 4 cm (evalF_lit_any _ _ _ _) (lc 64))) hc];
        simp only [unfold1Cost])
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)

/-- the `geFoldOne` column -/
theorem geFoldOne_R_count_parsed_holds (dim cm : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (cmE rE aE zE dE : GExpr) (m : MapExpr) (hm : m.isId = true) (hcm : cmE.eval env aenv = cm) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 13) env
        (Circ.call "geFoldOne" [cmE, rE, aE, zE, dE] m))
      rsFold1 ResourceProof.geDefs 64 (ctxOf rsFold1 dim [("cm", cm)]) :=
  Meaning.SpecCost.intro (geFoldOne_elab_cost env env off cmE rE aE zE dE m hm cm hcm)
    (geFoldOne_R_count_parsed dim cm)

/-- the `geUnfoldOne` column -/
theorem geUnfoldOne_R_count_parsed_holds (dim cm : Nat) (env : VarEnv) (aenv : ArrEnv)
    (off : Nat) (cmE rE aE zE dE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hcm : cmE.eval env aenv = cm) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 14) env
        (Circ.call "geUnfoldOne" [cmE, rE, aE, zE, dE] m))
      rsUnfold1 ResourceProof.geDefs 64 (ctxOf rsUnfold1 dim [("cm", cm)]) :=
  Meaning.SpecCost.intro (geUnfoldOne_elab_cost env env off cmE rE aE zE dE m hm cm hcm)
    (geUnfoldOne_R_count_parsed dim cm)

theorem geFoldOne_circuit_costs_six_toffoli :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 40 []
      (Circ.call "geFoldOne" [.lit 2, .lit 0, .lit 10, .lit 20, .lit 30] MapExpr.idM)) =
      some { t := 42, toff := 6, cliff := 22 } := rfl

theorem geUnfoldOne_circuit_costs_six_toffoli :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 40 []
      (Circ.call "geUnfoldOne" [.lit 2, .lit 0, .lit 10, .lit 20, .lit 30] MapExpr.idM)) =
      some { t := 42, toff := 6, cliff := 28 } := rfl

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.geSubRunway_R_count_parsed_holds
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.geShiftUp_R_count_parsed_holds
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.geFoldOne_R_count_parsed_holds
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.geUnfoldOne_R_count_parsed_holds
