import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.ModAddLeaves
import FormalRV.Audit.Gidney2025.Resource.Logical.Loop3A2.HoareLoop3A2ResourceArguments
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft
import FormalRV.QParamSpec.Cost.CostEnvCongr

/-!
# Gidney2025 resource proof: `gLoop3Step`

The column of the repaired third step `gLoop3Step`, which retains the lookup products until the
measured lookup value has been phase-corrected; the explicit vent contributes one additional
`cxTable` term, and the checked call uses fuel `G+45` with no minimal-fuel claim. The parse pin
and the circuit half (`gLoop3Step_defines`, `l3StepCost`, `gLoop3Step_elab_cost`); the spec half,
three `define`s stated generally (`toffL3Step_app_value`, `measL3Step_app_value`,
`cliffL3Step_app_value`); the context and the weld (`gCtxL3S`,
`gLoop3Step_R_count_parsed_holds`); and the controls.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)


/-! The repaired third step retains the lookup products until the measured
lookup value has been phase-corrected. The explicit vent contributes one
additional cxTable term. The checked call uses G+45; no minimal-fuel claim is made. -/

qparmspec_def gL3StepReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop3Step"

/-! ### §22a THE TWO LEAF PRICES §12 DOES NOT ALREADY CARRY -/

/-! ### §22b THE PARSE PIN AND THE CIRCUIT HALF -/

theorem gLoop3Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop3Step" = some d
      ∧ d.params = ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase", "ppBase",
                    "helpBase", "j", "k", "tOff", "rslot", "cb"]
      ∧ d.body = HoareLoop3A2Lowering.body :=
  ⟨_, rfl, rfl, rfl⟩

/-- the step's vector, written at `ell = e + 1` so that every field is ADDITIVE.  `2 ≤ ell` is
    the block's own `requires`; `1 ≤ ell` is all the circuit half needs, and writing `e + 1` is what
    discharges `gidneyAddNoCarry`'s `n = j + 2` and `gidneyModAddBackRec`'s `bits = j + 1` without
    a monus anywhere. -/
def l3StepCost (w3 e tv md : Nat) (tb : Nat → Nat) : Cost :=
  { t     := 7 * ((2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1))
  , toff  := (2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1)
  , cliff := 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + (14 * e + 13)
             + 2 * (e + 2) + (2 * popCount md (e + 2) + 14 * (e + 1) + 2)
             + cxTableN (2 * w3) (e + 2) tv tb
  , meas  := (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 2 }

set_option maxHeartbeats 1000000 in
theorem gLoop3Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v e mdv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hwE : wE.eval eenv aenv = w3v) (heE : eE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 45) eenv
        (Circ.call "gLoop3Step" [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE]
          mm)).costN? 0 lenv aenv
      = some (l3StepCost w3v e tv mdv tb) := by
  have hc := HoareLoop3A2ResourceArguments.call_cost eenv lenv f
    wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE mm hm
    w3v e mdv tv tb haenv hwE heE hmdE htE hw
  simpa only [l3StepCost, l3StepCoreCost, cost_add_eq, Nat.add_zero] using hc

/-! ### §22c THE SPEC HALF — THREE `define`s, ALL THREE STATED **GENERALLY**

**STATED AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s THE FIRST TIME.**  §19b and §20a
each had to RE-DERIVE a `Ctx`-pinned value lemma to spend it under a `Σ` binder; `gLoop3`'s
`cliffL3` is exactly `Σ j < WA−2 . Σ k < WB . cliffL3Step(…)`, so a pinned version of the three
below would have to be re-derived immediately.  They are general here, and `gLoop3Step`'s own
column is the INSTANCE. -/

/-- RAIL-SHAPED: `cliffBack(bits, p)` at arbitrary arguments and an arbitrary context.  §12e's
    `cliffBack_evalF` is this at `gCtxB` and at literal fuel `64`; it cannot be spent under a
    binder. -/
theorem cliffBack_app_value (F : Nat) (c : Ctx) (bE pE : SExpr) (bv pv : Nat)
    (hb : SExpr.evalF gDefs (F + 2) c bE = ((bv : ℕ) : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c pE = ((pv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffBack" [bE, pE])
      = ((2 * popCount pv (bv + 1) + 14 * bv + 2 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffBack_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "cliffBack" "cliffBack" [bE, pE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["bits", "p"].zip ([bE, pE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hb1 : c1.lookupVar "bits" = ((bv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hb]
  have hp1 : c1.lookupVar "p" = ((pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hp]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * popCount pv (bv + 1) + 14 * bv) 2
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * popCount pv (bv + 1)) (14 * bv)
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (gPopCountBelow_app_value F c1 (SExpr.add (.var "bits") (.lit 1)) (.var "p")
          (bv + 1) pv
          (evalF_add_nat gDefs (F + 1) c1 _ _ bv 1 (by rw [evalF_var_any, hb1])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hp1])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 14 bv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hb1])))
    (evalF_lit_any _ _ _ _)

theorem gToffL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL3Step") = some ("toffL3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
          (SExpr.mul (.lit 2) (.var "ellW")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL3Step") = some ("measL3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
            (SExpr.mul (.lit 3) (.var "ellW")))
          (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL3Step") = some ("cliffL3Step", d)
      ∧ d.params = ["wW", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add
        (SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                (SExpr.app "cliffLk"
                  [SExpr.mul (.lit 2) (.var "wW"),
                   SExpr.add (.var "ellW") (.lit 1), .var "tOff"]))
              (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)]))
            (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
          (SExpr.app "cliffBack" [.var "ellW", .var "md"]))
        (SExpr.app "cxTable" [SExpr.mul (.lit 2) (.var "wW"),
          SExpr.add (.var "ellW") (.lit 1), .var "tOff"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffL3Step_app_value (F : Nat) (c : Ctx) (wE eE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 1) c eE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffL3Step" [wE, eE])
      = (((2 ^ (2 * wv) - 2 * wv - 1) + 2 * ev : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3Step_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffL3Step" "toffL3Step" [wE, eE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, eE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  exact evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (2 * wv) - 2 * wv - 1) (2 * ev)
    (toffLk_app_value F c1 _ (2 * wv)
      (evalF_mul_nat gDefs F c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hw1])))
    (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 ev (evalF_lit_any _ _ _ _)
      (by rw [evalF_var_any, he1]))

theorem measL3Step_app_value (F : Nat) (c : Ctx) (wE eE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 1) c eE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "measL3Step" [wE, eE])
      = (((2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 2 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3Step_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "measL3Step" "measL3Step" [wE, eE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, eE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  exact evalF_add_nat gDefs (F + 1) c1 _ _ ((2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev) 2
    (evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (2 * wv) - 2 * wv - 1) (3 * ev)
      (toffLk_app_value F c1 _ (2 * wv)
        (evalF_mul_nat gDefs F c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      (evalF_mul_nat gDefs (F + 1) c1 _ _ 3 ev (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, he1])))
    (evalF_lit_any _ _ _ _)

/-- `cliffL3Step(wW, ellW, md, tOff)` AT ARBITRARY ARGUMENTS AND AN ARBITRARY CONTEXT, with
    the table read through `Ctx.arrs`.  Written at `ellW = e + 1` so that `cliffAdd(ellW+1)`'s
    ℕ-monus `14·(e+2) − 15` is honest without a side condition. -/
theorem cliffL3Step_app_value (F : Nat) (c : Ctx) (wE eE mE tE : SExpr)
    (wv e mv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 4) c eE = (((e + 1 : ℕ)) : ℂ))
    (hm : SExpr.evalF gDefs (F + 4) c mE = ((mv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL3Step" [wE, eE, mE, tE])
      = (((l3StepCost wv e tv mv tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3Step_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffL3Step" "cliffL3Step" [wE, eE, mE, tE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW", "md", "tOff"].zip
        ([wE, eE, mE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  have hm1 : c1.lookupVar "md" = ((mv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hm]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  -- THE SAME SUB-EXPRESSION AT TWO FUELS.  `.add`/`.mul` do not spend fuel but `.app` does, so
  -- `ellW + 1` is read at `F + 3` inside `cliffLk`/`cliffAdd` and at `F + 4` inside `2·(ellW+1)`.
  -- One `have` cannot serve both; a fuel mismatch here is a TYPE error, not a wrong number.
  have he2 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  have he3 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  rw [evalF_add_any]
  have hcore : SExpr.evalF gDefs (F + 4) c1
      (SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                (SExpr.app "cliffLk"
                  [SExpr.mul (.lit 2) (.var "wW"),
                   SExpr.add (.var "ellW") (.lit 1), .var "tOff"]))
              (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)]))
            (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
          (SExpr.app "cliffBack" [.var "ellW", .var "md"])) =
      ((l3StepCoreCost wv e tv mv tb).cliff : ℂ) := by
    rw [evalF_add_nat gDefs (F + 4) c1 _ _
        (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff + (14 * (e + 2) - 15)
          + 2 * (e + 2))
        (2 * popCount mv (e + 2) + 14 * (e + 1) + 2)
        (evalF_add_nat gDefs (F + 4) c1 _ _
          (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff + (14 * (e + 2) - 15))
          (2 * (e + 2))
          (evalF_add_nat gDefs (F + 4) c1 _ _
            (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff) (14 * (e + 2) - 15)
            (evalF_add_nat gDefs (F + 4) c1 _ _ (4 * wv)
              ((lookupPPCost (2 * wv) (e + 2) tv tb).cliff)
              (evalF_mul_nat gDefs (F + 4) c1 _ _ 4 wv (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) tv tb harr1
                (evalF_mul_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hw1]))
                he2 (by rw [evalF_var_any, ht1])))
            (cliffAdd_app_value (F + 3) c1 _ (e + 2) he2 (by omega)))
          (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he3))
        (cliffBack_app_value (F + 1) c1 _ _ (e + 1) mv
          (by rw [evalF_var_any, he1]) (by rw [evalF_var_any, hm1]))]
    congr 1
  have hvent : SExpr.evalF gDefs (F + 4) c1
      (.app "cxTable" [.mul (.lit 2) (.var "wW"),
        .add (.var "ellW") (.lit 1), .var "tOff"]) =
      (cxTableN (2 * wv) (e + 2) tv tb : ℂ) := by
    apply cxTable_app_value (F + 1) c1 _ _ _ (2 * wv) (e + 2) tv tb harr1
    · exact evalF_mul_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hw1])
    · exact he2
    · rw [evalF_var_any, ht1]
  rw [hcore, hvent, ← Nat.cast_add]
  rfl

/-! ### §22d THE CONTEXT AND THE THREE KEY LINES -/

noncomputable def gCtxL3S (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("ell", ell), ("modulus", modulus), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL3S_vars (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL3S_arr (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL3S]

theorem look_l3w (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "w3" = ((w3 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3ell (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "ell" = ((ell : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3md (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "modulus" = ((modulus : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3t (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

/-! ### §22e **THE SIXTEENTH COLUMN, WELDED** -/

theorem gLoop3Step_resource_is_the_parse :
    gL3StepReq.resource =
      [ (ResKey.toffoli, .app "toffL3Step" [.var "w3", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL3Step" [.var "w3", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL3Step" [.var "w3", .var "ell"])
      , (ResKey.clifford,
          .app "cliffL3Step" [.var "w3", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- FIVE keys, all five `specCostOK`-constrained, and **no hypothesis at all on the SPEC side**:
    every `define` in the three lines is additive except `cliffAdd(ell+1)`, whose monus
    `14·(e+2) − 15` is non-negative for every `e`. -/
theorem gLoop3Step_R_count_parsed (dim w3 e mdv tv : Nat) (tb : Nat → Nat) :
    specCostOK gL3StepReq gDefs 64 (gCtxL3S dim w3 (e + 1) mdv tv tb)
      (l3StepCost w3 e tv mdv tb) := by
  intro key val hmem
  rw [gLoop3Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hw : SExpr.evalF gDefs 63 (gCtxL3S dim w3 (e + 1) mdv tv tb) (SExpr.var "w3")
      = ((w3 : ℕ) : ℂ) := by rw [evalF_var_any, look_l3w]
  have he : SExpr.evalF gDefs 63 (gCtxL3S dim w3 (e + 1) mdv tv tb) (SExpr.var "ell")
      = (((e + 1 : ℕ)) : ℂ) := by rw [evalF_var_any, look_l3ell]
  have htoff : SExpr.evalF gDefs 64 (gCtxL3S dim w3 (e + 1) mdv tv tb)
      (.app "toffL3Step" [.var "w3", .var "ell"])
      = (((l3StepCost w3 e tv mdv tb).toff : ℕ) : ℂ) := by
    simp only [l3StepCost]
    exact toffL3Step_app_value 62 _ _ _ w3 (e + 1) hw he
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).toff) htoff
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [l3StepCost]
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).rot) ?_
    rw [evalF_lit_any]
    simp [l3StepCost]
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).meas) ?_
    simp only [l3StepCost]
    exact measL3Step_app_value 62 _ _ _ w3 (e + 1) hw he
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).cliff) ?_
    exact cliffL3Step_app_value 59 _ _ _ _ _ w3 e mdv tv tb
      (gCtxL3S_arr dim w3 (e + 1) mdv tv tb)
      (by rw [evalF_var_any, look_l3w]) (by rw [evalF_var_any, look_l3ell])
      (by rw [evalF_var_any, look_l3md]) (by rw [evalF_var_any, look_l3t])

/-- **`gLoop3Step`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, at a REAL
    table on both channels.  `1 ≤ w3` is spent on the CIRCUIT half only (`lookupPP`'s `1 ≤ a`);
    `ell = e + 1` is the block's own `2 ≤ ell` weakened to what the two adders actually need. -/
theorem gLoop3Step_R_count_parsed_holds (dim w3v e mdv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hwE : wE.eval env [("Tanf", tb)] = w3v) (heE : eE.eval env [("Tanf", tb)] = e + 1)
    (hmdE : mdE.eval env [("Tanf", tb)] = mdv) (htE : tE.eval env [("Tanf", tb)] = tv)
    (hw : 1 ≤ w3v) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 45) env
        (Circ.call "gLoop3Step" [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE] mm))
      gL3StepReq gDefs 64 (gCtxL3S dim w3v (e + 1) mdv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop3Step_elab_cost env env off wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE mm hm
      w3v e mdv tv tb haenv hwE heE hmdE htE hw)
    (gLoop3Step_R_count_parsed dim w3v e mdv tv tb)

/-- ANTI-VACUITY, **INSIDE `gLoop3Step`'s OWN `requires`**, EVERY CONJUNCT CHECKED NUMERICALLY at
    `w3 = 2, ell = 2, modulus = 3, dlogBase = 0, resBase = 4, addrBase = 12, ppBase = 16,
    helpBase = 0, j = 2, k = 0, tOff = 0, rslot = 18, cb = 0`, with `W3a = 3`, `W3b = 1`,
    `dim = 256`, `recTop = 64`:
      `2 ≤ ell`                              → `2 ≤ 2`               ✓
      `0 < w3`                               → `0 < 2`               ✓
      `2 ≤ modulus`                          → `2 ≤ 3`               ✓
      `2 ≤ j`                                → `2 ≤ 2`               ✓
      `j < W3a`                              → `2 < 3`               ✓
      `k < W3b`                              → `0 < 1`               ✓
      `cb + 2^(2w3) − 2w3 + 3·ell ≤ rslot`   → `0+16−4+6 = 18 ≤ 18`  ✓
      `dlogBase ≤ helpBase`                  → `0 ≤ 0`               ✓
      `helpBase + 3(ell+2) ≤ addrBase`       → `0+12 = 12 ≤ 12`      ✓
      `addrBase + 2w3 ≤ ppBase`              → `12+4 = 16 ≤ 16`      ✓
      `ppBase + 2^(2w3) ≤ dim`               → `16+16 = 32 ≤ 256`    ✓
      `cb + 2^(2w3) − 2w3 + 3·ell ≤ recTop`  → `18 ≤ 64`             ✓
      `rslot < recTop`                       → `18 < 64`             ✓
      `recTop ≤ dim`                         → `64 ≤ 256`            ✓ -/
theorem gLoop3Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 45) []
        (Circ.call "gLoop3Step"
          [.lit 2, .lit 2, .lit 3, .lit 0, .lit 4, .lit 12, .lit 16, .lit 0, .lit 2, .lit 0,
           .lit 0, .lit 18, .lit 0] MapExpr.idM))
      gL3StepReq gDefs 64 (gCtxL3S 256 2 2 3 0 (fun i => i)) :=
  gLoop3Step_R_count_parsed_holds 256 2 1 3 0 (fun i => i) [] 0
    (.lit 2) (.lit 2) (.lit 3) (.lit 0) (.lit 4) (.lit 12) (.lit 16) (.lit 0) (.lit 2) (.lit 0)
    (.lit 0) (.lit 18) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl (by norm_num)

/-- …and the witness prices to a NONZERO vector on FOUR of the five keys — `toffoli 15`,
    `t 105`, `clifford 188`, `meas 19`.  The `188` is `8 + 89 + 27 + 6 + 34 + 24`:
    four `cxCascade(2)`,
    one `lookupPP(4, 3)` reading a REAL table, one `cliffAdd(3)`, one `mxDescending(3)` and one
    `cliffBack(2, 3)`. -/
theorem gLoop3Step_witness_cost_is_nonzero :
    l3StepCost 2 1 0 3 (fun i => i) = { t := 105, toff := 15, cliff := 188, meas := 19 } := by
  simp only [l3StepCost, lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- AND THE TABLE IS LOAD-BEARING: with the EMPTY table the `clifford` key drops by
    `2 * Σ_{s<16} popCount(s, 3) = 48`.  A table-blind column would be green at both. -/
theorem gLoop3Step_column_is_not_table_blind :
    (l3StepCost 2 1 0 3 (fun i => i)).cliff = 188
  ∧ (l3StepCost 2 1 0 3 (fun _ => 0)).cliff = 140 := by
  constructor <;> · simp only [l3StepCost, lookupPPCost, cxTableN]; decide

/-- AND THE MODULUS IS LOAD-BEARING TOO — `popCount 3 3 = 2` vs `popCount 7 3 = 3`, so the two
    columns differ by exactly `2`. -/
theorem l3StepCost_moves_with_modulus :
    (l3StepCost 2 1 0 3 (fun i => i)).cliff = 188
  ∧ (l3StepCost 2 1 0 7 (fun i => i)).cliff = 190 := by
  constructor <;> · simp only [l3StepCost, lookupPPCost, cxTableN]; decide

theorem gLoop3Step_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop3Step"
        [.lit 2, .lit 2, .lit 3, .lit 0, .lit 4, .lit 12, .lit 16, .lit 0, .lit 2, .lit 0,
         .lit 0, .lit 18, .lit 0] MapExpr.idM) = none :=
  rfl

end FormalRV.Audit.Gidney2025.ResourceProof
