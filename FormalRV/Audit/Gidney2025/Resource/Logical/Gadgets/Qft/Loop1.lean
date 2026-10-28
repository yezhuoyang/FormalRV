import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft.LookupPP

/-!
# Gidney2025 resource proof: `gLoop1`

The column of `gLoop1`, the windowed-exponent loop and the first composite over `lookupPP`: the
two `lookupPP` spec functions at arbitrary argument expressions (`toffLk_app_value`,
`cliffLk_app_value`); the loop's cell, trip and total (`l1Cell`, `l1Trip`, `l1Total`) and its
circuit half (`gLoop1_table_cost`, `gLoop1_vent_cost`, `gLoop1_elab_cost`); the spec half, three
lines one of which is a `Σ` over `cliffLk` (`toffL1_evalF`, `measL1_evalF`, `cliffL1_evalF`);
the weld (`gLoop1_R_count_parsed_holds`) and the controls.
-/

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

/-! ## §21 `gLoop1` — the fifteenth column, and the first composite over `lookupPP`

`gLoop1` is the first composite over `lookupPP` (§20).  It is the windowed-exponent loop: one `for
0 ≤ j < W1` whose cell is TWO `cxCascade`s, one `lookupPP`, one `gidneyAddNoCarry` under an
`@ shift`, and one `mxDescending`.

No new rule is needed.  §15a's bounded `cost_call_forRange_sum_bdd` takes the loop, §14d's
`cost_embed` takes the `@ shift`, and the four callee cost lemmas (§6b `cxCascade`/`mxDescending`,
§12c `gidneyAddNoCarry`, §20g `lookupPP`) are used AS SHIPPED.

**THE `min`'s SECOND ARGUMENT IS A MONUS TRAP, AND THE BLOCK'S OWN `requires` IS WHAT SHUTS
IT.**  `cliffL1`'s cell reads `min(w1, m − j·w1)`.  `SExpr.evalF` subtracts in ℂ, where `m − j·w1`
can be NEGATIVE; ℕ clamps it to `0`; the two `min`s then differ.  `requires W1·w1 < m + w1` gives
`(W1−1)·w1 < m`, so on every LIVE trip `j < W1` we have `j·w1 < m` and the two agree.  `l1_trip_lt`
is that step and it is the ONLY place the hypothesis is spent.  The CIRCUIT half needs no window
hypothesis at all — ℕ-monus is exactly what the circuit computes — which is why
`gLoop1_elab_cost` carries `1 ≤ w1` and `2 ≤ D` and nothing else.

**THE FIVE FUELS INSIDE THE CELL ARE FIVE DIFFERENT NUMBERS**, because the `seq` spine spends one
per level: at cell fuel `f + 21`, `cxCascade` is at `f + 20`, `lookupPP` at `f + 19`, the `@ shift`
at `f + 18` with `gidneyAddNoCarry` at `f + 17`, `mxDescending` at `f + 17` and the closing
`cxCascade` at `f + 17`.  The column is stated at `off + 23`.

At
`W1 = 2, w1 = 2, m = 4, D = 3, tOff = 0, Tanf j = j` the elaborate prices to
`t 42, toff 6, cliff 108, meas 12`, and `108 = 52 + 56` — the two trips DIFFER because trip `1`
reads table rows `4..7` where trip `0` reads `0..3`.  `gLoop1_column_is_not_table_blind` is that
gap as a theorem: with the empty table the two trips COLLAPSE to the same number and the total
falls to `96`.

`specCostOK` constrains FIVE keys and all five are proved here.  FAITHFULNESS: Gidney 2025
publishes Toffolis and qubits only, so `toffoli` (`toffL1 = W1·(2^w1 − w1 − 1 + D − 1)`) is the
paper-facing line; `t` / `clifford` / `meas` are INTERNAL-CONSISTENCY theorems against our own
`resource` line and must not be described as paper agreement. -/


/-! ### §21a The two `lookupPP` spec functions at arbitrary argument expressions

§20 stated `toffLk` / `cliffLk` at `gCtxPP` only, which is enough for `lookupPP`'s own column and
NOT enough for a caller: `gLoop1`'s `clifford` line reads `cliffLk(w1, D, tOff + j·2^w1)` UNDER a
`Σ` binder, at a context that is `gLoop1`'s, not `lookupPP`'s. -/

theorem toffLk_app_value (F : Nat) (c : Ctx) (AE : SExpr) (av : Nat)
    (hA : SExpr.evalF gDefs F c AE = ((av : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "toffLk" [AE]) = ((2 ^ av - av - 1 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffLk_lookup
  have h1 : av < 2 ^ av := (Nat.lt_two_pow_self (n := av))
  rw [evalF_app_any gDefs F c "toffLk" "toffLk" [AE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["a"].zip ([AE].map (fun e => SExpr.evalF gDefs F c e))) ++ c.vars } with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  exact evalF_sub_nat gDefs F c1 _ _ (2 ^ av - av) 1 (by omega)
    (evalF_sub_nat gDefs F c1 _ _ (2 ^ av) av (by omega)
      (FormalRV.QParamSpec.BasisRail.valN_pow gDefs F c1 _ _ 2 av (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hva]))
      (by rw [evalF_var_any, hva]))
    (evalF_lit_any _ _ _ _)

theorem cliffLk_app_value (F : Nat) (c : Ctx) (AE WE TE : SExpr) (av Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 3) c AE = ((av : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 3) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffLk" [AE, WE, TE])
      = (((lookupPPCost av Wv tv tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffLk_lookup
  obtain ⟨dp, hfindp, hparamsp, hbodyp⟩ := gCliffPPTotal_lookup
  have h1 : av < 2 ^ av := (Nat.lt_two_pow_self (n := av))
  rw [evalF_app_any gDefs (F + 3) c "cliffLk" "cliffLk" [AE, WE, TE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["a", "W", "tOff"].zip ([AE, WE, TE].map (fun e => SExpr.evalF gDefs (F + 3) c e)))
        ++ c.vars } with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hcx : SExpr.evalF gDefs (F + 3) c1
      (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"])
      = ((cxTableN av Wv tv tb : ℕ) : ℂ) :=
    cxTable_app_value F c1 _ _ _ av Wv tv tb harr1
      (by rw [evalF_var_any, hva]) (by rw [evalF_var_any, hvW]) (by rw [evalF_var_any, hvT])
  have hpp : SExpr.evalF gDefs (F + 3) c1 (SExpr.app "cliffPPTotal" [.var "a"])
      = ((5 * (2 ^ av - av - 1) + 2 * av + 2 : ℕ) : ℂ) := by
    rw [evalF_app_any gDefs (F + 2) c1 "cliffPPTotal" "cliffPPTotal" [SExpr.var "a"] dp hfindp,
        hparamsp, hbodyp]
    set c2 : Ctx := { c1 with
        vars := (["k"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs (F + 2) c1 e)))
          ++ c1.vars } with hc2
    have hvk : c2.lookupVar "k" = ((av : ℕ) : ℂ) := by
      have hstep : c2.lookupVar "k" = SExpr.evalF gDefs (F + 2) c1 (SExpr.var "a") := rfl
      rw [hstep, evalF_var_any, hva]
    rw [evalF_add_nat gDefs (F + 2) c2 _ _ (5 * (2 ^ av - av - 1) + 2 * av) 2
        (evalF_add_nat gDefs (F + 2) c2 _ _ (5 * (2 ^ av - av - 1)) (2 * av)
          (evalF_mul_nat gDefs (F + 2) c2 _ _ 5 (2 ^ av - av - 1) (evalF_lit_any _ _ _ _)
            (evalF_sub_nat gDefs (F + 2) c2 _ _ (2 ^ av - av) 1 (by omega)
              (evalF_sub_nat gDefs (F + 2) c2 _ _ (2 ^ av) av (by omega)
                (FormalRV.QParamSpec.BasisRail.valN_pow gDefs (F + 2) c2 _ _ 2 av (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hvk]))
                (by rw [evalF_var_any, hvk]))
              (evalF_lit_any _ _ _ _)))
          (evalF_mul_nat gDefs (F + 2) c2 _ _ 2 av (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hvk])))
        (evalF_lit_any _ _ _ _)]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _ (5 * (2 ^ av - av - 1) + 2 * av + 2)
      (cxTableN av Wv tv tb) hpp hcx]
  rw [lookupPPCost]

/-! ### §21b `gLoop1` — the windowed-exponent loop, and the first composite over `lookupPP` -/

qparmspec_def gL1Req from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop1"

/-- trip `j`'s record base: `cb + j·(2^w1 − w1 + 2D − 2)` -/
def l1Rec (w1 D cb : GExpr) : GExpr :=
  GExpr.add cb (GExpr.mul (.var "j")
    (GExpr.sub (GExpr.add (GExpr.sub (GExpr.pow (.lit 2) w1) w1) (GExpr.mul (.lit 2) D))
      (.lit 2)))

/-- trip `j`'s table cube: `tOff + j·2^w1` -/
def l1Cube (w1 tO : GExpr) : GExpr :=
  GExpr.add tO (GExpr.mul (.var "j") (GExpr.pow (.lit 2) w1))

/-- the window copy of the exponent slice (and its uncopy) -/
def l1Copy (w1 m eb ab : GExpr) : Circ :=
  Circ.call "cxCascade"
    [GExpr.ifLt w1 (GExpr.sub m (GExpr.mul (.var "j") w1)) w1
       (GExpr.sub m (GExpr.mul (.var "j") w1)),
     .lit 1, GExpr.add eb (GExpr.mul (.var "j") w1), .lit 1, ab] MapExpr.idM

/-- the ANF table, written from the live power-product tree into rail 0 -/
def l1Table (w1 D db pb tO : GExpr) : Circ :=
  Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) w1)
    (Circ.forRange "jOut" (.lit 0) D
      (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (l1Cube w1 tO) (.var "S")))
          (.var "jOut"))
        (Circ.CX (GExpr.add pb (.var "S")) (GExpr.add db (GExpr.mul (.lit 3) (.var "jOut"))))
        Circ.skip))

/-- the vent: for every set readout bit `b`, a `Z` on every product wire whose cube entry has
    bit `b` set — the phase the X-readout of rail 0 left, cancelled on the live tree -/
def l1Vent (w1 D pb tO rec : GExpr) : Circ :=
  Circ.forRange "b" (.lit 0) D
    (Circ.cif (GExpr.add (GExpr.sub (GExpr.add rec D) (.lit 1)) (.var "b"))
      (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) w1)
        (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (l1Cube w1 tO) (.var "S")))
            (.var "b"))
          (Circ.Rz (GExpr.add pb (.var "S")) (.lit 0)) Circ.skip)))

/-- the parsed cell of `gLoop1`: copy ; power product ; table ; measured
    adder ; X-readout ; vent ; release ; uncopy.  `W1` does NOT appear in the cell — it is the
    trip COUNT and nothing else.  The record sub-bands follow the time order the checker demands:
    adder `D−1`, readout `D`, release `2^w1−w1−1`. -/
def l1Cell (w1 m D eb db ab pb tO cb : GExpr) : Circ :=
  Circ.seq (l1Copy w1 m eb ab)
    (Circ.seq (Circ.call "powerProduct" [w1, ab, pb] MapExpr.idM)
      (Circ.seq (l1Table w1 D db pb tO)
        (Circ.seq (Circ.embed db (Circ.call "gidneyAddNoCarry" [D, l1Rec w1 D cb] MapExpr.idM))
          (Circ.seq (Circ.call "mxDescending"
              [D, db, .lit 3, GExpr.sub (GExpr.add (l1Rec w1 D cb) D) (.lit 1)] MapExpr.idM)
            (Circ.seq (l1Vent w1 D pb tO (l1Rec w1 D cb))
              (Circ.seq (Circ.call "powerProductRelease"
                  [w1, ab, pb, GExpr.sub (GExpr.add (l1Rec w1 D cb) (GExpr.mul (.lit 2) D))
                    (.lit 1)] MapExpr.idM)
                (l1Copy w1 m eb ab)))))))

theorem gLoop1_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop1" = some d
      ∧ d.params = ["W1", "w1", "m", "D", "expBase", "dlogBase", "addrBase", "ppBase",
                    "tOff", "cb"]
      ∧ d.body = Circ.forRange "j" (.lit 0) (.var "W1")
          (l1Cell (.var "w1") (.var "m") (.var "D") (.var "expBase") (.var "dlogBase")
            (.var "addrBase") (.var "ppBase") (.var "tOff") (.var "cb")) :=
  ⟨_, rfl, rfl, rfl⟩

/-- trip `j`: one `lookupPP`, one `gidneyAddNoCarry(D)`, one `mxDescending(D)` and TWO
    `cxCascade(min(w1, m − j·w1))`.  `D − 1` and `14D − 15` are ℕ-monus; `2 ≤ D` (the block's own
    `requires`) is what makes both the additive numbers the circuit produces. -/
def l1Trip (w1 m D tv : Nat) (tb : Nat → Nat) (j : Nat) : Cost :=
  { t     := 7 * ((2 ^ w1 - w1 - 1) + (D - 1))
  , toff  := (2 ^ w1 - w1 - 1) + (D - 1)
  , cliff := 2 * min w1 (m - j * w1) + (lookupPPCost w1 D (tv + j * 2 ^ w1) tb).cliff
             + (14 * D - 15) + 2 * D + cxTableN w1 D (tv + j * 2 ^ w1) tb
  , meas  := (2 ^ w1 - w1 - 1) + (2 * D - 1) }

def l1Total (W1 w1 m D tv : Nat) (tb : Nat → Nat) : Cost :=
  { t     := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).t
  , toff  := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff
  , cliff := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).cliff
  , rot   := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).rot
  , meas  := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).meas }

/-- the inline ANF table of `gLoop1` (the cube offset is an expression in the trip variable) -/
theorem gLoop1_table_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (av Wv tv dbv pbv : Nat) (tb : Nat → Nat) (toE : GExpr)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hto : ∀ x y : Nat, toE.eval (("jOut", y) :: ("S", x) :: eenv) aenv = tv) :
    (elabAt gGadgets aenv (f + 3) eenv
        (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
          (Circ.forRange "jOut" (.lit 0) (.lit Wv)
            (Circ.ite
              (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S"))) (.var "jOut"))
              (Circ.CX (GExpr.add (.lit pbv) (.var "S"))
                (GExpr.add (.lit dbv) (GExpr.mul (.lit 3) (.var "jOut"))))
              Circ.skip)))).costN? 0 lenv aenv
      = some { cliff := cxTableN av Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 2) eenv "S" (.lit 0)
    (GExpr.pow (.lit 2) (.lit av)) _
    (fun s => ({ cliff := popCount (tb (tv + s)) Wv } : Cost)) (2 ^ av)
    (by simp [nexpr_eval]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) "jOut" (.lit 0) (.lit Wv) _
      (gMaskCell (tb (tv + s))) Wv (by simp [nexpr_eval]) ?_) ?_
    · intro j _
      by_cases hb : (tb (tv + s)).testBit j
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv
                + j) :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = true := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        rw [FormalRV.QParam.elab_ite_true gGadgets aenv f _ hq, gMaskCell, if_pos hb]
        cases f with
        | zero => rfl
        | succ g => exact cost_elab_CX lenv _ g _ _
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv
                + j) :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = false := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        rw [FormalRV.QParam.elab_ite_false gGadgets aenv f _ hq, gMaskCell, if_neg hb]
        cases f with
        | zero => rfl
        | succ g => rfl
    · congr 1
      simp only [gMaskCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simpa using FormalRV.QParamSpec.BasisRail.sum_testBit_eq_popCount (tb (tv + s)) Wv
  · congr 1
    simp [cxTableN]

/-- the vent of `gLoop1`: one `Z` per table `CX`, under the readout record -/
theorem gLoop1_vent_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (av Wv tv pbv : Nat) (tb : Nat → Nat) (toE recE : GExpr)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hto : ∀ x y : Nat, toE.eval (("S", y) :: ("b", x) :: eenv) aenv = tv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.forRange "b" (.lit 0) (.lit Wv)
          (Circ.cif recE
            (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
              (Circ.ite
                (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S"))) (.var "b"))
                (Circ.Rz (GExpr.add (.lit pbv) (.var "S")) (.lit 0))
                Circ.skip))))).costN? 0 lenv aenv
      = some { cliff := cxTableN av Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 3) eenv "b" (.lit 0) (.lit Wv) _
    (fun b => ({ cliff := ∑ s ∈ Finset.range (2 ^ av),
      (if (tb (tv + s)).testBit b then 1 else 0) } : Cost)) Wv
    (by simp [nexpr_eval]) ?_) ?_
  · intro b _
    rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_cif]
    show (elabAt gGadgets aenv (f + 2) (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv)
      (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
        (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S"))) (.var "b"))
          (Circ.Rz (GExpr.add (.lit pbv) (.var "S")) (.lit 0)) Circ.skip))).costN?
            0 lenv aenv = _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) "S" (.lit 0)
      (GExpr.pow (.lit 2) (.lit av)) _
      (fun s => gMaskCell (tb (tv + s)) b) (2 ^ av) (by simp [nexpr_eval]) ?_) ?_
    · intro s _
      by_cases hb : (tb (tv + s)).testBit b
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "b")).eval
              (("S", (GExpr.lit 0).eval (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv
                + s) :: ("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv = true := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        show _ = some (gMaskCell (tb (tv + s)) b)
        rw [FormalRV.QParam.elab_ite_true gGadgets aenv f _ hq, gMaskCell, if_pos hb]
        cases f with
        | zero => rfl
        | succ g => rfl
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "b")).eval
              (("S", (GExpr.lit 0).eval (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv
                + s) :: ("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv = false := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        show _ = some (gMaskCell (tb (tv + s)) b)
        rw [FormalRV.QParam.elab_ite_false gGadgets aenv f _ hq, gMaskCell, if_neg hb]
        cases f with
        | zero => rfl
        | succ g => rfl
    · congr 1
      simp only [gMaskCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      and_intros <;> first | rfl | simp
  · congr 1
    have hsum : ∑ b ∈ Finset.range Wv, ∑ s ∈ Finset.range (2 ^ av),
        (if (tb (tv + s)).testBit b then 1 else 0) =
        ∑ s ∈ Finset.range (2 ^ av), popCount (tb (tv + s)) Wv := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _ => FormalRV.QParamSpec.BasisRail.sum_testBit_eq_popCount (tb (tv + s)) Wv)
    simp only [Cost.mk.injEq, cxTableN]
    and_intros <;> first | exact hsum | simp

set_option maxHeartbeats 1000000 in
theorem gLoop1_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (W1E w1E mE DE ebE dbE abE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hW1E : W1E.eval eenv aenv = W1v) (hw1E : w1E.eval eenv aenv = w1v)
    (hmE : mE.eval eenv aenv = mv) (hDE : DE.eval eenv aenv = Dv)
    (htE : tE.eval eenv aenv = tv) (hw1 : 1 ≤ w1v) (hD : 2 ≤ Dv) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gLoop1" [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] mm)).costN?
          0 lenv aenv
      = some (l1Total W1v w1v mv Dv tv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop1_defines
  have hsub : d.body.substE (d.params.zip
      ([W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (W1E.eval eenv aenv))
          (l1Cell (.lit (w1E.eval eenv aenv)) (.lit (mE.eval eenv aenv))
            (.lit (DE.eval eenv aenv)) (.lit (ebE.eval eenv aenv)) (.lit (dbE.eval eenv aenv))
            (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
            (.lit (cbE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 22) hfind
    [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] hm (by decide) hsub
    (l1Trip w1v mv Dv tv tb) W1v ?_ ?_) rfl
  · show W1E.eval eenv aenv - 0 = W1v
    rw [hW1E]; omega
  · intro k _
    rw [hw1E, hmE, hDE, htE]
    have hmin : (GExpr.ifLt (.lit w1v) (GExpr.sub (.lit mv) (GExpr.mul (.var "j") (.lit w1v)))
          (.lit w1v) (GExpr.sub (.lit mv) (GExpr.mul (.var "j") (.lit w1v)))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = min w1v (mv - k * w1v) := by
      simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.getD_some, Nat.zero_add]
      rcases Nat.lt_or_ge w1v (mv - k * w1v) with h | h
      · rw [if_pos h]; omega
      · rw [if_neg (by omega)]; omega
    have hcube1 : ∀ x y : Nat, (l1Cube (.lit w1v) (.lit tv)).eval
        (("jOut", y) :: ("S", x) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 ^ w1v := by
      intro x y
      simp [l1Cube, nexpr_eval]
    have hcube2 : ∀ x y : Nat, (l1Cube (.lit w1v) (.lit tv)).eval
        (("S", y) :: ("b", x) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 ^ w1v := by
      intro x y
      simp [l1Cube, nexpr_eval]
    -- the spine spends one fuel per `seq` level: copy `f+21`, power product `f+20`, table
    -- `f+19`, the placed adder `f+18` (its body `f+17`), readout `f+17`, vent `f+16`, release
    -- `f+15`, uncopy `f+15`
    rw [l1Cell]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost _ lenv (f + 18) _ _ _ _ _ MapExpr.idM rfl
        (min w1v (mv - k * w1v)) hmin)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (gPowerProduct_elab_cost _ lenv (f + 13) _ _ _ MapExpr.idM rfl w1v ?_ hw1)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (gLoop1_table_cost _ lenv (f + 16) w1v Dv (tv + k * 2 ^ w1v) (dbE.eval eenv aenv)
            (pbE.eval eenv aenv) tb _ haenv hcube1)
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (cost_embed _ lenv (f + 17) _ _ _
              (gidneyAddNoCarry_elab_cost _ lenv f _ _ MapExpr.idM rfl (Dv - 2) ?_))
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
              (mxDescending_elab_cost _ lenv (f + 10) _ _ _ _ MapExpr.idM rfl Dv ?_)
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                (gLoop1_vent_cost _ lenv (f + 12) w1v Dv (tv + k * 2 ^ w1v)
                  (pbE.eval eenv aenv) tb _ _ haenv hcube2)
                (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                  (gPowerProductRelease_elab_cost _ lenv (f + 2) _ _ _ _ MapExpr.idM rfl
                    w1v ?_)
                  (cxCascade_elab_cost _ lenv (f + 12) _ _ _ _ _ MapExpr.idM rfl
                    (min w1v (mv - k * w1v)) hmin)))))))) ?_
    · show (GExpr.lit w1v).eval _ aenv = w1v
      rfl
    · show (GExpr.lit Dv).eval _ aenv = Dv - 2 + 2
      simp only [nexpr_eval]; omega
    · show (GExpr.lit Dv).eval _ aenv = Dv
      rfl
    · show (GExpr.lit w1v).eval _ aenv = w1v
      rfl
    · congr 1
      have hlk : w1v < 2 ^ w1v := (Nat.lt_two_pow_self (n := w1v))
      simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l1Trip, cxCascadeCost,
        mxDescCost, lookupPPCost, ppCost, ppRelCost, Cost.mk.injEq]
      refine ⟨by omega, by omega, by omega, trivial, by omega⟩

/-! ### §21c The spec half — three lines, one of them a `Σ` over `cliffLk`

**THE `min`'s SECOND ARGUMENT IS THE MONUS TRAP, AND THE BLOCK'S OWN `requires` IS WHAT SHUTS
IT.**  `SExpr.evalF` subtracts in ℂ, so `m − j·w1` may be NEGATIVE there while ℕ clamps it to `0`;
`min` then reads two different numbers.  `requires W1·w1 < m + w1` gives `(W1−1)·w1 < m`, so on
every LIVE trip `j < W1` we have `j·w1 < m` and the two agree.  Measured, not waved: `l1_trip_lt`
below is that step, and it is the ONLY place `hm2` is spent. -/

noncomputable def gCtxL1 (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("W1", W1), ("w1", w1), ("m", m), ("D", D), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL1_vars (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) :
    (gCtxL1 dim W1 w1 m D tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("W1", ((W1 : ℕ) : ℂ)), ("w1", ((w1 : ℕ) : ℂ))
      , ("m", ((m : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL1_arr (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL1 dim W1 w1 m D tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL1]

/-- **EVERY LIVE TRIP IS INSIDE THE WINDOW.**  `j < W1` and `W1·w1 < m + w1` give `j·w1 < m`,
    which is what makes the ℂ subtraction inside the `min` non-negative. -/
theorem l1_trip_lt (W1 w1 m j : Nat) (hm2 : W1 * w1 < m + w1) (hj : j < W1) : j * w1 ≤ m := by
  have h : (j + 1) * w1 ≤ W1 * w1 := Nat.mul_le_mul_right w1 hj
  have h2 : (j + 1) * w1 = j * w1 + w1 := by ring
  omega

theorem gToffL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL1") = some ("toffL1", d)
      ∧ d.params = ["WW", "wW", "DW"]
      ∧ d.body = SExpr.mul (.var "WW")
          (SExpr.sub (SExpr.add (SExpr.app "toffLk" [.var "wW"]) (.var "DW")) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL1") = some ("measL1", d)
      ∧ d.params = ["WW", "wW", "DW"]
      ∧ d.body = SExpr.mul (.var "WW")
          (SExpr.sub
            (SExpr.add (SExpr.app "toffLk" [.var "wW"]) (SExpr.mul (.lit 2) (.var "DW")))
            (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL1") = some ("cliffL1", d)
      ∧ d.params = ["WW", "wW", "mW", "DW", "tOff"]
      ∧ d.body = SExpr.sum "j" (.var "WW")
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.mul (.lit 2)
                    (SExpr.min (.var "wW")
                      (SExpr.sub (.var "mW") (SExpr.mul (.var "j") (.var "wW")))))
                  (SExpr.app "cliffLk"
                    [.var "wW", .var "DW",
                     SExpr.add (.var "tOff")
                       (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "wW")))]))
                (SExpr.app "cliffAdd" [.var "DW"]))
              (SExpr.mul (.lit 2) (.var "DW")))
            (SExpr.app "cxTable"
              [.var "wW", .var "DW",
               SExpr.add (.var "tOff")
                 (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "wW")))])) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem toffL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "toffL1" [.var "W1", .var "w1", .var "D"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL1_lookup
  have hlk : w1 < 2 ^ w1 := (Nat.lt_two_pow_self (n := w1))
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) "toffL1" "toffL1"
        [SExpr.var "W1", SExpr.var "w1", SExpr.var "D"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL1 dim W1 w1 m D tv tb with vars :=
      (["WW", "wW", "DW"].zip ([SExpr.var "W1", SExpr.var "w1", SExpr.var "D"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) e)))
        ++ (gCtxL1 dim W1 w1 m D tv tb).vars } with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  rw [evalF_mul_nat gDefs 63 c1 _ _ W1 (2 ^ w1 - w1 - 1 + D - 1)
      (by rw [evalF_var_any, hW])
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1 + D) 1 (by omega)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1) D
          (toffLk_app_value 62 c1 _ w1 (by rw [evalF_var_any, hw]))
          (by rw [evalF_var_any, hDv]))
        (evalF_lit_any _ _ _ _))]
  congr 1
  simp only [l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem measL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "measL1" [.var "W1", .var "w1", .var "D"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL1_lookup
  have hlk : w1 < 2 ^ w1 := (Nat.lt_two_pow_self (n := w1))
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) "measL1" "measL1"
        [SExpr.var "W1", SExpr.var "w1", SExpr.var "D"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL1 dim W1 w1 m D tv tb with vars :=
      (["WW", "wW", "DW"].zip ([SExpr.var "W1", SExpr.var "w1", SExpr.var "D"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) e)))
        ++ (gCtxL1 dim W1 w1 m D tv tb).vars } with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  rw [evalF_mul_nat gDefs 63 c1 _ _ W1 (2 ^ w1 - w1 - 1 + 2 * D - 1)
      (by rw [evalF_var_any, hW])
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1 + 2 * D) 1 (by omega)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1) (2 * D)
          (toffLk_app_value 62 c1 _ w1 (by rw [evalF_var_any, hw]))
          (evalF_mul_nat gDefs 63 c1 _ _ 2 D (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hDv])))
        (evalF_lit_any _ _ _ _))]
  congr 1
  simp only [l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem cliffL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 2 ≤ D)
    (hm2 : W1 * w1 < m + w1) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL1_lookup
  set c0 : Ctx := gCtxL1 dim W1 w1 m D tv tb with hc0
  set c1 : Ctx := calleeCtx gDefs 63 c0 d
    [SExpr.var "W1", SExpr.var "w1", SExpr.var "m", SExpr.var "D", SExpr.var "tOff"] with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hmv : c1.lookupVar "mW" = ((m : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have htv : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact gCtxL1_arr dim W1 w1 m D tv tb
  refine Eq.trans (evalF_app_sum_nat gDefs 63 c0 "cliffL1" "cliffL1" _ d "j" _ _
    W1 (fun j => (l1Trip w1 m D tv tb j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW]
    exact toN_natCast _
  · intro i hi
    have hlt : i * w1 ≤ m := l1_trip_lt W1 w1 m i hm2 hi
    set c2 : Ctx := c1.withVar "j" ((i : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw]; simp [Ctx.lookupVar]
    have hm2' : c2.lookupVar "mW" = ((m : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmv]; simp [Ctx.lookupVar]
    have hD2 : c2.lookupVar "DW" = ((D : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hDv]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← htv]; simp [Ctx.lookupVar]
    have hj2 : c2.lookupVar "j" = ((i : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
    rw [evalF_add_nat gDefs 63 c2 _ _
        (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff
          + (14 * D - 15) + 2 * D) (cxTableN w1 D (tv + i * 2 ^ w1) tb)
        (evalF_add_nat gDefs 63 c2 _ _
          (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff
            + (14 * D - 15)) (2 * D)
          (evalF_add_nat gDefs 63 c2 _ _
            (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff)
            (14 * D - 15)
            (evalF_add_nat gDefs 63 c2 _ _ (2 * min w1 (m - i * w1))
              ((lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff)
              (evalF_mul_nat gDefs 63 c2 _ _ 2 (min w1 (m - i * w1)) (evalF_lit_any _ _ _ _)
                (evalF_min_nat gDefs 63 c2 _ _ w1 (m - i * w1) (by rw [evalF_var_any, hw2])
                  (evalF_sub_nat gDefs 63 c2 _ _ m (i * w1) hlt (by rw [evalF_var_any, hm2'])
                    (evalF_mul_nat gDefs 63 c2 _ _ i w1 (by rw [evalF_var_any, hj2])
                      (by rw [evalF_var_any, hw2])))))
              (cliffLk_app_value 59 c2 _ _ _ w1 D (tv + i * 2 ^ w1) tb harr2
                (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2])
                (evalF_add_nat gDefs 62 c2 _ _ tv (i * 2 ^ w1) (by rw [evalF_var_any, ht2])
                  (evalF_mul_nat gDefs 62 c2 _ _ i (2 ^ w1) (by rw [evalF_var_any, hj2])
                    (FormalRV.QParamSpec.BasisRail.valN_pow gDefs 62 c2 _ _ 2 w1 (evalF_lit_any _ _ _ _)
                      (by rw [evalF_var_any, hw2]))))))
            (cliffAdd_app_value 62 c2 _ D (by rw [evalF_var_any, hD2]) (by omega)))
          (evalF_mul_nat gDefs 63 c2 _ _ 2 D (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hD2])))
        (cxTable_app_value 60 c2 _ _ _ w1 D (tv + i * 2 ^ w1) tb harr2
          (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2])
          (evalF_add_nat gDefs 62 c2 _ _ tv (i * 2 ^ w1) (by rw [evalF_var_any, ht2])
            (evalF_mul_nat gDefs 62 c2 _ _ i (2 ^ w1) (by rw [evalF_var_any, hj2])
              (FormalRV.QParamSpec.BasisRail.valN_pow gDefs 62 c2 _ _ 2 w1 (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw2])))))]
    congr 1

/-! ### §21d The fifteenth column, welded -/

theorem gLoop1_resource_is_the_parse :
    gL1Req.resource =
      [ (ResKey.toffoli, .app "toffL1" [.var "W1", .var "w1", .var "D"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL1" [.var "W1", .var "w1", .var "D"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL1" [.var "W1", .var "w1", .var "D"])
      , (ResKey.clifford,
          .app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"]) ] := rfl

/-- the `t:` line is `7 × toffoli`, and the CIRCUIT's `t` is `7 ×` its own Toffolis TRIP BY TRIP,
    so the two meet only after `Finset.mul_sum`. -/
theorem l1_t_is_seven_toff (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).t
      = 7 * ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [l1Trip])

theorem l1_rot_zero (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).rot = 0 := by
  simp [l1Trip]

theorem gLoop1_R_count_parsed (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 2 ≤ D)
    (hm2 : W1 * w1 < m + w1) :
    specCostOK gL1Req gDefs 64 (gCtxL1 dim W1 w1 m D tv tb) (l1Total W1 w1 m D tv tb) := by
  intro key val hmem
  rw [gLoop1_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).toff)
      (toffL1_evalF dim W1 w1 m D tv tb (by omega))
  · refine toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL1_evalF dim W1 w1 m D tv tb (by omega))]
    exact congrArg _ (l1_t_is_seven_toff W1 w1 m D tv tb).symm
  · refine toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l1_rot_zero W1 w1 m D tv tb).symm
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).meas)
      (measL1_evalF dim W1 w1 m D tv tb (by omega))
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).cliff)
      (cliffL1_evalF dim W1 w1 m D tv tb hD hm2)

/-- **`gLoop1`'s COLUMN HOLDS** — five keys, all five constrained, at a REAL table on both
    channels.  `W1*w1 < m + w1` is spent on the SPEC half only (`l1_trip_lt`); the circuit half
    needs no window hypothesis at all, because ℕ-monus IS what the circuit computes. -/
theorem gLoop1_R_count_parsed_holds (dim W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (W1E w1E mE DE ebE dbE abE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hW1E : W1E.eval env [("Tanf", tb)] = W1v) (hw1E : w1E.eval env [("Tanf", tb)] = w1v)
    (hmE : mE.eval env [("Tanf", tb)] = mv) (hDE : DE.eval env [("Tanf", tb)] = Dv)
    (htE : tE.eval env [("Tanf", tb)] = tv)
    (hw1 : 1 ≤ w1v) (hD : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 24) env
        (Circ.call "gLoop1" [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] mm))
      gL1Req gDefs 64 (gCtxL1 dim W1v w1v mv Dv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop1_elab_cost env env off W1E w1E mE DE ebE dbE abE pbE tE cbE mm hm
      W1v w1v mv Dv tv tb haenv hW1E hw1E hmE hDE htE hw1 hD)
    (gLoop1_R_count_parsed dim W1v w1v mv Dv tv tb hD hm2)

/-- A witness for the resource column only, at a nonconstant ANF table.
`SpecCost` does not assert the semantic precondition. In particular, the historical
`cb = 0` call below is not admitted by the semantic record-separation guard.
Use a separate source-guard witness to claim semantic admissibility. -/
theorem gLoop1_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 24) []
        (Circ.call "gLoop1"
          [.lit 2, .lit 2, .lit 4, .lit 3, .lit 0, .lit 4, .lit 13, .lit 15, .lit 0, .lit 0]
          MapExpr.idM))
      gL1Req gDefs 64 (gCtxL1 128 2 2 4 3 0 (fun i => i)) :=
  gLoop1_R_count_parsed_holds 128 2 2 4 3 0 (fun i => i) [] 0
    (.lit 2) (.lit 2) (.lit 4) (.lit 3) (.lit 0) (.lit 4) (.lit 13) (.lit 15) (.lit 0) (.lit 0)
    MapExpr.idM rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- …and the witness prices to the number MEASURED on the elaborate
    (`scripts/ProbeG25Loop1Body.lean`, before repair A: `t 42, toff 6, cliff 108, meas 12`; the
    vent adds one `Z` per table `CX`, `4 + 8 = 12`): `t 42, toff 6, cliff 120, meas 12`.  The
    `120` is `56 + 64` — the two trips DIFFER, because trip `1` reads table rows `4..7` where
    trip `0` reads `0..3`.  A table-blind column would have made them equal. -/
theorem gLoop1_witness_cost_is_nonzero :
    l1Total 2 2 4 3 0 (fun i => i) = { t := 42, toff := 6, cliff := 120, meas := 12 }
  ∧ (l1Trip 2 4 3 0 (fun i => i) 0).cliff = 56
  ∧ (l1Trip 2 4 3 0 (fun i => i) 1).cliff = 64 := by
  refine ⟨?_, by simp [l1Trip, lookupPPCost, cxTableN]; decide,
    by simp [l1Trip, lookupPPCost, cxTableN]; decide⟩
  simp only [l1Total, l1Trip, lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- THE TABLE IS LOAD-BEARING ONE LEVEL UP TOO — with the empty table the two trips COLLAPSE to
    the same number and the total drops by `2 · Σ_{s<8} popCount(s, 3) = 24`. -/
theorem gLoop1_column_is_not_table_blind :
    (l1Total 2 2 4 3 0 (fun i => i)).cliff = 120
  ∧ (l1Total 2 2 4 3 0 (fun _ => 0)).cliff = 96
  ∧ (l1Trip 2 4 3 0 (fun _ => 0) 0).cliff = (l1Trip 2 4 3 0 (fun _ => 0) 1).cliff
  ∧ (l1Trip 2 4 3 0 (fun i => i) 0).cliff ≠ (l1Trip 2 4 3 0 (fun i => i) 1).cliff := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [l1Total, l1Trip, lookupPPCost, cxTableN] <;> decide

theorem gLoop1_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop1"
        [.lit 2, .lit 2, .lit 4, .lit 3, .lit 0, .lit 4, .lit 13, .lit 15, .lit 0, .lit 0]
        MapExpr.idM) = none :=
  rfl

end FormalRV.Audit.Gidney2025.ResourceProof
