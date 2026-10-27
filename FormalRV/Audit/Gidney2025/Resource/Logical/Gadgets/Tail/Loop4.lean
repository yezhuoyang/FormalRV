import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail.TailAfterPrimes

/-!
# Gidney2025 resource proof: `gLoop4`

The column of `gLoop4`, a loop of `gLoop4Step` calls whose cost is summed: the cell and its total
(`l4Cell`, `l4Total`), the circuit half (`gLoop4_elab_cost`), the spec half with two products and
one `Σ` (`toffL4_app_value`, `measL4_app_value`, `cliffL4_app_value`), the weld
(`gLoop4_R_count_parsed_holds`) and the controls (`gLoop4_column_is_satisfiable`,
`gLoop4_column_reads_Tanf_not_Tbar`, `gLoop4_unelaborated_call_refuses_to_price`).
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

/-! ## §28 `gLoop4` — THE TWENTIETH COLUMN, AND `gLoop4Step` SUMMED

**THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25):
`--only gLoop4 --pin W4=2,ell=2,f=21,trunc=2000000,P=1` → **AGREES**, `3 tried / 0 DISCARDED /
0 undecidable / 3 kept` at `w4 = 2, 3, 4`, all five keys, every point GROUND and fuel-stable.

THE PIN IS NOT COSMETIC.  `gLoop4`'s `requires` carries `trunc ≤ 2^f` AND
`P·W4·(Mtrunc(765770679491,20) − 1) < trunc`.  With `Mtrunc − 1 = 730294` and `W4 = P = 1·2`, the
second forces `trunc > 1460588` and the first then forces `f ≥ 21` — which is why the anti-vacuity
point below is at `f = 21` and not at `gLoop4Step`'s `f = 2`.  `gLoop4Step` has no `trunc ≤ 2^f`
conjunct; its parent does.

ONE STATEMENT, and §25/§26 already price it.  This column is `cost_call_forRange_sum_bdd` over
`gLoop4Step` and NOTHING ELSE — no new rule, no new induction. -/

/-- the parsed cell of `gLoop4`, as a function of the nine argument expressions it mentions.
    `W4` does NOT appear in the cell — it is the trip COUNT and nothing else, exactly as `W1` is
    absent from `l1Cell`. -/
def l4Cell (w4 fE tr rb ab ad pb tO cb : GExpr) : Circ :=
  Circ.call "gLoop4Step"
    [w4, fE, tr, rb, ab, ad, pb, .var "j",
     GExpr.add tO (GExpr.mul (GExpr.mul (.var "j") (.lit 2)) (GExpr.pow (.lit 2) w4)),
     GExpr.add cb (GExpr.mul (.var "j")
       (GExpr.sub
         (GExpr.add
           (GExpr.add
             (GExpr.add (GExpr.mul (.lit 2) (GExpr.sub (GExpr.pow (.lit 2) w4) w4))
               (GExpr.mul (.lit 5) fE))
             (GExpr.pow (.lit 2) (GExpr.div w4 (.lit 2))))
           (GExpr.pow (.lit 2) (GExpr.sub w4 (GExpr.div w4 (.lit 2)))))
         w4))]
    MapExpr.idM

theorem gLoop4_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4" = some d
      ∧ d.params = ["w4", "W4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase",
                    "tOff", "cb"]
      ∧ d.body = Circ.forRange "j" (.lit 0) (.var "W4")
          (l4Cell (.var "w4") (.var "f") (.var "trunc") (.var "resBase") (.var "accBase")
            (.var "addrBase") (.var "ppBase") (.var "tOff") (.var "cb")) :=
  ⟨_, rfl, rfl, rfl⟩

/-- trip `j` is `gLoop4Step` at cube `tOff + j·2·2^w4`.  `toff`, `t` and `meas` do NOT depend
    on the cube, so those three collapse to a product; `cliff` reads both tables THROUGH the cube
    and does not. -/
def l4Trip (w4 e trv tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) : Cost :=
  l4StepCost w4 e (tOff + j * 2 * 2 ^ w4) trv tanf tbar

def l4Total (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).t
  , toff  := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).toff
  , cliff := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).cliff
  , rot   := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).rot
  , meas  := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).meas }

theorem l4Total_toff_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).toff
      = W4 * (2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4) := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem l4Total_meas_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).meas
      = W4 * (2 * (2 ^ w4 - w4 - 1) + 5 * (e + 1) + 4 + toffVentN w4) := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem l4Total_t_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).t
      = 7 * (l4Total w4 W4 e trv tOff tanf tbar).toff := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l4Total_rot_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).rot = 0 := by
  simp [l4Total, l4Trip, l4StepCost]

set_option maxHeartbeats 1000000 in
/-- **`gLoop4`'s CIRCUIT HALF.**  FUEL FLOOR FROM THE PARSE:
`cost_call_forRange_sum_bdd` concludes at `F + 2` with the cell at `F`, and the cell is a single
`gLoop4Step` call demanding `+32` — so `F = f + 32` and the column sits at `f + 34`.  There is no
`⨾` spine here at all, which is why the floor is the cell's demand plus exactly the two peels
(the call and the `for`) and not more. -/
theorem gLoop4_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE W4E fE trE rbE abE adE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w4v W4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w4v) (hW4E : W4E.eval eenv aenv = W4v)
    (hfE : fE.eval eenv aenv = e + 1) (htrE : trE.eval eenv aenv = trv)
    (htE : tE.eval eenv aenv = tv) (hw : 2 ≤ w4v) :
    -- f+34 -> f+38 (2026-09-01): its trip cell is `gLoop4Step_elab_cost`, whose fuel rose by four
    --   when the artifact flattened a `@ shift(accBase):` block into five spine links.
    (elabAt gGadgets aenv (f + 38) eenv
        (Circ.call "gLoop4" [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] mm)).costN?
          0 lenv aenv
      = some (l4Total w4v W4v e trv tv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop4_defines
  have hsub : d.body.substE (d.params.zip
      ([wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (W4E.eval eenv aenv))
          (l4Cell (.lit (wE.eval eenv aenv)) (.lit (fE.eval eenv aenv))
            (.lit (trE.eval eenv aenv)) (.lit (rbE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
            (.lit (adE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
            (.lit (cbE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 36) hfind
    [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] hm (by decide) hsub
    (l4Trip w4v e trv tv tanf tbar) W4v ?_ ?_) rfl
  · show W4E.eval eenv aenv - 0 = W4v
    rw [hW4E]; omega
  · intro k _
    have hcube : (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.mul (GExpr.mul (.var "j") (.lit 2))
            (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv))))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 * 2 ^ w4v := by
      simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.getD_some, hwE, htE, Nat.zero_add]
    rw [l4Cell]
    exact gLoop4Step_elab_cost _ lenv (f + 4) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w4v e (tv + k * 2 * 2 ^ w4v) trv tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v; simpa using hwE)
      (by show (GExpr.lit (fE.eval eenv aenv)).eval _ aenv = e + 1; simpa using hfE)
      (by show (GExpr.lit (trE.eval eenv aenv)).eval _ aenv = trv; simpa using htrE)
      hcube hw (by omega)

/-! ### §28a THE SPEC HALF — two products and one `Σ` -/

theorem gToffL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL4") = some ("toffL4", d)
      ∧ d.params = ["wW", "WF", "fW"]
      ∧ d.body = SExpr.mul (.var "WF") (SExpr.app "toffL4Step" [.var "wW", .var "fW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL4") = some ("measL4", d)
      ∧ d.params = ["wW", "WF", "fW"]
      ∧ d.body = SExpr.mul (.var "WF") (SExpr.app "measL4Step" [.var "wW", .var "fW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL4") = some ("cliffL4", d)
      ∧ d.params = ["wW", "WF", "fW", "tr", "tOff"]
      ∧ d.body = SExpr.sum "j" (.var "WF")
          (SExpr.app "cliffL4Step"
            [.var "wW", .var "fW", .var "tr",
             SExpr.add (.var "tOff")
               (SExpr.mul (SExpr.mul (.var "j") (.lit 2)) (SExpr.pow (.lit 2) (.var "wW")))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffL4_app_value (F : Nat) (c : Ctx) (wE WE fE : SExpr) (wv Wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 3) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "toffL4" [wE, WE, fE])
      = ((Wv * (2 * (2 ^ wv - wv - 1) + 3 * fv + 1 + toffVentN wv) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL4_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffL4" "toffL4" [wE, WE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WF", "fW"].zip ([wE, WE, fE].map
        (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_mul_nat gDefs (F + 3) c1 _ _ Wv _ (by rw [evalF_var_any, hW1])
    (toffL4Step_app_value F c1 _ _ wv fv (by rw [evalF_var_any, hw1])
      (by rw [evalF_var_any, hf1]))

theorem measL4_app_value (F : Nat) (c : Ctx) (wE WE fE : SExpr) (wv Wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 3) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "measL4" [wE, WE, fE])
      = ((Wv * (2 * (2 ^ wv - wv - 1) + 5 * fv + 4 + toffVentN wv) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL4_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measL4" "measL4" [wE, WE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WF", "fW"].zip ([wE, WE, fE].map
        (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_mul_nat gDefs (F + 3) c1 _ _ Wv _ (by rw [evalF_var_any, hW1])
    (measL4Step_app_value F c1 _ _ wv fv (by rw [evalF_var_any, hw1])
      (by rw [evalF_var_any, hf1]))

set_option maxHeartbeats 1000000 in
/-- `cliffL4` — the `Σ` whose cell moves BOTH tables, through the cube `tOff + j·2·2^w4`.
    Written at `fW = e + 1` for the reason §26d gives: it is the block's own `1 ≤ f`, and it is
    what makes `cliffL4Step`'s two ℕ subtractions honest. -/
theorem cliffL4_app_value (F : Nat) (c : Ctx) (wE WE fE trE tE : SExpr)
    (wv Wv e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 5) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 5) c fE = (((e + 1 : ℕ)) : ℂ))
    (htr : SExpr.evalF gDefs (F + 5) c trE = ((trv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "cliffL4" [wE, WE, fE, trE, tE])
      = ((∑ j ∈ Finset.range Wv, (l4Trip wv e trv tv tanf tbar j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL4_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 5) c d [wE, WE, fE, trE, tE] with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hf]
  have htr1 : c1.lookupVar "tr" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, htr]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 5) c "cliffL4" "cliffL4" _ d "j" _ _
    Wv (fun j => (l4Trip wv e trv tv tanf tbar j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW1]
    exact toN_of_natCast _
  · intro i _
    have hc2eq : (calleeCtx gDefs (F + 5) c d [wE, WE, fE, trE, tE]).withVar "j" ((i : ℕ) : ℂ)
        = c1.withVar "j" ((i : ℕ) : ℂ) := by rw [hc1]
    rw [hc2eq]
    have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "wW" = ((wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hf2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [Ctx.withVar]; rw [← hf1]; simp [Ctx.lookupVar]
    have htr2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tr" = ((trv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← htr1]; simp [Ctx.lookupVar]
    have ht2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hanf2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tanf" j
        = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
    have hbar2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tbar" j
        = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
    exact cliffL4Step_app_value F _ _ _ _ _ wv e trv (tv + i * 2 * 2 ^ wv) tanf tbar
      hanf2 hbar2 (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hf2])
      (by rw [evalF_var_any, htr2])
      (evalF_add_nat gDefs (F + 4) _ _ _ tv (i * 2 * 2 ^ wv) (by rw [evalF_var_any, ht2])
        (evalF_mul_nat gDefs (F + 4) _ _ _ (i * 2) (2 ^ wv)
          (evalF_mul_nat gDefs (F + 4) _ _ _ i 2 (by rw [evalF_var_any, hj2])
            (evalF_lit_any _ _ _ _))
          (evalF_pow_nat gDefs (F + 4) _ _ _ 2 wv (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw2]))))

/-! ### §28b **THE TWENTIETH COLUMN, WELDED** -/

noncomputable def gCtxL4 (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w4", w4), ("W4", W4), ("f", f), ("trunc", trunc), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxL4_vars (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w4", ((w4 : ℕ) : ℂ)), ("W4", ((W4 : ℕ) : ℂ))
      , ("f", ((f : ℕ) : ℂ)), ("trunc", ((trunc : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL4_arrs (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxL4]

theorem look_L4w (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "w4" = ((w4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4W (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "W4" = ((W4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4f (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "f" = ((f : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4tr (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "trunc" = ((trunc : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4t (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

qparmspec_def gL4Req from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop4"

theorem gLoop4_resource_is_the_parse :
    gL4Req.resource =
      [ (ResKey.toffoli, .app "toffL4" [.var "w4", .var "W4", .var "f"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL4" [.var "w4", .var "W4", .var "f"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL4" [.var "w4", .var "W4", .var "f"])
      , (ResKey.clifford,
          .app "cliffL4" [.var "w4", .var "W4", .var "f", .var "trunc", .var "tOff"]) ] := rfl

/-- FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED, and — as in §26g — **no hypothesis at all on
    the SPEC side**.  Writing `f = e + 1` is what buys that. -/
theorem gLoop4_R_count_parsed (dim w4 W4 e trv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gL4Req gDefs 64 (gCtxL4 dim w4 W4 (e + 1) trv tv tanf tbar)
      (l4Total w4 W4 e trv tv tanf tbar) := by
  intro key val hmem
  rw [gLoop4_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64 (gCtxL4 dim w4 W4 (e + 1) trv tv tanf tbar)
      (.app "toffL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4 W4 e trv tv tanf tbar).toff : ℕ) : ℂ) := by
    rw [l4Total_toff_eq]
    exact toffL4_app_value 60 _ _ _ _ w4 W4 (e + 1)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f])
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff, l4Total_t_eq]
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).rot) ?_
    rw [evalF_lit_any, l4Total_rot_eq]
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).meas) ?_
    rw [l4Total_meas_eq]
    exact measL4_app_value 60 _ _ _ _ w4 W4 (e + 1)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f])
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).cliff) ?_
    exact cliffL4_app_value 58 _ _ _ _ _ _ w4 W4 e trv tv tanf tbar
      (fun j => (gCtxL4_arrs dim w4 W4 (e + 1) trv tv tanf tbar j).1)
      (fun j => (gCtxL4_arrs dim w4 W4 (e + 1) trv tv tanf tbar j).2)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f]) (by rw [evalF_var_any, look_L4tr])
      (by rw [evalF_var_any, look_L4t])

/-- **`gLoop4`'s COLUMN HOLDS** — five keys, on the ELABORATED call, against a real `Tanf`
    AND a real `Tbar`.

FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only — Gidney 2025 publishes
no Clifford, T or measurement column. -/
theorem gLoop4_R_count_parsed_holds (dim w4v W4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE W4E fE trE rbE abE adE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w4v) (hW4E : W4E.eval env aenv = W4v)
    (hfE : fE.eval env aenv = e + 1) (htrE : trE.eval env aenv = trv)
    (htE : tE.eval env aenv = tv) (hw : 2 ≤ w4v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 38) env
        (Circ.call "gLoop4" [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] mm))
      gL4Req gDefs 64 (gCtxL4 dim w4v W4v (e + 1) trv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gLoop4_elab_cost env env off wE W4E fE trE rbE abE adE pbE tE cbE mm hm
      w4v W4v e trv tv tanf tbar hanf hbar hwE hW4E hfE htrE htE hw)
    (gLoop4_R_count_parsed dim w4v W4v e trv tv tanf tbar)

/-! ### §28c THE CONTROLS -/

/-- A concrete cost-column witness at sufficient fuel. `SpecCost` checks the parsed
resource expression; it does not establish the gadget's semantic `requires`. -/
theorem gLoop4_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 38) []
        (Circ.call "gLoop4"
          [.lit 4, .lit 2, .lit 21, .lit 2000000, .lit 0, .lit 16384, .lit 24576, .lit 28672,
           .lit 12288, .lit 8192] MapExpr.idM))
      gL4Req gDefs 64
      (gCtxL4 45056 4 2 21 2000000 12288
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gLoop4_R_count_parsed_holds 45056 4 2 20 2000000 12288
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 0
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 4) (.lit 2) (.lit 21) (.lit 2000000) (.lit 0) (.lit 16384) (.lit 24576) (.lit 28672)
    (.lit 12288) (.lit 8192) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

/-- The witness costs 2,468 Cliffords: the comparator repair's 3,860 (its two width-22 comparisons
each removed 44 incorrect X gates from 3,948), less the per-bit vent bands' `1584`, plus the four
parity grids' `4·48` (2026-10-09). Other resource keys are unchanged. -/
theorem gLoop4_witness_cost_is_nonzero :
    l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 1232, toff := 176, cliff := 2468, rot := 0, meas := 266 } := by
  simp only [l4Total, l4Trip, l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN,
    Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **`Tanf` IS LOAD-BEARING; `Tbar` IS NOT (2026-10-09).**  `Tanf ≡ 0` costs `96`; `Tbar ≡ 0`
    costs nothing, because each step's two phaseups are record-parity grids (`3·16` Cliffords each,
    whatever the table).  The per-bit vent bands they replaced cost `1584` at these tables. -/
theorem gLoop4_column_reads_Tanf_not_Tbar :
    (l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff
      = 2468
  ∧ (l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 2468
  ∧ (l4Total 4 2 20 2000000 12288 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 2372
  ∧ (l4Total 4 2 20 2000000 12288 (fun _ => 0) (fun _ => 0)).cliff = 2372 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [l4Total, l4Trip, l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN]
      decide

theorem gLoop4_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gLoop4"
        [.lit 4, .lit 2, .lit 21, .lit 2000000, .lit 0, .lit 16384, .lit 24576, .lit 28672,
         .lit 12288, .lit 8192] MapExpr.idM) = none :=
  rfl

#print axioms gLoop4_defines
#print axioms gLoop4_resource_is_the_parse
#print axioms gLoop4_elab_cost
#print axioms gLoop4_R_count_parsed
#print axioms gLoop4_R_count_parsed_holds
#print axioms gLoop4_column_is_satisfiable
#print axioms gLoop4_witness_cost_is_nonzero
#print axioms gLoop4_column_reads_Tanf_not_Tbar
#print axioms gLoop4_unelaborated_call_refuses_to_price
#print axioms gToffL4_lookup
#print axioms gMeasL4_lookup
#print axioms gCliffL4_lookup

end FormalRV.Audit.Gidney2025.ResourceProof
