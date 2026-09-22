-- REBUILD STAMP 2026-08-29: `70_Gidney2025.prog`'s `gLoop2`/`gUnloop2` `requires` gained
-- the record/data separation clause `dlogBase + 3*(D+2) <= cb`.  A `.prog` edit does NOT
-- invalidate this olean (lake hashes the .lean, and the listing is not a dependency), so
-- this stamp is what forces the parse to be re-read.
/-
  FormalRV.Audit.Gidney2025.Resource.Adders — §12-§16: **THE ADDER AND LOOP-2 COLUMNS.**

  * §12 the popcount pair, the adder, and `gidneyModAddBack` — the eighth column.
  * §14 `gLoop2Step` and `gUnloop2Step` — the ninth and tenth columns.
  * §15 ⚠⚠⚠ THE RAIL HOLE THAT BLOCKED EVERY REMAINING LOOP, MEASURED — and the rule that
        closed it.  Kept in full: the measurement is the evidence the fix was aimed at the real
        cause.
  * §16 `gLoop2` / `gUnloop2` — the eleventh and twelfth columns.

  Split out of `Gidney2025/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ THE `private` KEYWORD WAS DROPPED FROM 36 HELPER LEMMAS ACROSS THE LANE, AND FROM NOTHING
  ELSE.  Seventeen of them are spent across what are now module boundaries (`qft_*` by §33,
  `l2_*`/`u2_*`/`l3Total_*` by §31, `evalF_sum_fin` by §30/§31/§32/§33), and a `private` cannot
  cross one.  THE SPLIT IS WHAT MADE THOSE CROSSINGS VISIBLE — inside one 17,101-line file they
  were invisible.  Every statement and every proof is unchanged.
-/
import FormalRV.Audit.Gidney2025.Resource.Gradient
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

/-! ## §12 ★★★★★★ THE POPCOUNT PAIR, THE ADDER, AND `gidneyModAddBack` — THE EIGHTH COLUMN

★ §11 names exactly three pieces of proof work for this column and this section is all three:
the `popCountBelow` `define` through `SExpr.evalF`'s `.sum` arm (§12a), `prepMaskedP`'s bit-test
loop (§12b), and `gidneyAddNoCarry`'s TAIL-odd loop (§12c).  Nothing new is invented: the Σ arm is
`QParamEval.evalF_sum_nat`, the loop is `Grover.cost_unrollAsc_sum`, and the odd tail is one
`Finset.sum_range_succ` peel.

⚠⚠ **THE ODD CELL IS THE *LAST*, NOT THE HEAD** — `cost_unrollAsc_head_rest` (which §10c's forward
loop uses) does not apply and applying it would be a wrong-shape proof of a true-looking number.
`gRevCell` below is the varying family and `gRevCell_sum` is the peel, stated ONCE for an arbitrary
field projection `F` so that all five `Cost` keys come out of one lemma rather than five copies. -/

qparmspec_def gBackReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidneyModAddBack"

/-! ### §12a THE `define` CHAIN — `bit` UNDER `popCountBelow` UNDER `cliffBack`

⚠⚠ **THREE `.app`s DEEP, SO THE FUEL MATTERS THREE TIMES.**  `.app` is `SExpr.evalF`'s only
fuel-consuming arm, so `cliffBack(bits, p)` needs `64 = 61 + 3`.  At fuel `62` the innermost `bit`
would read as `0` and the whole line would evaluate to `14·bits + 2` — a PLAUSIBLE wrong number,
which is why the budget is written out rather than left to `decide`. -/

theorem gBit_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "bit") = some ("bit", d)
      ∧ d.params = ["e", "k"]
      ∧ d.body = SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gPopCountBelow_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "popCountBelow") = some ("popCountBelow", d)
      ∧ d.params = ["n", "a"]
      ∧ d.body = SExpr.sum "i" (.var "n") (SExpr.app "bit" [.var "a", .var "i"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ **THE ARGUMENT ORDER IS `(WIDTH, VALUE)`** — `popCountBelow(n, a)` counts the set bits of `a`
    below `n`, which is `QParamEval.popCount a n` with the arguments the OTHER way round.  Written
    out because a silently swapped pair is still a popcount and would be green on every symmetric
    test case. -/
theorem gCliffBack_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffBack") = some ("cliffBack", d)
      ∧ d.params = ["bits", "p"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.mul (.lit 2)
                (SExpr.app "popCountBelow" [SExpr.add (.var "bits") (.lit 1), .var "p"]))
              (SExpr.mul (.lit 14) (.var "bits")))
            (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gBit_app_value (F : Nat) (c : Ctx) (E K : SExpr) (sv i : Nat)
    (hE : SExpr.evalF gDefs F c E = ((sv : ℕ) : ℂ))
    (hK : SExpr.evalF gDefs F c K = ((i : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "bit" [E, K])
      = ((if sv.testBit i then 1 else 0 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gBit_lookup
  rw [evalF_app_any gDefs F c "bit" "bit" [E, K] d hfind, hparams, hbody]
  refine evalF_bit_any gDefs F _ "e" "k" sv i ?_ ?_
  · simp [Ctx.lookupVar, hE]
  · simp [Ctx.lookupVar, hK]

/-- ★ the LIST form, which is the shape `evalF_sum_nat` hands back. -/
theorem gListSum_testBit_eq_popCount (s : Nat) : ∀ m,
    ((List.range m).map (fun j => if s.testBit j then 1 else 0)).sum = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, popCount_succ]
      simp

/-- ★★★ **THE BRIDGE** — the circuit rail's `Finset.range` sum IS `QParamEval.popCount`, which is
    what `prepMaskedP`'s loop produces in §12b.  One induction on `popCount_succ`. -/
theorem gSum_testBit_eq_popCount (s : Nat) : ∀ m,
    (∑ k ∈ Finset.range m, (if s.testBit k then 1 else 0)) = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih => rw [Finset.sum_range_succ, ih, popCount_succ]

/-- ★★★★★ **`popCountBelow(N, A)` READS AS `popCount av nv`.** -/
theorem gPopCountBelow_app_value (F : Nat) (c : Ctx) (N A : SExpr) (nv av : Nat)
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 1) c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "popCountBelow" [N, A])
      = ((popCount av nv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPopCountBelow_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "popCountBelow" "popCountBelow" [N, A] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "a"].zip ([N, A].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hN]
  have ha1 : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  -- ⚠ the `Σ` binds `i` at the FRONT of `vars`, so `n` and `a` are looked up PAST it.
  have hshadow : ∀ (s : String) (z : ℂ), ¬ s = "i" → c1.lookupVar s = z →
      ∀ j : Nat, (c1.withVar "i" ((j : ℕ) : ℂ)).lookupVar s = z := by
    intro s z hs hz j
    have hne : ("i" == s) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
    simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
    exact hz
  rw [evalF_sum_nat gDefs (F + 1) c1 "i" (.var "n") (SExpr.app "bit" [.var "a", .var "i"]) nv
      (fun j => if av.testBit j then 1 else 0)
      (by rw [evalF_var_any, hn1]; simp [toN, toI_natCast])
      (fun j _ =>
        gBit_app_value F (c1.withVar "i" ((j : ℕ) : ℂ)) (.var "a") (.var "i") av j
          (by rw [evalF_var_any]; exact hshadow "a" _ (by decide) ha1 j)
          (by rw [evalF_var_any]; simp [Ctx.withVar, Ctx.lookupVar])),
      gListSum_testBit_eq_popCount]

/-- ⚠ A THIRD CONTEXT, for the same reason §8's `gCtxG` was a second: `bits` and `p` are GADGET
    parameters and are not among `gCtx`'s five binds. -/
noncomputable def gCtxB (dim bits p : Nat) : Ctx :=
  ctxOf gTopReq dim [("bits", bits), ("p", p)]

theorem gCtxB_vars (dim bits p : Nat) :
    (gCtxB dim bits p).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("p", ((p : ℕ) : ℂ)) ] := rfl

theorem look_bits (dim bits p : Nat) :
    (gCtxB dim bits p).lookupVar "bits" = ((bits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxB_vars]

theorem look_p (dim bits p : Nat) :
    (gCtxB dim bits p).lookupVar "p" = ((p : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxB_vars]

/-- ★★★★★ **`cliffBack(bits, p)` AT ABSTRACT WIDTH, THROUGH THE REAL `gDefs`.**
    ⚠ Stated in ℤ at the `toI` boundary, and ADDITIVELY — there is no ℕ-monus in this line, which
    is precisely why this column needs no `1 ≤ bits` on its SPEC half (the circuit half does). -/
theorem cliffBack_evalF (dim bits p : Nat) :
    toI (SExpr.evalF gDefs 64 (gCtxB dim bits p) (.app "cliffBack" [.var "bits", .var "p"]))
      = 2 * (popCount p (bits + 1) : ℤ) + 14 * (bits : ℤ) + 2 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffBack_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxB dim bits p) "cliffBack" "cliffBack"
        [SExpr.var "bits", SExpr.var "p"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxB dim bits p with vars :=
      (["bits", "p"].zip ([SExpr.var "bits", SExpr.var "p"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxB dim bits p) a))) ++ (gCtxB dim bits p).vars }
    with hc1
  have hbits : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxB_vars]
  have hp : c1.lookupVar "p" = ((p : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxB_vars]
  rw [evalF_add_any, evalF_add_any, evalF_mul_any, evalF_mul_any, evalF_lit_any, evalF_lit_any,
      evalF_var_any, hbits,
      show (63 : Nat) = 61 + 2 from rfl,
      gPopCountBelow_app_value 61 c1 (SExpr.add (.var "bits") (.lit 1)) (.var "p") (bits + 1) p
        (by rw [evalF_add_any, evalF_var_any, evalF_lit_any, hbits]; push_cast; ring)
        (by rw [evalF_var_any, hp])]
  rw [show ((2 : ℕ) : ℂ) * ((popCount p (bits + 1) : ℕ) : ℂ) + ((14 : ℕ) : ℂ) * ((bits : ℕ) : ℂ)
        + ((2 : ℕ) : ℂ)
      = (((2 * (popCount p (bits + 1) : ℤ) + 14 * (bits : ℤ) + 2 : ℤ)) : ℂ) from by
        push_cast; ring]
  exact toI_intCast _

/-! ### §12b THE POPCOUNT LEAVES — `prepMaskedP` AND `prepConst`

⚠ The `else` arm is `Circ.skip`, so the loop really does have a FREE trip; that is what makes the
cell VARYING rather than absent, and it is why `cost_unrollAsc_const` cannot be used. -/

theorem gPrepMaskedP_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "prepMaskedP" = some d
      ∧ d.params = ["W", "p", "flag"]
      ∧ d.body =
          Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (.var "p") (.var "j"))
              (Circ.CX (.var "flag") (GExpr.mul (.lit 3) (.var "j")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gPrepConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "prepConst" = some d
      ∧ d.params = ["W", "d"]
      ∧ d.body =
          Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (.var "d") (.var "j"))
              (Circ.X (GExpr.mul (.lit 3) (.var "j")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

/-- one Clifford where the bit is set, nothing where it is not. -/
def gMaskCell (p : Nat) (k : Nat) : Cost := if p.testBit k then { cliff := 1 } else {}

def prepMaskCost (W p : Nat) : Cost := { cliff := popCount p W }

theorem gPrepMaskedP_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pE flagE : GExpr) (m : MapExpr) (hm : m.isId = true) (Wv pv : Nat)
    (hWE : WE.eval eenv aenv = Wv) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.call "prepMaskedP" [WE, pE, flagE] m)).costN? 0 lenv aenv
      = some (prepMaskCost Wv pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPrepMaskedP_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pE, flagE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (WE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (pE.eval eenv aenv)) (.var "j"))
            (Circ.CX (.lit (flagE.eval eenv aenv)) (GExpr.mul (.lit 3) (.var "j")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt gGadgets aenv (f + 2) (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (pE.eval eenv aenv)) (.var "j"))
          (Circ.CX (.lit (flagE.eval eenv aenv)) (GExpr.mul (.lit 3) (.var "j")))
          Circ.skip)).costN? 0 lenv aenv
        = some (gMaskCell pv k) := by
    intro k
    by_cases hb : pv.testBit k
    · have hq : (GPred.testBit (GExpr.lit (pE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hpE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_CX, gMaskCell, if_pos hb]
      rfl
    · have hq : (GPred.testBit (GExpr.lit (pE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hpE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_skip, gMaskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := gGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [WE, pE, flagE] hm rfl hsub (gMaskCell pv) hcell
  rw [show ((GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = Wv from by simpa using hWE] at hloop
  show (elabAt gGadgets aenv (f + 2 + 2) eenv
    (Circ.call "prepMaskedP" [WE, pE, flagE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  simp only [Option.some_inj, prepMaskCost, Cost.mk.injEq, gMaskCell, apply_ite Cost.t,
    apply_ite Cost.toff, apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using gSum_testBit_eq_popCount pv Wv

theorem gPrepConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE dE : GExpr) (m : MapExpr) (hm : m.isId = true) (Wv dv : Nat)
    (hWE : WE.eval eenv aenv = Wv) (hdE : dE.eval eenv aenv = dv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.call "prepConst" [WE, dE] m)).costN? 0 lenv aenv
      = some (prepMaskCost Wv dv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPrepConst_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, dE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (WE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (dE.eval eenv aenv)) (.var "j"))
            (Circ.X (GExpr.mul (.lit 3) (.var "j")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt gGadgets aenv (f + 2) (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (dE.eval eenv aenv)) (.var "j"))
          (Circ.X (GExpr.mul (.lit 3) (.var "j")))
          Circ.skip)).costN? 0 lenv aenv
        = some (gMaskCell dv k) := by
    intro k
    by_cases hb : dv.testBit k
    · have hq : (GPred.testBit (GExpr.lit (dE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hdE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_X, gMaskCell, if_pos hb]
      rfl
    · have hq : (GPred.testBit (GExpr.lit (dE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hdE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_skip, gMaskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := gGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [WE, dE] hm rfl hsub (gMaskCell dv) hcell
  rw [show ((GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = Wv from by simpa using hWE] at hloop
  show (elabAt gGadgets aenv (f + 2 + 2) eenv
    (Circ.call "prepConst" [WE, dE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  simp only [Option.some_inj, prepMaskCost, Cost.mk.injEq, gMaskCell, apply_ite Cost.t,
    apply_ite Cost.toff, apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using gSum_testBit_eq_popCount dv Wv

/-- ⚠⚠ ANTI-VACUITY FOR §12b, AND IT SEPARATES THE THREE POPCOUNTS.  `p = 0 / 5 / 7` at width 4
    gives `0 / 2 / 3` Cliffords — if the walk were blind to the bit test these would collapse. -/
theorem gPrepMasked_popcounts_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 8 []
        (Circ.call "prepMaskedP" [.lit 4, .lit 0, .lit 40] MapExpr.idM)) = some {}
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 8 []
        (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM)) = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 8 []
        (Circ.call "prepMaskedP" [.lit 4, .lit 7, .lit 40] MapExpr.idM)) = some { cliff := 3 } :=
  ⟨rfl, rfl, rfl⟩

/-! ### §12c `gidneyAddNoCarry` — THE LOOP WHOSE **LAST** CELL IS THE ODD ONE -/

theorem gidneyAddNoCarry_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyAddNoCarry" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyForwardProp" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM)
            (Circ.seq
              (Circ.call "finalCxCascade" [.var "n"] MapExpr.idM)
              (Circ.forRange "k" (.lit 0) (GExpr.sub (.var "n") (.lit 1))
                (Circ.ite
                  (GPred.nonzero (GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k")))
                  (Circ.call "gidneyMeasInteriorRev"
                    [GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k"),
                     GExpr.add (.var "cb") (.var "k")] MapExpr.idM)
                  (Circ.call "gidneyMeasFirstRev"
                    [GExpr.add (.var "cb") (.var "k")] MapExpr.idM)))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- the reversal family at `n = j + 2`: trip `k` is an INTERIOR reversal unless `j − k = 0`, and
    the `j − k` is ℕ monus, so every trip past the last is also the first-segment cell.  That
    total-ness is what lets `cost_unrollAsc_sum` take a `∀ k` hypothesis. -/
def gRevCell (j k : Nat) : Cost :=
  if j - k = 0 then { cliff := 9, meas := 1 } else { cliff := 10, meas := 1 }

/-- ★★ **THE PEEL, ONCE, FOR ALL FIVE KEYS.**  `F` is an arbitrary field projection, so `t`,
    `toff`, `cliff`, `rot` and `meas` all come out of this single `Finset.sum_range_succ`. -/
theorem gRevCell_sum (j : Nat) (F : Cost → Nat) :
    (∑ k ∈ Finset.range (j + 1), F (gRevCell j k))
      = j * F { cliff := 10, meas := 1 } + F ({ cliff := 9, meas := 1 } : Cost) := by
  rw [Finset.sum_range_succ,
      Finset.sum_congr rfl (fun k hk => by
        simp only [Finset.mem_range] at hk
        rw [show gRevCell j k = ({ cliff := 10, meas := 1 } : Cost) from by
              simp only [gRevCell]; rw [if_neg (by omega)]]),
      show gRevCell j j = ({ cliff := 9, meas := 1 } : Cost) from by
        simp only [gRevCell, Nat.sub_self, if_pos]]
  simp [Finset.sum_const, Finset.card_range]

set_option maxHeartbeats 1000000 in
theorem gidneyAddNoCarry_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 17) eenv
        (Circ.call "gidneyAddNoCarry" [nE, cbE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j + 1), toff := j + 1, cliff := 14 * j + 13, meas := j + 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddNoCarry_defines
  rw [show f + 17 = f + 16 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 16) eenv hfind [nE, cbE] hm,
      hparams, hbody, show f + 16 = f + 15 + 1 from rfl]
  have hloop :
      (elabAt gGadgets aenv (f + 14) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1))
          (Circ.ite
            (GPred.nonzero
              (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k")))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               GExpr.add (.lit (cbE.eval eenv aenv)) (.var "k")] MapExpr.idM)
            (Circ.call "gidneyMeasFirstRev"
              [GExpr.add (.lit (cbE.eval eenv aenv)) (.var "k")]
              MapExpr.idM)))).costN? 0 lenv aenv
        = some { cliff := 10 * j + 9, meas := j + 1 } := by
    rw [show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_forRange]
    show (FormalRV.QParam.unrollAsc
        (fun k => elabAt gGadgets aenv (f + 13) (("k", (0 : Nat) + k) :: eenv) _)
        (nE.eval eenv aenv - 1 - 0)).costN? 0 lenv aenv = _
    rw [show (nE.eval eenv aenv - 1 - 0) = j + 1 from by rw [hnE]; omega]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (gRevCell j) (fun k => ?_) (j + 1)) ?_
    · by_cases hk : j - k = 0
      · refine FormalRV.QParamSpec.Core.Ledger.elab_ite_neg
          (Q := fun c => Circ.costN? 0 lenv aenv c = some (gRevCell j k))
          gGadgets aenv (f + 12) _ _ _ (by simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE, hk]) ?_
        rw [gRevCell, if_pos hk]
        exact gidneyMeasFirstRev_elab_cost _ lenv (f + 1) _ _ rfl
      · refine FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
          (Q := fun c => Circ.costN? 0 lenv aenv c = some (gRevCell j k))
          gGadgets aenv (f + 12) _ _ _ (by simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE, hk]) ?_
        rw [gRevCell, if_neg hk]
        exact gidneyMeasInteriorRev_elab_cost _ lenv f _ _ rfl
    · simp only [Option.some_inj, Cost.mk.injEq, gRevCell_sum]
      and_intros <;> omega
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gidneyForwardProp_elab_cost eenv lenv (f + 7) _ _ rfl j ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gFinalCxCascade_elab_cost eenv lenv (f + 11) _ _ rfl (j + 2) hnE)
      hloop)) ?_
  · show (GExpr.sub nE (.lit 1)).eval eenv aenv = j + 1
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §12d `conditionalAddPNC` AND `addConstNoCarry` — THE TWO POPCOUNT-WRAPPED ADDERS

★ `2·popCount + (14W − 15)`, i.e. `cliffCondAdd` / `cliffAddConstNC` as `256e8a20` corrected them.
⚠ The two are DIFFERENT circuits (`CX` from a flag vs `X`) that happen to cost the same, which is
why they get two proofs and not one with a `simp` between them. -/

def condAddCost (j p : Nat) : Cost :=
  { t := 7 * (j + 1), toff := j + 1, cliff := 2 * popCount p (j + 2) + 14 * j + 13, meas := j + 1 }

theorem gConditionalAddPNC_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "conditionalAddPNC" = some d
      ∧ d.params = ["W", "flag", "p", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM)
            (Circ.seq
              (Circ.call "gidneyAddNoCarry" [.var "W", .var "cb"] MapExpr.idM)
              (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gAddConstNoCarry_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "addConstNoCarry" = some d
      ∧ d.params = ["W", "d", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "prepConst" [.var "W", .var "d"] MapExpr.idM)
            (Circ.seq
              (Circ.call "gidneyAddNoCarry" [.var "W", .var "cb"] MapExpr.idM)
              (Circ.call "prepConst" [.var "W", .var "d"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gConditionalAddPNC_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE flagE pE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j pv : Nat)
    (hWE : WE.eval eenv aenv = j + 2) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 20) eenv
        (Circ.call "conditionalAddPNC" [WE, flagE, pE, cbE] m)).costN? 0 lenv aenv
      = some (condAddCost j pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gConditionalAddPNC_defines
  rw [show f + 20 = f + 19 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 19) eenv hfind [WE, flagE, pE, cbE] hm,
      hparams, hbody, show f + 19 = f + 18 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPrepMaskedP_elab_cost eenv lenv (f + 14) _ _ _ _ rfl (j + 2) pv hWE hpE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gidneyAddNoCarry_elab_cost eenv lenv f _ _ _ rfl j hWE)
      (gPrepMaskedP_elab_cost eenv lenv (f + 13) _ _ _ _ rfl (j + 2) pv hWE hpE))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, condAddCost, prepMaskCost,
    Cost.mk.injEq]
  and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
theorem gAddConstNoCarry_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE dE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j dv : Nat)
    (hWE : WE.eval eenv aenv = j + 2) (hdE : dE.eval eenv aenv = dv) :
    (elabAt gGadgets aenv (f + 20) eenv
        (Circ.call "addConstNoCarry" [WE, dE, cbE] m)).costN? 0 lenv aenv
      = some (condAddCost j dv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gAddConstNoCarry_defines
  rw [show f + 20 = f + 19 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 19) eenv hfind [WE, dE, cbE] hm,
      hparams, hbody, show f + 19 = f + 18 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPrepConst_elab_cost eenv lenv (f + 14) _ _ _ rfl (j + 2) dv hWE hdE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gidneyAddNoCarry_elab_cost eenv lenv f _ _ _ rfl j hWE)
      (gPrepConst_elab_cost eenv lenv (f + 13) _ _ _ rfl (j + 2) dv hWE hdE))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, condAddCost, prepMaskCost,
    Cost.mk.injEq]
  and_intros <;> first | omega | trivial

/-! ### §12e `gidneyModAddBack`, ON THE ELABORATE -/

theorem gidneyModAddBack_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddBack" = some d
      ∧ d.params = ["bits", "p", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "bits")) (.lit 1))
                     (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2)))
            (Circ.seq
              (Circ.call "conditionalAddPNC"
                [GExpr.add (.var "bits") (.lit 1),
                 GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2),
                 .var "p", .var "cb"] MapExpr.idM)
              (Circ.seq
                (Circ.H (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                   (.lit 2)))
                (Circ.seq
                  (Circ.measure
                    (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2))
                    (GExpr.add (.var "cb") (.var "bits")))
                  (Circ.cif (GExpr.add (.var "cb") (.var "bits"))
                    (Circ.X (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                       (.lit 2))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ `2·popCountBelow(bits+1, p) + 14·bits + 2` — the artifact's `cliffBack`, as a Lean `Cost`. -/
def backCost (bits p : Nat) : Cost :=
  { t := 7 * bits, toff := bits, cliff := 2 * popCount p (bits + 1) + 14 * bits + 2,
    meas := bits + 1 }

set_option maxHeartbeats 1000000 in
theorem gidneyModAddBack_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE pE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j pv : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gidneyModAddBack" [bitsE, pE, cbE] m)).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddBack_defines
  rw [show f + 24 = f + 23 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 23) eenv hfind [bitsE, pE, cbE] hm,
      hparams, hbody, show f + 23 = f + 22 + 1 from rfl,
      show f + 22 = f + 21 + 1 from rfl, show f + 21 = f + 20 + 1 from rfl,
      show f + 20 = f + 19 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 1) _ _ _ _ _ rfl j pv ?_ hpE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show Circ.costN? 0 lenv aenv
              (elabAt gGadgets aenv (f + 19) eenv
                (Circ.cif _ (Circ.X _))) = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  · show (GExpr.add bitsE (.lit 1)).eval eenv aenv = j + 2
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, backCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §12f ★★★★★★ **THE EIGHTH COLUMN — `gidneyModAddBack`, WELDED** -/

theorem gidneyModAddBack_resource_is_the_parse :
    gBackReq.resource =
      [ (ResKey.toffoli, .var "bits")
      , (ResKey.t, .mul (.lit 7) (.var "bits"))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .add (.var "bits") (.lit 1))
      , (ResKey.clifford, .app "cliffBack" [.var "bits", .var "p"]) ] := rfl

/-- ★ FIVE keys, and — unlike `gidneyCompare` — **no hypothesis on `bits` is needed on this side**.
    `cliffBack` is written additively (`2·pc + 14·bits + 2`), so there is no ℕ-monus to discharge;
    the `1 ≤ bits` the block's `requires` carries is needed only by the CIRCUIT half. -/
theorem gidneyModAddBack_R_count_parsed (dim bits p : Nat) :
    specCostOK gBackReq gDefs 64 (gCtxB dim bits p) (backCost bits p) := by
  intro key val hmem
  rw [gidneyModAddBack_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := bits) (by simp only [evalF_var', look_bits])
  · refine toI_of_natCast_eq (m := 7 * bits) ?_
    simp only [evalF_mul', evalF_lit', evalF_var', look_bits]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := bits + 1) ?_
    simp only [evalF_add', evalF_lit', evalF_var', look_bits]; push_cast; ring
  · rw [cliffBack_evalF dim bits p]
    show ((2 * popCount p (bits + 1) + 14 * bits + 2 : ℕ) : ℤ)
      = 2 * (popCount p (bits + 1) : ℤ) + 14 * (bits : ℤ) + 2
    push_cast; ring

/-- ★★★★★★ **`gidneyModAddBack`'s COLUMN HOLDS** — five keys, all five constrained
    (`toffoli t clifford rot meas`), welded to
    `elabAt gGadgets [] (off + 24) env (Circ.call "gidneyModAddBack" …)`.
    ⚠ `bits = j + 1` IS the block's `1 ≤ bits`: at `bits = 0` the inner `gidneyAddNoCarry(1, …)`
    has an empty forward loop and no `gidneyFirst` to charge, so the circuit half is FALSE there —
    the hypothesis is the artifact's own precondition, not a convenience. -/
theorem gidneyModAddBack_R_count_parsed_holds (dim p : Nat) (env : VarEnv) (off j : Nat)
    (bitsE pE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = j + 1) (hpE : pE.eval env [] = p) :
    SpecCost env []
      (elabAt gGadgets [] (off + 24) env (Circ.call "gidneyModAddBack" [bitsE, pE, cbE] m))
      gBackReq gDefs 64 (gCtxB dim (j + 1) p) :=
  Meaning.SpecCost.intro
    (gidneyModAddBack_elab_cost env env off bitsE pE cbE m hm j p hbE hpE)
    (gidneyModAddBack_R_count_parsed dim (j + 1) p)

/-- ⚠ ANTI-VACUITY at a NONZERO, NON-DEGENERATE point: `bits = 3` (so the interior loop of the
    inner adder runs twice) and `p = 5`, whose popcount below `4` is `2` — a `p` with more than one
    set bit, so the `clifford` key is not accidentally right at a popcount of `0` or `1`. -/
theorem gidneyModAddBack_column_is_satisfiable :
    SpecCost [("bits", 3)] []
      (elabAt gGadgets [] (0 + 24) [("bits", 3)]
        (Circ.call "gidneyModAddBack" [.var "bits", .lit 5, .lit 0] MapExpr.idM))
      gBackReq gDefs 64 (gCtxB 128 3 5) :=
  gidneyModAddBack_R_count_parsed_holds 128 5 [("bits", 3)] 0 2 (.var "bits") (.lit 5) (.lit 0)
    MapExpr.idM rfl rfl rfl

theorem gidneyModAddBack_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env (Circ.call "gidneyModAddBack" [.var "bits", .lit 5, .lit 0]
        MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE SECOND NEGATIVE CONTROL — `backCost` IS NOT CONSTANT IN `p`.  `popCount 5 4 = 2` and
    `popCount 7 4 = 3`, so the two columns differ by exactly `2`; a `clifford` key blind to the
    addend would be green at both. -/
theorem backCost_moves_with_p :
    (backCost 3 5).cliff = 48 ∧ (backCost 3 7).cliff = 50 := ⟨rfl, rfl⟩

/-! ## §14 ★★★★★★ `gLoop2Step` AND `gUnloop2Step` — THE NINTH AND TENTH COLUMNS

★ §11 names two remaining pieces for these: §12's popcount chain (done) plus `Circ.embed`, since
both bodies are `@ shift(dlogBase)` blocks.  `Circ.costN?`'s `.embed` arm IS transparent
(`GateLang.lean:2019`, `.embed _ b => b.costN? n env aenv`) and `cost_embed` below says so as a
theorem rather than leaving it assumed.

⚠⚠ **AND THE SPEC HALF NEEDED AN `evalF` ARM THAT DOES NOT EXIST.**  `QParamEval` ships
`evalF_add_nat` / `_mul_nat` / `_sub_nat` / `_fdiv_nat` / `_mod_nat` but NO general `evalF_pow_nat`
— only `evalF_pow_two_var`, which matches `2^v` at a bare VARIABLE exponent.  Both step lines are
`2^(n+1)` and `2^(n−cl)`, i.e. `.pow` at a COMPOUND exponent, so neither matched.  §14a supplies it
in three lines off `evalF_pow_any`; it is rail material and belongs upstream, not here.

⚠ THE ℕ-MONUS IS REAL AND IS DISCHARGED, NOT ASSUMED: `2^(n+1) − modulus·2^(n−cl)` is honest only
because `modulus·2^(n−cl) < 2^n`, which is the block's own `requires` for `gLoop2Step` and is
DERIVED from `modulus < 2^cl ∧ cl ≤ n` for `gUnloop2Step` (`g_d2_lt`).  Without it `evalF`'s ℂ
subtraction and the circuit's ℕ subtraction disagree on exactly the inputs the `requires` excludes,
and §11 records that this is not hypothetical — the FIRST measurement of these two units was taken
at `cl = 2, modulus = 7`, outside the `requires`, and disagreed by 2 for that reason alone. -/

qparmspec_def gL2StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2Step"
qparmspec_def gU2StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop2Step"

/-! ### §14a THE MISSING `.pow` ARM, AND THE MONUS SIDE CONDITION -/

/-- ★ RAIL MATERIAL — the ℕ bridge for `.pow`, the one arm `QParamEval` §5 does not carry. -/
theorem evalF_pow_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.pow a b) = ((av ^ bv : ℕ) : ℂ) := by
  rw [evalF_pow_any, ha, hb, toI_natCast, zpow_natCast]
  push_cast; ring

/-- ★ `modulus·2^(n−cl) < 2^n` from `modulus < 2^cl ∧ cl ≤ n` — `gUnloop2Step`'s `requires` does
    not state the product bound, and this is why it does not have to. -/
theorem g_d2_lt (md cl n : Nat) (hmd : md < 2 ^ cl) (hcl : cl ≤ n) : md * 2 ^ (n - cl) < 2 ^ n := by
  have hp : 0 < 2 ^ (n - cl) := by positivity
  have hstep : (md + 1) * 2 ^ (n - cl) ≤ 2 ^ cl * 2 ^ (n - cl) := Nat.mul_le_mul hmd (le_refl _)
  have hexp : (md + 1) * 2 ^ (n - cl) = md * 2 ^ (n - cl) + 2 ^ (n - cl) := by ring
  have h2 : (2 : Nat) ^ cl * 2 ^ (n - cl) = 2 ^ n := by
    rw [← pow_add, show cl + (n - cl) = n from by omega]
  omega

/-! ### §14b THE TWO `cliff*` LEAVES AND THE TWO STEP LINES -/

theorem gCliffAddConstNC_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffAddConstNC") = some ("cliffAddConstNC", d)
      ∧ d.params = ["W", "d"]
      ∧ d.body =
          SExpr.sub
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "popCountBelow" [.var "W", .var "d"]))
                       (SExpr.mul (.lit 14) (.var "W")))
            (.lit 15) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffCondAdd_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffCondAdd") = some ("cliffCondAdd", d)
      ∧ d.params = ["W", "p"]
      ∧ d.body =
          SExpr.sub
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "popCountBelow" [.var "W", .var "p"]))
                       (SExpr.mul (.lit 14) (.var "W")))
            (.lit 15) :=
  ⟨_, rfl, rfl, rfl⟩

/-- the shared shape of both leaves: `2·popCountBelow(W, x) + 14·W − 15`. -/
theorem gAddLeaf_app_value (nm : String) (par : String)
    (hlk : ∃ d : Defn, gDefs.find? (fun p => p.1 == nm) = some (nm, d)
      ∧ d.params = ["W", par]
      ∧ d.body =
          SExpr.sub
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "popCountBelow" [.var "W", .var par]))
                       (SExpr.mul (.lit 14) (.var "W")))
            (.lit 15))
    (hpar : ¬ par = "W")
    (F : Nat) (c : Ctx) (WE dE : SExpr) (Wv dv : Nat)
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hd : SExpr.evalF gDefs (F + 2) c dE = ((dv : ℕ) : ℂ))
    (h15 : 15 ≤ 2 * popCount dv Wv + 14 * Wv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app nm [WE, dE])
      = (((2 * popCount dv Wv + 14 * Wv - 15 : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := hlk
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c nm nm [WE, dE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["W", par].zip ([WE, dE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hd1 : c1.lookupVar par = ((dv : ℕ) : ℂ) := by
    have hne : ("W" == par) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hpar h.symm
    rw [hc1]
    simp [Ctx.lookupVar, hne, hd]
  exact evalF_sub_nat gDefs (F + 2) c1 _ _ _ 15 h15
    (evalF_add_nat gDefs (F + 2) c1 _ _ _ _
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (gPopCountBelow_app_value F c1 (.var "W") (.var par) Wv dv
          (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hd1])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 14 _ (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hW1])))
    (evalF_lit_any _ _ _ _)

theorem cliffAddConstNC_app_value (F : Nat) (c : Ctx) (WE dE : SExpr) (Wv dv : Nat)
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hd : SExpr.evalF gDefs (F + 2) c dE = ((dv : ℕ) : ℂ))
    (h15 : 15 ≤ 2 * popCount dv Wv + 14 * Wv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffAddConstNC" [WE, dE])
      = (((2 * popCount dv Wv + 14 * Wv - 15 : ℕ)) : ℂ) :=
  gAddLeaf_app_value "cliffAddConstNC" "d" gCliffAddConstNC_lookup (by decide) F c WE dE Wv dv
    hW hd h15

theorem cliffCondAdd_app_value (F : Nat) (c : Ctx) (WE dE : SExpr) (Wv dv : Nat)
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hd : SExpr.evalF gDefs (F + 2) c dE = ((dv : ℕ) : ℂ))
    (h15 : 15 ≤ 2 * popCount dv Wv + 14 * Wv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffCondAdd" [WE, dE])
      = (((2 * popCount dv Wv + 14 * Wv - 15 : ℕ)) : ℂ) :=
  gAddLeaf_app_value "cliffCondAdd" "p" gCliffCondAdd_lookup (by decide) F c WE dE Wv dv
    hW hd h15

theorem gCliffL2Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL2Step") = some ("cliffL2Step", d)
      ∧ d.params = ["n", "clW", "md"]
      ∧ d.body =
          SExpr.add
            (SExpr.app "cliffAddConstNC"
              [SExpr.add (.var "n") (.lit 1),
               SExpr.sub (SExpr.pow (.lit 2) (SExpr.add (.var "n") (.lit 1)))
                         (SExpr.mul (.var "md")
                           (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))])
            (SExpr.app "cliffCondAdd"
              [.var "n",
               SExpr.mul (.var "md")
                 (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW")))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffU2Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU2Step") = some ("cliffU2Step", d)
      ∧ d.params = ["n", "clW", "md"]
      ∧ d.body =
          SExpr.add
            (SExpr.app "cliffCondAdd"
              [.var "n",
               SExpr.sub (SExpr.pow (.lit 2) (.var "n"))
                         (SExpr.mul (.var "md")
                           (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))])
            (SExpr.app "cliffAddConstNC"
              [SExpr.add (.var "n") (.lit 1),
               SExpr.mul (.var "md")
                 (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW")))]) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §14c THE CONTEXT — `n`, `cl` and `modulus`, the three names both lines mention -/

noncomputable def gCtxL2 (dim n cl md : Nat) : Ctx :=
  ctxOf gTopReq dim [("n", n), ("cl", cl), ("modulus", md)]

theorem gCtxL2_vars (dim n cl md : Nat) :
    (gCtxL2 dim n cl md).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("cl", ((cl : ℕ) : ℂ))
      , ("modulus", ((md : ℕ) : ℂ)) ] := rfl

/-- ★★★★★ **`cliffL2Step(n, cl, modulus)` AT ABSTRACT WIDTH.**  ⚠ FOUR `.app`s deep
    (`cliffL2Step → cliffAddConstNC → popCountBelow → bit`), so `64 = 60 + 4`. -/
theorem cliffL2Step_evalF (dim n cl md : Nat) (hn : 2 ≤ n) (hcl : cl ≤ n)
    (hd2 : md * 2 ^ (n - cl) < 2 ^ n) :
    toI (SExpr.evalF gDefs 64 (gCtxL2 dim n cl md)
        (.app "cliffL2Step" [.var "n", .var "cl", .var "modulus"]))
      = ((2 * popCount (2 ^ (n + 1) - md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15
          + (2 * popCount (md * 2 ^ (n - cl)) n + 14 * n - 15) : ℕ) : ℤ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2Step_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL2 dim n cl md) "cliffL2Step" "cliffL2Step"
        [SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL2 dim n cl md with vars :=
      (["n", "clW", "md"].zip ([SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxL2 dim n cl md) a))) ++ (gCtxL2 dim n cl md).vars }
    with hc1
  have hn1 : c1.lookupVar "n" = ((n : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hcl1 : c1.lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hd2E : SExpr.evalF gDefs 62 c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((md * 2 ^ (n - cl) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs 62 c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ (by omega)
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs 62 c1 (SExpr.add (.var "n") (.lit 1)) = ((n + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs 62 c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs 62 c1 (SExpr.pow (.lit 2) (SExpr.add (.var "n") (.lit 1)))
      = ((2 ^ (n + 1) : ℕ) : ℂ) :=
    evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _) hWE
  have hlt : md * 2 ^ (n - cl) ≤ 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [show (63 : Nat) = 60 + 3 from rfl, evalF_add_any,
      cliffAddConstNC_app_value 60 c1 _ _ (n + 1) (2 ^ (n + 1) - md * 2 ^ (n - cl)) hWE
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ hlt hpow hd2E) (by omega),
      cliffCondAdd_app_value 60 c1 _ _ n (md * 2 ^ (n - cl))
        (by rw [evalF_var_any, hn1]) hd2E (by omega)]
  rw [show ((((2 * popCount (2 ^ (n + 1) - md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15 : ℕ)) : ℂ)
        + (((2 * popCount (md * 2 ^ (n - cl)) n + 14 * n - 15 : ℕ)) : ℂ))
      = (((2 * popCount (2 ^ (n + 1) - md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15
          + (2 * popCount (md * 2 ^ (n - cl)) n + 14 * n - 15) : ℕ)) : ℂ) from by push_cast; ring]
  exact toI_natCast _

/-- ★★★★★ **`cliffU2Step(n, cl, modulus)`** — the mirror, and the two `.app`s are the OTHER way
    round.  `cliffCondAdd` runs at width `n` on `2^n − md·2^(n−cl)`, `cliffAddConstNC` at `n+1`. -/
theorem cliffU2Step_evalF (dim n cl md : Nat) (hn : 2 ≤ n) (hcl : cl ≤ n)
    (hd2 : md * 2 ^ (n - cl) < 2 ^ n) :
    toI (SExpr.evalF gDefs 64 (gCtxL2 dim n cl md)
        (.app "cliffU2Step" [.var "n", .var "cl", .var "modulus"]))
      = ((2 * popCount (2 ^ n - md * 2 ^ (n - cl)) n + 14 * n - 15
          + (2 * popCount (md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15) : ℕ) : ℤ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2Step_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL2 dim n cl md) "cliffU2Step" "cliffU2Step"
        [SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL2 dim n cl md with vars :=
      (["n", "clW", "md"].zip ([SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxL2 dim n cl md) a))) ++ (gCtxL2 dim n cl md).vars }
    with hc1
  have hn1 : c1.lookupVar "n" = ((n : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hcl1 : c1.lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hd2E : SExpr.evalF gDefs 62 c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((md * 2 ^ (n - cl) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs 62 c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ (by omega)
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs 62 c1 (SExpr.add (.var "n") (.lit 1)) = ((n + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs 62 c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs 62 c1 (SExpr.pow (.lit 2) (.var "n")) = ((2 ^ n : ℕ) : ℂ) :=
    evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1])
  rw [show (63 : Nat) = 60 + 3 from rfl, evalF_add_any,
      cliffCondAdd_app_value 60 c1 _ _ n (2 ^ n - md * 2 ^ (n - cl))
        (by rw [evalF_var_any, hn1])
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ (by omega) hpow hd2E) (by omega),
      cliffAddConstNC_app_value 60 c1 _ _ (n + 1) (md * 2 ^ (n - cl)) hWE hd2E (by omega)]
  rw [show ((((2 * popCount (2 ^ n - md * 2 ^ (n - cl)) n + 14 * n - 15 : ℕ)) : ℂ)
        + (((2 * popCount (md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15 : ℕ)) : ℂ))
      = (((2 * popCount (2 ^ n - md * 2 ^ (n - cl)) n + 14 * n - 15
          + (2 * popCount (md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15) : ℕ)) : ℂ) from by
        push_cast; ring]
  exact toI_natCast _

/-! ### §14d THE CIRCUIT HALF — THE `@ shift` BLOCK IS TRANSPARENT TO THE COST WALK -/

/-- ★ `Circ.costN?`'s `.embed` arm, as a theorem on the ELABORATE.  §11 warns "do not assume it";
    this is the line that makes it not an assumption. -/
theorem cost_embed {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (o : GExpr) (b : Circ)
    (c : Cost) (h : (elabAt gGadgets aenv f eenv b).costN? 0 lenv aenv = some c) :
    (elabAt gGadgets aenv (f + 1) eenv (Circ.embed o b)).costN? 0 lenv aenv = some c := by
  rw [FormalRV.QParam.elab_embed]; exact h

/-- ⚠ ANTI-VACUITY: an `@ shift` really does keep the tally, and the SHIFT really is applied —
    the two differ in the elaborate (`.embed (.lit 7) _` vs `.embed (.lit 0) _`) and agree in cost. -/
theorem embed_is_cost_transparent :
    Circ.cost? [] [] (elabAt gGadgets [] 9 []
        (Circ.embed (.lit 7) (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM)))
      = some { cliff := 2 }
  ∧ elabAt gGadgets [] 9 []
        (Circ.embed (.lit 7) (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM))
      ≠ elabAt gGadgets [] 9 []
        (Circ.embed (.lit 0) (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM)) :=
  ⟨rfl, by decide⟩

/-- `14n − 7` T, `2n − 1` Toffoli and measurements, and `2·pc₁ + 2·pc₂ + 28n − 16` Cliffords —
    written at `n = j + 2` so that every field is additive and no ℕ-monus is hidden in the Cost. -/
def loop2StepCost (j pc1 pc2 : Nat) : Cost :=
  { t := 14 * j + 21, toff := 2 * j + 3, cliff := 2 * pc1 + 2 * pc2 + 28 * j + 40,
    meas := 2 * j + 3 }

theorem gLoop2Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop2Step" = some d
      ∧ d.params = ["n", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.embed (.var "dlogBase")
              (Circ.call "addConstNoCarry"
                [GExpr.add (.var "n") (.lit 1),
                 GExpr.sub (GExpr.pow (.lit 2) (GExpr.add (.var "n") (.lit 1)))
                   (GExpr.mul (.var "modulus")
                     (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl")))),
                 .var "cb"] MapExpr.idM))
            (Circ.embed (.var "dlogBase")
              (Circ.call "conditionalAddPNC"
                [.var "n", GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 1),
                 GExpr.mul (.var "modulus")
                   (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl"))),
                 GExpr.add (.var "cb") (.var "n")] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gUnloop2Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop2Step" = some d
      ∧ d.params = ["n", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.embed (.var "dlogBase")
              (Circ.call "conditionalAddPNC"
                [.var "n", GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 1),
                 GExpr.sub (GExpr.pow (.lit 2) (.var "n"))
                   (GExpr.mul (.var "modulus")
                     (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl")))),
                 .var "cb"] MapExpr.idM))
            (Circ.embed (.var "dlogBase")
              (Circ.call "addConstNoCarry"
                [GExpr.add (.var "n") (.lit 1),
                 GExpr.mul (.var "modulus")
                   (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl"))),
                 GExpr.add (.var "cb") (GExpr.sub (.var "n") (.lit 1))] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gLoop2Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j clv mdv : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) :
    (elabAt gGadgets aenv (f + 23) eenv
        (Circ.call "gLoop2Step" [nE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (loop2StepCost j
          (popCount (2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)) (j + 3))
          (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 2))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop2Step_defines
  rw [show f + 23 = f + 22 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 22) eenv hfind [nE, clE, mdE, dbE, cbE] hm,
      hparams, hbody, show f + 22 = f + 21 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 20) _ _ _
      (gAddConstNoCarry_elab_cost eenv lenv f _ _ _ _ rfl (j + 1)
        (2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)) ?_ ?_))
    (cost_embed eenv lenv (f + 20) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv f _ _ _ _ _ rfl j
        (mdv * 2 ^ (j + 2 - clv)) ?_ ?_))) ?_
  · show nE.eval eenv aenv + 1 = j + 1 + 2
    rw [hnE]
  · show 2 ^ (nE.eval eenv aenv + 1) - mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv
        - clE.eval eenv aenv) = 2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · show nE.eval eenv aenv = j + 2
    exact hnE
  · show mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv - clE.eval eenv aenv)
      = mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, loop2StepCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 2 = j + 3 from rfl]
    and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
theorem gUnloop2Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j clv mdv : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) :
    (elabAt gGadgets aenv (f + 23) eenv
        (Circ.call "gUnloop2Step" [nE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (loop2StepCost j
          (popCount (2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)) (j + 2))
          (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 3))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop2Step_defines
  rw [show f + 23 = f + 22 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 22) eenv hfind [nE, clE, mdE, dbE, cbE] hm,
      hparams, hbody, show f + 22 = f + 21 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 20) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv f _ _ _ _ _ rfl j
        (2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)) ?_ ?_))
    (cost_embed eenv lenv (f + 20) _ _ _
      (gAddConstNoCarry_elab_cost eenv lenv f _ _ _ _ rfl (j + 1)
        (mdv * 2 ^ (j + 2 - clv)) ?_ ?_))) ?_
  · show nE.eval eenv aenv = j + 2
    exact hnE
  · show 2 ^ (nE.eval eenv aenv) - mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv
        - clE.eval eenv aenv) = 2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · show nE.eval eenv aenv + 1 = j + 1 + 2
    rw [hnE]
  · show mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv - clE.eval eenv aenv)
      = mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, loop2StepCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 2 = j + 3 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §14e ★★★★★★ **THE NINTH AND TENTH COLUMNS, WELDED** -/

theorem gLoop2Step_resource_is_the_parse :
    gL2StepReq.resource =
      [ (ResKey.toffoli, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.t, .sub (.mul (.lit 14) (.var "n")) (.lit 7))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.clifford,
          .app "cliffL2Step" [.var "n", .var "cl", .var "modulus"]) ] := rfl

theorem gUnloop2Step_resource_is_the_parse :
    gU2StepReq.resource =
      [ (ResKey.toffoli, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.t, .sub (.mul (.lit 14) (.var "n")) (.lit 7))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.clifford,
          .app "cliffU2Step" [.var "n", .var "cl", .var "modulus"]) ] := rfl

theorem gLoop2Step_R_count_parsed (dim j clv mdv : Nat) (hcl : clv ≤ j + 2)
    (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    specCostOK gL2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv)
      (loop2StepCost j (popCount (2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)) (j + 3))
        (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 2))) := by
  have hlook : (gCtxL2 dim (j + 2) clv mdv).lookupVar "n" = (((j + 2 : ℕ)) : ℂ) := by
    simp [Ctx.lookupVar, gCtxL2_vars]
  intro key val hmem
  rw [gLoop2Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · refine toI_of_natCast_eq (m := 14 * j + 21) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · rw [cliffL2Step_evalF dim (j + 2) clv mdv (by omega) hcl hd2]
    simp only [loop2StepCost, show j + 2 + 1 = j + 3 from rfl]
    omega

theorem gUnloop2Step_R_count_parsed (dim j clv mdv : Nat) (hcl : clv ≤ j + 2)
    (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    specCostOK gU2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv)
      (loop2StepCost j (popCount (2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)) (j + 2))
        (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 3))) := by
  have hlook : (gCtxL2 dim (j + 2) clv mdv).lookupVar "n" = (((j + 2 : ℕ)) : ℂ) := by
    simp [Ctx.lookupVar, gCtxL2_vars]
  intro key val hmem
  rw [gUnloop2Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · refine toI_of_natCast_eq (m := 14 * j + 21) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · rw [cliffU2Step_evalF dim (j + 2) clv mdv (by omega) hcl hd2]
    simp only [loop2StepCost, show j + 2 + 1 = j + 3 from rfl]
    omega

/-- ★★★★★★ **`gLoop2Step`'s COLUMN HOLDS** — five keys, all five constrained. -/
theorem gLoop2Step_R_count_parsed_holds (dim clv mdv : Nat) (env : VarEnv) (off j : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = j + 2) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl : clv ≤ j + 2) (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    SpecCost env []
      (elabAt gGadgets [] (off + 23) env (Circ.call "gLoop2Step" [nE, clE, mdE, dbE, cbE] m))
      gL2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv) :=
  Meaning.SpecCost.intro
    (gLoop2Step_elab_cost env env off nE clE mdE dbE cbE m hm j clv mdv hnE hclE hmdE)
    (gLoop2Step_R_count_parsed dim j clv mdv hcl hd2)

/-- ★★★★★★ **`gUnloop2Step`'s COLUMN HOLDS.** -/
theorem gUnloop2Step_R_count_parsed_holds (dim clv mdv : Nat) (env : VarEnv) (off j : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = j + 2) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl : clv ≤ j + 2) (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    SpecCost env []
      (elabAt gGadgets [] (off + 23) env (Circ.call "gUnloop2Step" [nE, clE, mdE, dbE, cbE] m))
      gU2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv) :=
  Meaning.SpecCost.intro
    (gUnloop2Step_elab_cost env env off nE clE mdE dbE cbE m hm j clv mdv hnE hclE hmdE)
    (gUnloop2Step_R_count_parsed dim j clv mdv hcl hd2)

/-- ⚠ ANTI-VACUITY, **INSIDE THE BLOCK'S OWN ARITHMETIC `requires`** — §11 records that the first
    measurement of these two units was taken OUTSIDE it (`cl = 2, modulus = 7`, so
    `modulus < 2^cl` fails) and disagreed by 2 for that reason alone.  `n = 4, cl = 3,
    modulus = 5`: `5 < 2^3`, `3 ≤ 4`, and `5·2^1 = 10 < 16`.  `g_d2_lt` is what discharges the
    side condition, so this is also the witness that `g_d2_lt` is not vacuous.

    ⚠ SCOPE, after the 2026-08-29 `requires` repair: both blocks now also carry the LAYOUT
    conjunct `dlogBase + 3*(n+2) ≤ cb`, and `gCtxL2` binds neither `dlogBase` nor `cb` — so this
    witness speaks to the ARITHMETIC conjuncts only.  That is not a gap in the resource column:
    `Circ.costN?` prices by CONSTRUCTOR and never by wire or slot index (§6b), so the placement
    cannot move the vector.  The layout conjunct is spent in the SEMANTIC rows
    (`Semantic/Loop2StepRow`, `Semantic/Unloop2StepRow`), where it is load-bearing. -/
theorem gLoop2Step_column_is_satisfiable :
    SpecCost [("n", 4)] []
      (elabAt gGadgets [] (0 + 23) [("n", 4)]
        (Circ.call "gLoop2Step" [.var "n", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gL2StepReq gDefs 64 (gCtxL2 128 4 3 5) :=
  gLoop2Step_R_count_parsed_holds 128 3 5 [("n", 4)] 0 2
    (.var "n") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl (by norm_num)
    (g_d2_lt 5 3 4 (by norm_num) (by norm_num))

theorem gUnloop2Step_column_is_satisfiable :
    SpecCost [("n", 4)] []
      (elabAt gGadgets [] (0 + 23) [("n", 4)]
        (Circ.call "gUnloop2Step" [.var "n", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gU2StepReq gDefs 64 (gCtxL2 128 4 3 5) :=
  gUnloop2Step_R_count_parsed_holds 128 3 5 [("n", 4)] 0 2
    (.var "n") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl (by norm_num)
    (g_d2_lt 5 3 4 (by norm_num) (by norm_num))

/-- ⚠⚠ THE NEGATIVE CONTROL — **THE TWO STEPS ARE NOT THE SAME NUMBER.**  At `n = 4, cl = 3,
    md = 5` the forward step costs `106` Cliffords and the reverse `104`; they share `t`, `toff`
    and `meas` exactly, so a `clifford` key that read the wrong `cliff*Step` would be caught HERE
    and nowhere else. -/
theorem gLoop2Step_and_gUnloop2Step_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 4, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 49, toff := 7, cliff := 106, meas := 7 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gUnloop2Step" [.lit 4, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 49, toff := 7, cliff := 104, meas := 7 } :=
  ⟨rfl, rfl⟩

/-! ## §15 ⚠⚠⚠ **THE RAIL HOLE THAT BLOCKS EVERY REMAINING LOOP, MEASURED — AND THE RULE THAT
FILLS IT**

**2026-08-25.**  With §14 closing the two STEP columns, `gLoop2` and `gUnloop2` should have been
next: their bodies are one `for` over the step gadget and the `resource` line is the matching `Σ`.
They do NOT close, and the blocker is NOT the `Σ` (§7's "blocker C") and NOT arithmetic.

⚠⚠ **`Grover.cost_unrollAsc_sum` AND `cost_call_forRange_sum` DEMAND `∀ k`, AND THAT HYPOTHESIS IS
UNSATISFIABLE FOR EVERY LOOP WHOSE CELL IS ONLY PRICEABLE IN RANGE.**  `gLoop2`'s trip `u` runs
`gLoop2Step(D−1−u, …)`, and the step's own `requires` is `2 ≤ n`.  Inside the loop that always
holds (`u < D − cl` and `2 ≤ cl` give `D − 1 − u ≥ cl ≥ 2`); PAST it, `D − 1 − u` falls to `1` and
then to `0` under ℕ monus, and the cell prices to a DIFFERENT number — so no `x : Nat → Cost` can
satisfy `∀ k`.  `gLoop2_cell_is_wrong_out_of_range` below is that measurement, not an argument.

★★ **AND IT IS A DEFECT IN THE WRAPPER, NOT IN THE RAIL.**  `Core.Ledger.unrollAsc` — the rule both
are built on — is ALREADY BOUNDED (`∀ k, k < m → …`).  `Grover.cost_unrollAsc_sum` throws the bound
away at its last line (`m (fun k _ => hg k)`, `Grover.lean:1893`).  So the fix is to stop
discarding it, and §15a is that: the SAME instance of the SAME `Ledger.unrollAsc`, with `hg` passed
straight through.  **No new induction** — the check the campaign asks for is met by exhibiting the
rule that already fits.

⚠ THESE TWO BELONG IN `FormalRV/QParamSpec/Grover.lean` NEXT TO THE UNBOUNDED ONES, not in an audit
file.  They are here because that file is not this agent's to edit this round.  Moving them is a
strict weakening of a hypothesis, so every existing consumer of the `∀ k` forms keeps working. -/

/-! ### §15a THE BOUNDED LOOP RULES -/

/-- ★★★★★★ **THE BOUNDED VARYING-CELL LOOP RULE.**  `Grover.cost_unrollAsc_sum` with `∀ k`
    weakened to `∀ k < m` — which is what `Core.Ledger.unrollAsc` already provides. -/
theorem cost_unrollAsc_sum_bdd (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (m : Nat)
    (hg : ∀ k, k < m → (g k).costN? n env aenv = some (x k)) :
    (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t     := ∑ k ∈ Finset.range m, (x k).t
             , toff  := ∑ k ∈ Finset.range m, (x k).toff
             , cliff := ∑ k ∈ Finset.range m, (x k).cliff
             , rot   := ∑ k ∈ Finset.range m, (x k).rot
             , meas  := ∑ k ∈ Finset.range m, (x k).meas } :=
  (FormalRV.QParamSpec.BasisCostAlgebra.costLedger n env aenv).unrollAsc x
    (fun m => { t     := ∑ k ∈ Finset.range m, (x k).t
              , toff  := ∑ k ∈ Finset.range m, (x k).toff
              , cliff := ∑ k ∈ Finset.range m, (x k).cliff
              , rot   := ∑ k ∈ Finset.range m, (x k).rot
              , meas  := ∑ k ∈ Finset.range m, (x k).meas })
    (by
      show ({ t     := ∑ k ∈ Finset.range 0, (x k).t
            , toff  := ∑ k ∈ Finset.range 0, (x k).toff
            , cliff := ∑ k ∈ Finset.range 0, (x k).cliff
            , rot   := ∑ k ∈ Finset.range 0, (x k).rot
            , meas  := ∑ k ∈ Finset.range 0, (x k).meas } : Cost) = {}
      simp)
    (fun m => by
      show ({ t     := ∑ k ∈ Finset.range (m+1), (x k).t
            , toff  := ∑ k ∈ Finset.range (m+1), (x k).toff
            , cliff := ∑ k ∈ Finset.range (m+1), (x k).cliff
            , rot   := ∑ k ∈ Finset.range (m+1), (x k).rot
            , meas  := ∑ k ∈ Finset.range (m+1), (x k).meas } : Cost)
        = { t     := ∑ k ∈ Finset.range m, (x k).t
          , toff  := ∑ k ∈ Finset.range m, (x k).toff
          , cliff := ∑ k ∈ Finset.range m, (x k).cliff
          , rot   := ∑ k ∈ Finset.range m, (x k).rot
          , meas  := ∑ k ∈ Finset.range m, (x k).meas } + x m
      simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Finset.sum_range_succ])
    m hg

/-- ★★★★★★ **…AND THE CALL+`for` FORM**, which is the shape every remaining Gidney loop has. -/
theorem cost_call_forRange_sum_bdd {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find gGadgets name = some d)
    (args : List GExpr) {mm : MapExpr} (hm : mm.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (x : Nat → Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 2) eenv (Circ.call name args mm)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  show (elabAt gGadgets aenv (f + 1 + 1) eenv (Circ.call name args mm)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1) eenv hfind args hm hrev, hbody,
      FormalRV.QParam.elab_forRange gGadgets aenv f eenv v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ### §15b ⚠⚠ THE MEASUREMENT THAT MAKES `∀ k` UNSATISFIABLE — NOT AN ARGUMENT, A NUMBER

`gLoop2`'s cell family is `u ↦ gLoop2Step(D−1−u, …)`.  At `D = 6, cl = 2` the four live trips are
`n = 5, 4, 3, 2`; a fifth trip would be `n = 1`, and `n = 1` is OUTSIDE `gLoop2Step`'s `2 ≤ n`.
The three costs below are pairwise different in EVERY key, so the family a `∀ k` hypothesis would
have to name does not exist: whatever `x` is, it is wrong at some `k`. -/

theorem gLoop2_cell_is_wrong_out_of_range :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 1, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 18, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 2, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 21, toff := 3, cliff := 48, meas := 3 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 3, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 35, toff := 5, cliff := 76, meas := 5 } :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠ ANTI-VACUITY FOR §15a — the bounded rule is not merely weaker, it FIRES where the unbounded
    one cannot.  `prepMaskedP`'s loop at `p = 5`, width `4`, priced through the bounded rule at a
    cell family that is only claimed BELOW the trip count. -/
theorem cost_unrollAsc_sum_bdd_is_satisfiable (env : VarEnv) (aenv : ArrEnv) :
    (FormalRV.QParam.unrollAsc (fun k => if k < 2 then Circ.X (.lit k) else Circ.CX (.lit 0) (.lit 9))
        2).costN? 0 env aenv
      = some { cliff := 2 } := by
  refine Eq.trans (cost_unrollAsc_sum_bdd env aenv 0 (fun _ => { cliff := 1 }) 2 (fun k hk => ?_)) ?_
  · rw [if_pos hk]; rfl
  · simp

/-! ## §16 ★★★★★★ **`gLoop2` AND `gUnloop2` — THE ELEVENTH AND TWELFTH COLUMNS, AND THE FIRST
Σ-SHAPED PAIR**

⚠⚠⚠ **§7's "BLOCKER C" IS RETRACTED — THE Σ RULE HAS EXISTED THE WHOLE TIME, AND §7 SAID SO
ITSELF.**  §7 (2026-08-24) listed ten `Σ`-shaped `resource` lines as blocked because
"`SExpr.evalF` lands in ℂ and `toN` is `noncomputable`, so these cannot be `#eval`'d and must be
discharged symbolically", and then added *"whether they match `CostExpr.sum` exactly is
UNMEASURED; measure before declaring a new rule needed."*  **Measured, 2026-08-25: nothing new is
needed.**  `QParamEval.evalF_sum_nat` is exactly "a `Σ` whose body reads as a ℕ-valued function of
the index reads as that function's ℕ sum", and `QParamCompose.evalF_app_sum_nat` wraps the one
`define` unfold on top of it — the shape every one of the ten lines has (`toffL2(D, cl)` is an
`.app` whose BODY is the `Σ`).  Both predate this file.  Neither `ResourceSumOver` nor
`SpecCost.unrollAscSum` is used below: the ordinary `SpecCost.intro` weld this file already runs
eleven times over is enough once both halves are ℕ sums over `Finset.range`.

★ WHAT WAS ACTUALLY MISSING was §15a's BOUND on the loop rule's cell hypothesis, which is a
different statement about a different rule and is what §15 measured.  ⇒ of §7's three blockers, A
and B were already shut, and C is shut as of this section.  **§7's table is now stale in every
row.**

⚠ THE Σ IS NOT LEFT SYMBOLIC ON EITHER SIDE.  Both halves land on the SAME
`∑ k ∈ Finset.range (D − cl)` over the SAME per-trip `Cost`, and the per-trip identity
`cliffL2Step(D−1−k, cl, md) = (l2Trip …).cliff` is ordinary ℕ arithmetic with the monus discharged
(`g_d2_lt`), exactly as §14 did at one trip. -/

qparmspec_def gL2Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2"
qparmspec_def gU2Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop2"

/-! ### §16a THE TWO STEP LINES AT **ARBITRARY ARGUMENT EXPRESSIONS**

⚠ §14b's `cliffL2Step_evalF`/`cliffU2Step_evalF` are pinned to `gCtxL2` and to three bare `.var`
arguments.  A `Σ` body calls the step at `DW − 1 − u`, in the `Σ`'s own binder context — so neither
matches, and the generalisation is the real (small) cost of going from a step to a loop. -/

/-- ★★★★★ `cliffL2Step(nE, clE, mdE)` wherever the three arguments read as ℕ. -/
theorem cliffL2Step_app_value (F : Nat) (c : Ctx) (nE clE mdE : SExpr) (nv clv mdv : Nat)
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 3) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 3) c mdE = ((mdv : ℕ) : ℂ))
    (h2 : 2 ≤ nv) (hcle : clv ≤ nv) (hd2 : mdv * 2 ^ (nv - clv) < 2 ^ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffL2Step" [nE, clE, mdE])
      = ((2 * popCount (2 ^ (nv + 1) - mdv * 2 ^ (nv - clv)) (nv + 1) + 14 * (nv + 1) - 15
          + (2 * popCount (mdv * 2 ^ (nv - clv)) nv + 14 * nv - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2Step_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffL2Step" "cliffL2Step" [nE, clE, mdE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "clW", "md"].zip ([nE, clE, mdE].map (fun a => SExpr.evalF gDefs (F + 3) c a)))
        ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hcl1 : c1.lookupVar "clW" = ((clv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hcl]
  have hmd1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have hd2E : SExpr.evalF gDefs (F + 2) c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((mdv * 2 ^ (nv - clv) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 2) c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hcle
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs (F + 2) c1 (SExpr.add (.var "n") (.lit 1)) = ((nv + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 2) c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs (F + 2) c1 (SExpr.pow (.lit 2) (SExpr.add (.var "n") (.lit 1)))
      = ((2 ^ (nv + 1) : ℕ) : ℂ) :=
    evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _) hWE
  have hlt : mdv * 2 ^ (nv - clv) ≤ 2 ^ (nv + 1) := by
    have : (2 : Nat) ^ nv ≤ 2 ^ (nv + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [evalF_add_any,
      cliffAddConstNC_app_value F c1 _ _ (nv + 1) (2 ^ (nv + 1) - mdv * 2 ^ (nv - clv)) hWE
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hlt hpow hd2E) (by omega),
      cliffCondAdd_app_value F c1 _ _ nv (mdv * 2 ^ (nv - clv))
        (by rw [evalF_var_any, hn1]) hd2E (by omega),
      ← Nat.cast_add]

/-- ★★★★★ `cliffU2Step(nE, clE, mdE)` — the mirror, with the two `.app`s the other way round. -/
theorem cliffU2Step_app_value (F : Nat) (c : Ctx) (nE clE mdE : SExpr) (nv clv mdv : Nat)
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 3) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 3) c mdE = ((mdv : ℕ) : ℂ))
    (h2 : 2 ≤ nv) (hcle : clv ≤ nv) (hd2 : mdv * 2 ^ (nv - clv) < 2 ^ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffU2Step" [nE, clE, mdE])
      = ((2 * popCount (2 ^ nv - mdv * 2 ^ (nv - clv)) nv + 14 * nv - 15
          + (2 * popCount (mdv * 2 ^ (nv - clv)) (nv + 1) + 14 * (nv + 1) - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2Step_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffU2Step" "cliffU2Step" [nE, clE, mdE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "clW", "md"].zip ([nE, clE, mdE].map (fun a => SExpr.evalF gDefs (F + 3) c a)))
        ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hcl1 : c1.lookupVar "clW" = ((clv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hcl]
  have hmd1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have hd2E : SExpr.evalF gDefs (F + 2) c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((mdv * 2 ^ (nv - clv) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 2) c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hcle
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs (F + 2) c1 (SExpr.add (.var "n") (.lit 1)) = ((nv + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 2) c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs (F + 2) c1 (SExpr.pow (.lit 2) (.var "n")) = ((2 ^ nv : ℕ) : ℂ) :=
    evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1])
  rw [evalF_add_any,
      cliffCondAdd_app_value F c1 _ _ nv (2 ^ nv - mdv * 2 ^ (nv - clv))
        (by rw [evalF_var_any, hn1])
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ (by omega) hpow hd2E) (by omega),
      cliffAddConstNC_app_value F c1 _ _ (nv + 1) (mdv * 2 ^ (nv - clv)) hWE hd2E (by omega),
      ← Nat.cast_add]

/-! ### §16b THE CONTEXT AND THE PER-TRIP COSTS

⚠ A THIRD CONTEXT, and it had to be one: `gLoop2`'s lines name `D`, not `n`.  Same `ctxOf gTopReq`
door, same `rbase` argument as §2. -/

noncomputable def gCtxD (dim D cl md : Nat) : Ctx :=
  ctxOf gTopReq dim [("D", D), ("cl", cl), ("modulus", md)]

theorem gCtxD_vars (dim D cl md : Nat) :
    (gCtxD dim D cl md).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("cl", ((cl : ℕ) : ℂ))
      , ("modulus", ((md : ℕ) : ℂ)) ] := rfl

/-- ★ trip `k` of `gLoop2` runs `gLoop2Step` at width `n = D − 1 − k`, i.e. at §14's `j = D − 3 − k`.
    ⚠ WRITTEN IN `j`, NOT IN `n`: `gLoop2Step_elab_cost` is stated at `j + 2`, so phrasing the trip
    cost in `j` is what makes the cell obligation `exact`, with no ℕ-monus rewriting inside the
    loop rule where the trip bound is not yet in scope. -/
def l2j (D k : Nat) : Nat := D - 3 - k

def l2Trip (D cl md k : Nat) : Cost :=
  loop2StepCost (l2j D k)
    (popCount (2 ^ (l2j D k + 3) - md * 2 ^ (l2j D k + 2 - cl)) (l2j D k + 3))
    (popCount (md * 2 ^ (l2j D k + 2 - cl)) (l2j D k + 2))

def l2Total (D cl md : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).t
  , toff  := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff
  , cliff := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).cliff
  , rot   := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).rot
  , meas  := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).meas }

/-- ★ trip `k` of `gUnloop2` runs `gUnloop2Step` at `n = cl + k`, i.e. at `j = cl + k − 2`. -/
def u2j (cl k : Nat) : Nat := cl + k - 2

def u2Trip (cl md k : Nat) : Cost :=
  loop2StepCost (u2j cl k)
    (popCount (2 ^ (u2j cl k + 2) - md * 2 ^ (u2j cl k + 2 - cl)) (u2j cl k + 2))
    (popCount (md * 2 ^ (u2j cl k + 2 - cl)) (u2j cl k + 3))

def u2Total (D cl md : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).t
  , toff  := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff
  , cliff := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).cliff
  , rot   := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).rot
  , meas  := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).meas }

/-! ### §16c THE FOUR Σ-BODIED `define`s, PINNED OFF THE PARSE -/

theorem gToffL2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL2") = some ("toffL2", d)
      ∧ d.params = ["DW", "clW"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.sub
              (SExpr.mul (.lit 2)
                (SExpr.sub (SExpr.sub (.var "DW") (.lit 1)) (.var "u")))
              (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL2") = some ("cliffL2", d)
      ∧ d.params = ["DW", "clW", "md"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.app "cliffL2Step"
              [SExpr.sub (SExpr.sub (.var "DW") (.lit 1)) (.var "u"), .var "clW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffU2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU2") = some ("toffU2", d)
      ∧ d.params = ["DW", "clW"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.sub
              (SExpr.mul (.lit 2) (SExpr.add (.var "clW") (.var "u")))
              (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffU2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU2") = some ("cliffU2", d)
      ∧ d.params = ["DW", "clW", "md"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.app "cliffU2Step"
              [SExpr.add (.var "clW") (.var "u"), .var "clW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §16d THE SPEC HALF — FOUR `Σ`s IN CLOSED ℕ FORM -/

theorem toffL2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md) (.app "toffL2" [.var "D", .var "cl"])
      = ((∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "toffL2" "toffL2" _ d "u" _ _
    (D - cl) (fun k => (l2Trip D cl md k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "u"
          = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "DW"
          = ((D : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hval : (fun k => (l2Trip D cl md k).toff) i = 2 * (D - 1 - i) - 1 := by
      simp only [l2Trip, l2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs 63 _ _ _ (2 * (D - 1 - i)) 1 (by omega)
      (evalF_mul_nat gDefs 63 _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs 63 _ _ _ (D - 1) i (by omega)
          (evalF_sub_nat gDefs 63 _ _ _ D 1 (by omega)
            (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem cliffL2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmd : md < 2 ^ cl) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md)
        (.app "cliffL2" [.var "D", .var "cl", .var "modulus"])
      = ((∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hmdW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "md" = ((md : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "cliffL2" "cliffL2" _ d "u" _ _
    (D - cl) (fun k => (l2Trip D cl md k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "DW" = ((D : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [show (63 : Nat) = 59 + 4 from rfl,
        cliffL2Step_app_value 59 _ _ _ _ (D - 1 - i) cl md
          (evalF_sub_nat gDefs 62 _ _ _ (D - 1) i (by omega)
            (evalF_sub_nat gDefs 62 _ _ _ D 1 (by omega)
              (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt md cl (D - 1 - i) hmd (by omega))]
    congr 1
    simp only [l2Trip, l2j, loop2StepCost]
    rw [show D - 3 - i + 3 = D - 1 - i + 1 from by omega,
        show D - 3 - i + 2 = D - 1 - i from by omega]
    omega

theorem toffU2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md) (.app "toffU2" [.var "D", .var "cl"])
      = ((∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "toffU2" "toffU2" _ d "u" _ _
    (D - cl) (fun k => (u2Trip cl md k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "u"
          = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "clW"
          = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hval : (fun k => (u2Trip cl md k).toff) i = 2 * (cl + i) - 1 := by
      simp only [u2Trip, u2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs 63 _ _ _ (2 * (cl + i)) 1 (by omega)
      (evalF_mul_nat gDefs 63 _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat gDefs 63 _ _ _ cl i
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem cliffU2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmd : md < 2 ^ cl) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md)
        (.app "cliffU2" [.var "D", .var "cl", .var "modulus"])
      = ((∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hmdW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "md" = ((md : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "cliffU2" "cliffU2" _ d "u" _ _
    (D - cl) (fun k => (u2Trip cl md k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [show (63 : Nat) = 59 + 4 from rfl,
        cliffU2Step_app_value 59 _ _ _ _ (cl + i) cl md
          (evalF_add_nat gDefs 62 _ _ _ cl i
            (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt md cl (cl + i) hmd (by omega))]
    congr 1
    simp only [u2Trip, u2j, loop2StepCost]
    rw [show cl + i - 2 + 2 = cl + i from by omega,
        show cl + i - 2 + 3 = cl + i + 1 from by omega]
    omega

/-! ### §16e THE CIRCUIT HALF — ONE `for` OVER A CALL, THROUGH §15a's BOUNDED RULE -/

theorem gLoop2_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop2" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gLoop2Step"
              [GExpr.sub (GExpr.sub (.var "D") (.lit 1)) (.var "u"),
               .var "cl", .var "modulus", .var "dlogBase",
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u")
                   (GExpr.sub (GExpr.sub (GExpr.mul (.lit 2) (.var "D")) (.lit 2))
                     (.var "u")))] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gUnloop2_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop2" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gUnloop2Step"
              [GExpr.add (.var "cl") (.var "u"),
               .var "cl", .var "modulus", .var "dlogBase",
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u")
                   (GExpr.sub (GExpr.add (GExpr.mul (.lit 2) (.var "cl")) (.var "u"))
                     (.lit 2)))] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gLoop2_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "gLoop2" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (l2Total Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop2_defines
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gLoop2Step"
            [GExpr.sub (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit 1)) (.var "u"),
             .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv), .lit (dbE.eval eenv aenv),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.sub (GExpr.mul (.lit 2) (.lit (DE.eval eenv aenv))) (.lit 2))
                   (.var "u")))] MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 23) hfind
    [DE, clE, mdE, dbE, cbE] hm (by decide) hsub (l2Trip Dv clv mdv) (Dv - clv) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - clv
    rw [hDE, hclE]; omega
  · intro k hk
    have hkey : (0 : Nat) + k = k := by omega
    refine Eq.trans (gLoop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl (l2j Dv k) clv mdv ?_ ?_ ?_) rfl
    · show DE.eval eenv aenv - 1 - ((0 : Nat) + k) = l2j Dv k + 2
      rw [hDE, hkey, l2j]; omega
    · exact hclE
    · exact hmdE

set_option maxHeartbeats 1000000 in
theorem gUnloop2_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "gUnloop2" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (u2Total Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop2_defines
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gUnloop2Step"
            [GExpr.add (.lit (clE.eval eenv aenv)) (.var "u"),
             .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv), .lit (dbE.eval eenv aenv),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.add (GExpr.mul (.lit 2) (.lit (clE.eval eenv aenv)))
                     (.var "u")) (.lit 2)))] MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 23) hfind
    [DE, clE, mdE, dbE, cbE] hm (by decide) hsub (u2Trip clv mdv) (Dv - clv) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - clv
    rw [hDE, hclE]; omega
  · intro k hk
    have hkey : (0 : Nat) + k = k := by omega
    refine Eq.trans (gUnloop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl (u2j clv k) clv mdv ?_ ?_ ?_) rfl
    · show clE.eval eenv aenv + ((0 : Nat) + k) = u2j clv k + 2
      rw [hclE, hkey, u2j]; omega
    · exact hclE
    · exact hmdE

/-! ### §16f ★★★★★★ **THE ELEVENTH AND TWELFTH COLUMNS, WELDED** -/

theorem gLoop2_resource_is_the_parse :
    gL2Req.resource =
      [ (ResKey.toffoli, .app "toffL2" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL2" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffL2" [.var "D", .var "cl"])
      , (ResKey.clifford, .app "cliffL2" [.var "D", .var "cl", .var "modulus"]) ] := rfl

theorem gUnloop2_resource_is_the_parse :
    gU2Req.resource =
      [ (ResKey.toffoli, .app "toffU2" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "toffU2" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffU2" [.var "D", .var "cl"])
      , (ResKey.clifford, .app "cliffU2" [.var "D", .var "cl", .var "modulus"]) ] := rfl

/-- ★ the `t:` line is `7 × toffoli`, and the CIRCUIT's `t` is `7 ×` its own Toffolis TRIP BY TRIP
    — so the two meet only after `Finset.mul_sum`.  Stated once and used on both sides. -/
theorem l2_t_is_seven_toff (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).t
      = 7 * ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [l2Trip, loop2StepCost]; omega)

theorem u2_t_is_seven_toff (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).t
      = 7 * ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [u2Trip, loop2StepCost]; omega)

theorem l2_rot_zero (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).rot = 0 := by
  simp [l2Trip, loop2StepCost]

theorem u2_rot_zero (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).rot = 0 := by
  simp [u2Trip, loop2StepCost]

theorem gLoop2_R_count_parsed (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmd : md < 2 ^ cl) :
    specCostOK gL2Req gDefs 64 (gCtxD dim D cl md) (l2Total D cl md) := by
  intro key val hmem
  rw [gLoop2_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l2Total D cl md).toff) (toffL2_evalF dim D cl md hcl2 hcl)
  · refine toI_of_natCast_eq (m := (l2Total D cl md).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL2_evalF dim D cl md hcl2 hcl)]
    exact congrArg _ (l2_t_is_seven_toff D cl md).symm
  · refine toI_of_natCast_eq (m := (l2Total D cl md).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l2_rot_zero D cl md).symm
  · exact toI_of_natCast_eq (m := (l2Total D cl md).meas) (toffL2_evalF dim D cl md hcl2 hcl)
  · exact toI_of_natCast_eq (m := (l2Total D cl md).cliff)
      (cliffL2_evalF dim D cl md hcl2 hcl hmd)

theorem gUnloop2_R_count_parsed (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmd : md < 2 ^ cl) :
    specCostOK gU2Req gDefs 64 (gCtxD dim D cl md) (u2Total D cl md) := by
  intro key val hmem
  rw [gUnloop2_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u2Total D cl md).toff) (toffU2_evalF dim D cl md hcl2 hcl)
  · refine toI_of_natCast_eq (m := (u2Total D cl md).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffU2_evalF dim D cl md hcl2 hcl)]
    exact congrArg _ (u2_t_is_seven_toff D cl md).symm
  · refine toI_of_natCast_eq (m := (u2Total D cl md).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (u2_rot_zero D cl md).symm
  · exact toI_of_natCast_eq (m := (u2Total D cl md).meas) (toffU2_evalF dim D cl md hcl2 hcl)
  · exact toI_of_natCast_eq (m := (u2Total D cl md).cliff)
      (cliffU2_evalF dim D cl md hcl2 hcl hmd)

/-- ★★★★★★ **`gLoop2`'s COLUMN HOLDS** — five keys, all five constrained. -/
theorem gLoop2_R_count_parsed_holds (dim Dv clv mdv : Nat) (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hDE : DE.eval env [] = Dv) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl2 : 2 ≤ clv) (hcl : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 25) env (Circ.call "gLoop2" [DE, clE, mdE, dbE, cbE] m))
      gL2Req gDefs 64 (gCtxD dim Dv clv mdv) :=
  Meaning.SpecCost.intro
    (gLoop2_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (gLoop2_R_count_parsed dim Dv clv mdv hcl2 hcl hmd)

/-- ★★★★★★ **`gUnloop2`'s COLUMN HOLDS.** -/
theorem gUnloop2_R_count_parsed_holds (dim Dv clv mdv : Nat) (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hDE : DE.eval env [] = Dv) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl2 : 2 ≤ clv) (hcl : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 25) env (Circ.call "gUnloop2" [DE, clE, mdE, dbE, cbE] m))
      gU2Req gDefs 64 (gCtxD dim Dv clv mdv) :=
  Meaning.SpecCost.intro
    (gUnloop2_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (gUnloop2_R_count_parsed dim Dv clv mdv hcl2 hcl hmd)

/-- ⚠ ANTI-VACUITY, **INSIDE THE BLOCK'S OWN `requires`.**  `gLoop2` requires
    `2 ≤ cl ∧ cl ≤ D ∧ 0 < modulus ∧ modulus < 2^cl ∧ cb + (D−cl)·(D+cl−2) ≤ dim`.
    At `D = 5, cl = 3, modulus = 5, cb = 0, dim = 128`: `2 ≤ 3` ✓, `3 ≤ 5` ✓, `0 < 5` ✓,
    `5 < 8` ✓, `0 + 2·6 = 12 ≤ 128` ✓ — **every conjunct**, checked numerically. -/
theorem gLoop2_column_is_satisfiable :
    SpecCost [("D", 5)] []
      (elabAt gGadgets [] (0 + 25) [("D", 5)]
        (Circ.call "gLoop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gL2Req gDefs 64 (gCtxD 128 5 3 5) :=
  gLoop2_R_count_parsed_holds 128 5 3 5 [("D", 5)] 0
    (.var "D") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

/-- ⚠ ANTI-VACUITY for `gUnloop2`, whose `requires` drops the `0 < modulus` conjunct:
    `2 ≤ 3` ✓, `3 ≤ 5` ✓, `5 < 8` ✓, `0 + 2·6 = 12 ≤ 128` ✓. -/
theorem gUnloop2_column_is_satisfiable :
    SpecCost [("D", 5)] []
      (elabAt gGadgets [] (0 + 25) [("D", 5)]
        (Circ.call "gUnloop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gU2Req gDefs 64 (gCtxD 128 5 3 5) :=
  gUnloop2_R_count_parsed_holds 128 5 3 5 [("D", 5)] 0
    (.var "D") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

theorem gLoop2_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gLoop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

theorem gUnloop2_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gUnloop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE NEGATIVE CONTROL — **THE TWO LOOPS ARE NOT THE SAME NUMBER.**  At `D = 5, cl = 3,
    modulus = 5` they agree in `t`, `toff` and `meas` (the two Σ's are reflections of each other)
    and differ in `clifford` — so a `clifford` key reading the wrong `cliff*` would be caught HERE
    and nowhere else, exactly as §14's step-level control is. -/
theorem gLoop2_and_gUnloop2_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 45 []
        (Circ.call "gLoop2" [.lit 5, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      ≠ Circ.cost? [] [] (elabAt gGadgets [] 45 []
        (Circ.call "gUnloop2" [.lit 5, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM) ) := by
  decide

end FormalRV.Audit.Gidney2025.ResourceProof
