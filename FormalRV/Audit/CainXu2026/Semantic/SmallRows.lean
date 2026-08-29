/-
  FormalRV.Audit.CainXu2026.Semantic.SmallRows — the two rows that are one driver instantiation each: `hadamards` (Σ) and `cxExpMeasure` (a MEASURING row on the BASIS rail).
-/
import FormalRV.Audit.CainXu2026.Semantic.RelocAdder
-- for `emCell_basis` / `specTriple_of_expMeasure` — a MEASURING cell is a basis map.
import FormalRV.QParamSpec.Corpus.MeasBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusMeasBasis

qparmspec_def cxHadReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "hadamards"
qparmspec_def cxEMReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxExpMeasure"

/-! ## §13 ★★★★★★ `hadamards` — THE FIRST **Σ** ROW IN THIS LANE, AND IT IS AN INSTANTIATION

★★ `80_CainXu2026.prog`'s `hadamards` body is **the same TERM** `50_Shor.prog`'s `nparH` and
`01_primer.prog`'s are — `Ex1.hLayer "base" "n" "i"` — checked by `rfl` below, not asserted.  So
Rail §14d's `specTriple_of_hband` applies verbatim and this lane writes NO linear algebra: the
`2ⁿ`-term sum, its normalisation, and `H^⊗n|0…0⟩` are all inside the driver.

⚠ THE BINDER NAME IS THE ONLY DIFFERENCE.  This file's `ensures` binds `e`; Shor's binds `v`, the
primer's `x`.  §14d is parametric in that name precisely so a third and fourth instantiation cost
one argument rather than a third and fourth copy of the proof — the
`composed-columns-were-about-hand-built-circuits` mistake, avoided.

⚠⚠ AND THIS IS A ROW OF A DIFFERENT KIND.  Every other row in this file is a BASIS row, closed by
§12c's transplant over `Gate.applyNat`.  `hadamards` has no basis `ensures` at all — its
`Assertion.asWriter` is `none` — so it lands in `specTriple`'s state-EQUALITY arm.  The two arms
share no machinery; that is why this is filed as its own section. -/

theorem cxHad_binders : cxHadReq.binders = [] := rfl

theorem cxHad_assumes : cxHadReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

theorem cxHad_ensures : cxHadReq.ensures
    = some { ket := (Ket.sum "e" ((SExpr.lit 2).pow (SExpr.var "n"))
        (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          (.w (.ketE (.var "e")
            (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))))))) } := rfl

/-- ★★★ **THE BODY IS `Ex1.hLayer`.**  This `rfl` is what licenses reusing `hLayer_lowers`; if
`80_CainXu2026.prog`'s text ever drifts from the shared H-layer shape, this line breaks first. -/
theorem cxHad_body :
    (cxGadgets.find? (fun d => d.name == "hadamards")).map GadgetDef.body
      = some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

/-- the PARSE lowers to `Ex1.hBandCom` — quoted from `hLayer_lowers`, not re-derived. -/
theorem cxHad_lower (dim base n f : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt cxGadgets [] (f + 2) [("base", base), ("n", n)]
          (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
        [("base", base), ("n", n)] 0
      = some (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  FormalRV.QParam.Ex1.hLayer_lowers cxGadgets [] f dim [("base", base), ("n", n)]
    "base" "n" "i" (by decide) base n rfl rfl

/-- ★★★★★★ **`80_CainXu2026.prog`'s `hadamards` MEETS ITS SPEC.** -/
theorem cxHad_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim base n : Nat)
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple cxHadReq de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  specTriple_of_hband cxHadReq de F c dim "e" (.var "base") (.var "n") base n
    cxHad_binders cxHad_assumes cxHad_ensures hfit hB hH hbnd hS

/-- ★★★★★★ **THE TWO HALVES MEET** — the `Com` the row is about IS what the `.prog` elaborates to. -/
theorem cxHad_spec_is_about_the_parsed_body (de : DefEnv) (F : Nat) (c : Ctx)
    (dim base n f : Nat) (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom [] dim
          (FormalRV.QParam.elabAt cxGadgets [] (f + 2) [("base", base), ("n", n)]
            (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
          [("base", base), ("n", n)] 0 = some C
      ∧ specTriple cxHadReq de F c dim C :=
  ⟨_, cxHad_lower dim base n f, cxHad_correct de F c dim base n hfit hB hH hbnd hS⟩

/-- ⚠⚠ ANTI-VACUITY at `base = 0`, `n = 1`, `dim = 1`. -/
theorem cxHad_is_satisfiable (de : DefEnv) (F : Nat) :
    specTriple cxHadReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) := by
  refine cxHad_correct de F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 0 1 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar]
  · intro z
    set cc : Ctx :=
      ({ vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } : Ctx).withVar "e" z with hcc
    have hp : SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ 1 : Nat) : ℂ) := by
      refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
      refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    rw [show SExpr.evalF de F cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          = SExpr.evalF de F cc (SExpr.lit 1)
            / SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
        from by conv_lhs => rw [SExpr.evalF]]
    rw [valN_lit,
        show SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
            = ((Real.sqrt (SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n"))).re : ℝ) : ℂ)
          from by conv_lhs => rw [SExpr.evalF],
        hp]
    norm_num

/-! ## §14 ★★★★★★ `cxExpMeasure` — A MEASURING ROW ON THE **BASIS** RAIL

⚠⚠⚠ **THE BASIS RAIL WAS NEVER RESTRICTED TO UNITARY CIRCUITS.**  `CorpusRail` §5's
`c_eval_loop_basis` asks of a cell exactly one thing — `c_eval (cell k) (pureOf f) = pureOf (act k f)`
— and nothing about it being a gate.  A `Com.meas` satisfies it, because on a basis state the
outcome is DETERMINED and the measurement is an `if`, not a sum.  So this block, which the
reachability survey classifies as `phase/meas` (its classifier excludes any gadget that measures),
closes by §4 `specTriple_of_basis_relabel` like any straight-line row: no release calculus, no
stabilisation arm, no density-matrix algebra.  The machinery is `Corpus/MeasBasis.lean`.

★★ AND THE SAME PROOF SERVES TWO PAPERS: `60_GE2021.prog`'s `gExpAllMeasure` is a BYTE-IDENTICAL
gadget AND spec.  Everything general lives in `MeasBasis`, so that row is an instantiation.

⚠⚠ THIS BLOCK'S `requires` WAS FALSE AS WRITTEN and was repaired in `02893ce9` — it never
mentioned `cb`, so `cb = expWire` was admitted, the record write RESET the wire it had just
measured, and the `when`'s `CX` never fired.  `hEC`/`hRC` below ARE the repaired conjuncts.
⚠ SCOPE: the `outcomes` line (`Pr[c[cb,cb+N) = e] = 1`) is a separate obligation `specTriple` does
not see — though `emFold_bands` does prove the record band ends holding `e`, which is its content. -/

theorem cxEM_binders : cxEMReq.binders = [("e", some ((SExpr.lit 2).pow emNE))] := rfl

theorem cxEM_assumes : cxEMReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "e") emExpBand) (.ketConst false emRecBand)) } := rfl

theorem cxEM_ensures : cxEMReq.ensures
    = some { ket := .w (.tensor (.ketConst false emExpBand) (.ketE (.var "e") emRecBand)) } := rfl

theorem cxEM_is_the_parse :
    (GadgetEnv.find cxGadgets "cxExpMeasure").map (·.body) = some emLoop := rfl

theorem cxEM_params :
    (GadgetEnv.find cxGadgets "cxExpMeasure").map (·.params)
      = some ["wExp", "expWire", "recBase", "numMults", "cb"] := rfl

/-! ### §14b THE ROW — one application of `MeasBasis.specTriple_of_expMeasure` -/

/-- ★★★★★★ **`80_CainXu2026`'s `cxExpMeasure` MEETS ITS SPEC** — the exponent band is released to
`|0⟩` and the record band ends holding `e`, at every `e` the `assumes` can carry.

★ THE WHOLE ROW IS THE THREE `rfl` PINS ABOVE PLUS THIS APPLICATION.  Everything else —
`Com.meas` on a basis state, the cell's classical map, the loop fold, the band invariant — is in
`Corpus/MeasBasis.lean` and is shared with `60_GE2021.prog`'s `gExpAllMeasure`. -/
theorem cxExpMeasure_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim EW CB RB N gf : Nat)
    (env : VarEnv)
    (hEW : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "expWire") = (EW : ℂ))
    (hEWH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "expWire").add emNE)
              = ((EW + N : Nat) : ℂ))
    (hRB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "recBase") = (RB : ℂ))
    (hRBH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "recBase").add emNE)
              = ((RB + N : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "e" (j : ℂ)) (SExpr.var "e")) = j)
    (hNg : emNEg.eval env [] = N)
    (hEWg : ∀ k : Nat, (GExpr.var "expWire").eval (("g", k) :: env) [] = EW)
    (hCBg : ∀ k : Nat, (GExpr.var "cb").eval (("g", k) :: env) [] = CB)
    (hRBg : ∀ k : Nat, (GExpr.var "recBase").eval (("g", k) :: env) [] = RB)
    (hEd : ∀ k : Nat, k < N → EW + k < dim) (hRd : ∀ k : Nat, k < N → RB + k < dim)
    (hCd : ∀ k : Nat, k < N → CB + k < dim)
    (hER : ∀ a b : Nat, a < N → b < N → EW + a ≠ RB + b)
    (hEC : ∀ a b : Nat, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b : Nat, a < N → b < N → RB + a ≠ CB + b)
    (C : BaseCom dim)
    (hC : (elabAt cxGadgets [] (gf + 6) env emLoop).toBaseCom [] dim env 0 = some C) :
    specTriple cxEMReq de F c dim C :=
  specTriple_of_expMeasure cxEMReq cxGadgets de F c dim EW CB RB N gf env
    cxEM_binders cxEM_assumes cxEM_ensures
    hEW hEWH hRB hRBH hX hNg hEWg hCBg hRBg hEd hRd hCd hER hEC hRC C hC

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS** at `numMults = 2, wExp = 1` (so `N = 2`), `expWire = 0`,
`recBase = 2`, `cb = 4`, `dim = 6` — a point the block's REPAIRED `requires` admits.

★ NON-DEGENERACY: `N = 2`, not `1`, so the loop's later trip must not disturb the earlier one;
`expWire + N = 2 = recBase` makes the exp/rec separation TIGHT; `cb = 4 > recBase + N = 4`… is
exactly tight too, so neither disjointness conjunct has slack to hide behind; and `dim = 6` leaves
the top record slot below the register top. -/
theorem cxExpMeasure_is_satisfiable :
    ∃ C : BaseCom 6,
      (elabAt cxGadgets [] (0 + 6)
          [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] emLoop).toBaseCom
          [] 6 [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] 0 = some C
      ∧ specTriple cxEMReq cxDefs 8
          { vars := [("numMults", ((2 : Nat) : ℂ)), ("wExp", ((1 : Nat) : ℂ)),
                     ("expWire", ((0 : Nat) : ℂ)), ("recBase", ((2 : Nat) : ℂ)),
                     ("cb", ((4 : Nat) : ℂ)), ("dim", ((6 : Nat) : ℂ))] } 6 C := by
  obtain ⟨C, hC⟩ : ∃ C : BaseCom 6,
      (elabAt cxGadgets [] (0 + 6)
          [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] emLoop).toBaseCom
          [] 6 [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] 0 = some C :=
    ⟨_, rfl⟩
  refine ⟨C, hC, cxExpMeasure_correct cxDefs 8 _ 6 0 4 2 2 0 _ ?_ ?_ ?_ ?_ ?_ rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (by intro k hk; omega) (by intro k hk; omega) (by intro k hk; omega)
    (by intro a b ha hb; omega) (by intro a b ha hb; omega) (by intro a b ha hb; omega) C hC⟩
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]; norm_num
  · intro j; simp [Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
