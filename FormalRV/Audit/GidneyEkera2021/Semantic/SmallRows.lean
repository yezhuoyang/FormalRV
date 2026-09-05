/-
  FormalRV.Audit.GidneyEkera2021.Semantic.SmallRows — the two rows that are one gate or one
  driver instantiation: `holdCtrl` and `hadamards`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom

qparmspec_def geHoldCtrlReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "holdCtrl"
qparmspec_def geHadReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "hadamards"

/-! ## §2 `holdCtrl` — ONE `X`, NO BINDER

The whole block, as parsed:

    gadget holdCtrl[q: ctrl + 1](ctrl):
      X(ctrl)

    spec holdCtrl:
      requires  ctrl < dim
      assumes   {{ |0⟩_q[ctrl] }}
      ensures   {{ |1⟩_q[ctrl] }}

★ It is the smallest genuine triple in the three papers: no binder, one wire, one gate.  It is
here FIRST because everything above it in the difficulty order reuses this exact skeleton —
`_lower` by `rfl` at a stated fuel, then §4's driver fed one basis action. -/

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**, so a block with only an
`assumes` is an obligation nobody can discharge.  This says the block below is a real target. -/
theorem geHoldCtrlReq_is_a_full_triple :
    (geHoldCtrlReq.assumes.isSome && geHoldCtrlReq.ensures.isSome) = true := rfl

theorem geHoldCtrlReq_names_its_unit : geHoldCtrlReq.unit = "holdCtrl" := rfl

/-- ★★ …and the two assertions are the ones this file's proof is about, PINNED against the parse.
⚠ Not decoration: §4's driver takes `hA`/`hE` as `rfl`, and a `.prog` edit that changed `|0⟩` to
`|+⟩` would silently move the driver onto a writer whose `isBasisWriter` is FALSE.  This line
breaks first. -/
theorem geHoldCtrlReq_assertions :
    geHoldCtrlReq.assumes
        = some { ket := .w (.ketConst false (.one .q (.var "ctrl"))) }
      ∧ geHoldCtrlReq.ensures
        = some { ket := .w (.ketConst true (.one .q (.var "ctrl"))) }
      ∧ geHoldCtrlReq.binders = [] :=
  ⟨rfl, rfl, rfl⟩

/-! ### §2a THE CIRCUIT — the parsed CALL, lowered

⚠⚠ THE FUEL IS PART OF THE STATEMENT, AND `F+1` IS NOT ENOUGH — measured, not guessed.  A `.call`
consumes one level and the LEAF consumes another (`Elab.elab_X` fires at `f+1`), so a one-gate
gadget lowers at `F+2`.  At `F+1` the body sits UN-ELABORATED at symbolic fuel and the `rfl` fails
with a metavariable mismatch that points at the call, not at the gate.  `CorpusArithCuccaro`'s
`ccMajCell_lower` is the same arithmetic at `F+4` (call + two `seq` + leaf). -/

theorem holdCtrl_lower (dim cw F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F+2) env
        (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X cw)) := by
  have h : (elabAt geGadgets [] (F+2) env
      (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X (0 + cw))) := rfl
  rw [h, Nat.zero_add]

/-! ### §2b THE ROW — §4's driver, fed one basis action

★ The action is `update _ cw true`: the `assumes` writes `false` on wire `cw`, `X` flips it, and
the `ensures` reads `true` there.  That is the ENTIRE content of the row; the driver discharges
the matrix algebra and the projector support. -/

/-- ★★★★ **`holdCtrl` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ `hlook` is what ties the block's variable name to the wire the circuit touches.  Without it the
row would be about `SExpr.var "ctrl"` evaluated in an arbitrary context — and an unbound name
evaluates to `0`, i.e. the row would silently be about wire 0 (`specFreeName` vacuity). -/
theorem holdCtrl_correct (F dim cw : Nat) (c : Ctx)
    (hlook : c.lookupVar "ctrl" = ((cw : ℕ) : ℂ)) (hdim : cw < dim) :
    specTriple geHoldCtrlReq geDefs F c dim (Com.embedU (BaseUCom.X cw)) := by
  have hw : Band.wires geDefs F c (Band.one Space.q (SExpr.var "ctrl")) = [cw] :=
    wires_one_q geDefs F c (SExpr.var "ctrl") cw (valN_var _ _ _ _ _ hlook)
  -- the assignment the `assumes` writer names, and what it reads on `cw`.
  set g : BasisFn := basisOf geDefs F c (.ketConst false (.one .q (.var "ctrl"))) (fun _ => false)
    with hg
  have hgcw : g cw = false := by
    simp [hg, basisOf, hw, setAt]
  refine specTriple_of_basis_relabel geHoldCtrlReq geDefs F c dim _ _ _
    (fun _ => update g cw true) rfl rfl rfl rfl ?_
  show (∀ p ∈ writerCells geDefs F c (.ketConst true (.one .q (.var "ctrl"))),
          p.1 < dim ∧ (update g cw true) p.1 = p.2)
       ∧ c_eval (Com.embedU (BaseUCom.X cw)) (pureOf dim g) = pureOf dim (update g cw true)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw, List.zipIdx, List.map_cons, List.map_nil,
               List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨hdim, by simp [update]⟩
  · have := c_eval_x_basis dim cw hdim g
    rw [hgcw] at this
    simpa [pureOf] using this

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `holdCtrl_correct` takes two hypotheses; a row whose
hypotheses were unsatisfiable would be green and empty (`unsatisfiable-hypothesis-passes-every-gate`).
This discharges both at the LIBRARY context — `ctxOf` of the block's own parse — so the witness is
not a hand-built `Ctx` chosen to make the lookup work. -/
theorem holdCtrl_meets_its_spec (F dim cw : Nat) (hdim : cw < dim) :
    specTriple geHoldCtrlReq geDefs F (ctxOf geHoldCtrlReq dim [("ctrl", cw)]) dim
      (Com.embedU (BaseUCom.X cw)) :=
  holdCtrl_correct F dim cw _ (by simp [ctxOf, natEnv, Ctx.lookupVar]) hdim

/-- ★ …and the CIRCUIT half at the same instance: the object the row is about IS what the parsed
call lowers to.  ⚠ Stated separately on purpose — `holdCtrl_correct` alone would be a claim about
a `BaseCom` that nothing connects to `60_GE2021.prog`. -/
theorem holdCtrl_spec_is_about_the_parsed_call (F dim cw : Nat) (hdim : cw < dim)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets [] (F+2) env
          (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple geHoldCtrlReq geDefs F (ctxOf geHoldCtrlReq dim [("ctrl", cw)]) dim C :=
  ⟨_, holdCtrl_lower dim cw F env venv, holdCtrl_meets_its_spec F dim cw hdim⟩

/-- ⚠ …and the hypothesis IS inhabited, at a concrete width. -/
theorem holdCtrl_is_satisfiable :
    ∃ C : BaseCom 4,
      (elabAt geGadgets [] 2 [] (Circ.call "holdCtrl" [GExpr.lit 3] MapExpr.idM)).toBaseCom
          [] 4 [] 0 = some C
      ∧ specTriple geHoldCtrlReq geDefs 0 (ctxOf geHoldCtrlReq 4 [("ctrl", 3)]) 4 C :=
  holdCtrl_spec_is_about_the_parsed_call 0 4 3 (by omega) [] []

/-! ## §3 ★★★★★★ `hadamards` — THE FIRST **Σ** ROW IN THIS LANE, AND IT IS AN INSTANTIATION

★★ `60_GE2021.prog`'s `hadamards` body is **the same TERM** `50_Shor.prog`'s `nparH` and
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

theorem geHad_binders : geHadReq.binders = [] := rfl

theorem geHad_assumes : geHadReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

theorem geHad_ensures : geHadReq.ensures
    = some { ket := (Ket.sum "e" ((SExpr.lit 2).pow (SExpr.var "n"))
        (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          (.w (.ketE (.var "e")
            (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))))))) } := rfl

/-- ★★★ **THE BODY IS `Ex1.hLayer`.**  This `rfl` is what licenses reusing `hLayer_lowers`; if
`60_GE2021.prog`'s text ever drifts from the shared H-layer shape, this line breaks first. -/
theorem geHad_body :
    (geGadgets.find? (fun d => d.name == "hadamards")).map GadgetDef.body
      = some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

/-- the PARSE lowers to `Ex1.hBandCom` — quoted from `hLayer_lowers`, not re-derived. -/
theorem geHad_lower (dim base n f : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt geGadgets [] (f + 2) [("base", base), ("n", n)]
          (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
        [("base", base), ("n", n)] 0
      = some (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  FormalRV.QParam.Ex1.hLayer_lowers geGadgets [] f dim [("base", base), ("n", n)]
    "base" "n" "i" (by decide) base n rfl rfl

set_option maxHeartbeats 1000000 in
/-- ★ the Hadamard layer, reached through a CALL.  ⚠ `Ex1.hBandCom` is the CONTIGUOUS band, and
`hBandCom_eq_hBandComW` is what lets §14d′'s family-indexed bridge lower it. -/
theorem hadamards_lower (dim regBase cm F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F + 3) env
        (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)).toBaseCom
        [] dim venv 0
      = some (FormalRV.QParam.Ex1.hBandCom dim regBase cm) := by
  have h : elabAt geGadgets [] (F + 3) env
      (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun k => elabAt geGadgets [] (F + 1) (("i", 0 + k) :: env)
          (Circ.H (GExpr.add (GExpr.lit regBase) (GExpr.var "i"))))
        (cm - 0) := rfl
  rw [h, Nat.sub_zero, FormalRV.QParam.Ex1.hBandCom_eq_hBandComW]
  refine toBaseCom_unrollAsc_HW venv (fun i => regBase + i) _ (fun k => ?_) cm
  show some (Com.embedU (BaseUCom.H (0 + (regBase + (0 + k)))))
     = some (Com.embedU (BaseUCom.H (regBase + k)))
  rw [show 0 + (regBase + (0 + k)) = regBase + k from by omega]

/-- ★★★★★★ **`60_GE2021.prog`'s `hadamards` MEETS ITS SPEC.** -/
theorem geHad_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim base n : Nat)
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple geHadReq de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  specTriple_of_hband geHadReq de F c dim "e" (.var "base") (.var "n") base n
    geHad_binders geHad_assumes geHad_ensures hfit hB hH hbnd hS

/-- ⚠⚠ ANTI-VACUITY at `base = 0`, `n = 1`, `dim = 1`. -/
theorem geHad_is_satisfiable (de : DefEnv) (F : Nat) :
    specTriple geHadReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) := by
  refine geHad_correct de F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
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


end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
