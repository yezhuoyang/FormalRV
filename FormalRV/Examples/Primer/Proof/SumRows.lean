import FormalRV.Examples.Primer.Proof.PhaseRows

/-!
# Primer rows: the nparH and hLayerCollapsed sum rows

This part proves the first two Σ rows. `nparH_correct` is the first row with a sum `ensures`.
`hLayer_correct` proves `hLayerCollapsed`, a Σ with a relative phase, after the value step that reads
the parsed `hIter` as the parity case split (`delta_value`, `hIter_value`). Both rows have a
`*_row_is_satisfiable` witness.
-/

open FormalRV.QParamSpec.BasisZeroAt

namespace FormalRV.QParamSpec.CorpusPrimer

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §11 `nparH` — the first Σ row -/

qparmspec_def nparHReq from "FormalRV/Examples/Primer/primer.prog" for "nparH"

/-- **`nparH`'s BODY IS `Ex1.hLayer`** — the corpus gadget and the shipped H-band example are
    the same term. -/
theorem nparH_body :
    (primerGadgets.find? (fun d => d.name == "nparH")).map GadgetDef.body
      = some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

theorem nparH_binders : nparHReq.binders = [] := rfl

theorem nparH_assumes : nparHReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") (.add (.var "base") (.var "n")))) } := rfl

theorem nparH_ensures : nparHReq.ensures
    = some { ket := (Ket.sum "x" (.pow (.lit 2) (.var "n"))
        (.smul (.div (.lit 1) (.sqrt (.pow (.lit 2) (.var "n"))))
          (.w (.ketE (.var "x")
            (.range .q (.var "base") (.add (.var "base") (.var "n"))))))) } := rfl

/-- **…AND IT LOWERS TO `Ex1.hBandCom`** — `hLayer_lowers` applied to the corpus's own
    parsed body.  Nothing is re-derived: `nparH_body` says the parse IS `hLayer`, and the shipped
    example says `hLayer` lowers to `hBandCom`. -/
theorem nparH_lower (dim base n f : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt primerGadgets [] (f + 2) [("base", base), ("n", n)]
          (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
        [("base", base), ("n", n)] 0
      = some (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  FormalRV.QParam.Ex1.hLayer_lowers primerGadgets [] f dim [("base", base), ("n", n)]
    "base" "n" "i" (by decide) base n rfl rfl

-- `foldl_setAt_false` MOVED to `BasisRail` §14d — `Shor` needs it too.

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **`nparH` MEETS ITS SPEC — the corpus's first Σ ROW.**

`H` on every wire of `q[base, base+n)` takes `|0…0⟩` to the uniform superposition.  The whole row
is Rail §14d's `specTriple_of_hband` at this file's block: the mathematics is
`Ex1.bandMat_on_zeros_norm`, the parse-to-state join is `toVec_uniform_band`, and neither is
re-derived here.

`Shor.prog` declares the SAME block with binder `v` instead of `x`, which is why the driver is
parametric in the binder name and lives in Rail (`prove-parametrically-never-instantiate`).

`nparH` has NO block binders — the `x` is bound by the `Σ` INSIDE the ket, which is why the band
hypotheses are stated under `c.withVar "x" z` and `hfit` is not. -/
theorem nparH_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim base n : Nat)
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple nparHReq de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  BasisRail.specTriple_of_hband nparHReq de F c dim "x" (.var "base") (.var "n") base n
    nparH_binders nparH_assumes nparH_ensures hfit hB hH hbnd hS

/-- **THE ANTI-VACUITY WITNESS.**  `nparH_correct` carries FOUR evaluation hypotheses, and the
    normalisation one (`hS`, which must produce `1/√(2ⁿ)` through `SExpr.evalF`'s `.re`-taking
    `sqrt` arm) is exactly the kind that can be quietly unsatisfiable.  At `base = 0`, `n = 1`,
    `dim = 1` all four are discharged, so the row is a theorem about an inhabited hypothesis set. -/
theorem nparH_row_is_satisfiable (de : DefEnv) (F : Nat) :
    specTriple nparHReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) := by
  refine nparH_correct de F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine evalF_add_nat _ _ _ _ _ 0 1 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 1 (evalF_lit_any _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar]
  · intro z
    set cc : Ctx :=
      ({ vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } : Ctx).withVar "x" z with hcc
    have hp : SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ 1 : Nat) : ℂ) := by
      refine valN_pow _ _ _ _ _ 2 1 (evalF_lit_any _ _ _ _) ?_
      refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    -- `.div`/`.sqrt` need `conv_lhs => rw [SExpr.evalF]`; `show` cannot see through them.
    rw [show SExpr.evalF de F cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          = SExpr.evalF de F cc (SExpr.lit 1)
            / SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
        from by conv_lhs => rw [SExpr.evalF]]
    rw [evalF_lit_any,
        show SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
            = ((Real.sqrt (SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n"))).re : ℝ) : ℂ)
          from by conv_lhs => rw [SExpr.evalF],
        hp]
    norm_num

/-! ## §12 `hLayerCollapsed` — a Σ with a relative phase

This is NOT `nparH` again.  `nparH`'s Σ is a UNIFORM superposition over a band and §14d maps it
onto `Ex1.uniformBand`.  This one is `n` `H`s on ONE wire, and its `ensures` carries `hIter`, whose
odd branch is `(-1)^(v*b)/√2` — a RELATIVE phase inside the Σ, which the density genuinely sees.

The mathematics is `H² = I`: the whole claim is that `H^n` is `I` at even `n` and `H` at odd `n`,
and `hIter` is exactly that case split written in the `.prog`. -/

qparmspec_def hLayerReq from "FormalRV/Examples/Primer/primer.prog"
  for "hLayerCollapsed"

theorem hLayer_binders : hLayerReq.binders = [("v", some (.lit 2))] := rfl

theorem hLayer_assumes : hLayerReq.assumes
    = some { ket := .w (.ketE (.var "v") (.one .q (.var "base"))) } := rfl

theorem hLayer_ensures : hLayerReq.ensures
    = some { ket := (Ket.sum "b" (.lit 2)
        (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
          (.w (.ketE (.var "b") (.one .q (.var "base")))))) } := rfl

/-- **`hLayerCollapsed`'s BODY IS `n` `H`s ON THE SAME WIRE** — note `H(base)`, not
    `H(base+i)`: the loop binder does not reach the gate. -/
theorem hLayer_body :
    (primerGadgets.find? (fun d => d.name == "hLayerCollapsed")).map GadgetDef.body
      = some (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "base"))) := rfl

/-- …and it lowers to `n` copies of the SAME `embedU`. -/
theorem hLayer_lower (dim : Nat) (env : VarEnv) (g off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "base")))).toBaseCom [] dim env off
      = some ((List.range ((GExpr.var "n").eval env [])).foldl
          (fun acc _ => Com.useq acc
            (Com.embedU (BaseUCom.H (off + (GExpr.var "base").eval env [])))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.lower_unrollAsc_eq (fun k => by
    rw [FormalRV.QParam.elab_H]; rfl) _

/-! ### §12b The value step — the parsed `hIter` is the parity case split

`hIter` is NOT recursive (unlike `djF`), so there is no fuel bound to carry — but it CALLS
`delta`, so it costs two `.app` levels rather than one.  That is why the statements below are at
`F + 2`. -/

private abbrev hIterBody : SExpr :=
  .add (.mul (.sub (.lit 1) (.mod (.var "n") (.lit 2)))
             (.app "delta" [.var "b", .var "v"]))
       (.mul (.mod (.var "n") (.lit 2))
             (.div (.pow (.neg (.lit 1)) (.mul (.var "v") (.var "b")))
                   (.sqrt (.lit 2))))

theorem hIter_lookup : primerDefs.find? (fun p => p.1 == "hIter")
    = some ("hIter", { params := ["n", "v", "b"], body := hIterBody }) := rfl

theorem delta_lookup : primerDefs.find? (fun p => p.1 == "delta")
    = some ("delta", { params := ["x", "y"],
                       body := SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0) }) :=
  rfl

theorem hIter_unfold (F : Nat) (c : Ctx) (nE vE bE : SExpr) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "hIter" [nE, vE, bE])
      = SExpr.evalF primerDefs F
          { c with vars := [("n", SExpr.evalF primerDefs F c nE),
                            ("v", SExpr.evalF primerDefs F c vE),
                            ("b", SExpr.evalF primerDefs F c bE)] ++ c.vars }
          hIterBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hIter_lookup]
  rfl

theorem delta_unfold (F : Nat) (c : Ctx) (xE yE : SExpr) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "delta" [xE, yE])
      = SExpr.evalF primerDefs F
          { c with vars := [("x", SExpr.evalF primerDefs F c xE),
                            ("y", SExpr.evalF primerDefs F c yE)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "x") (.var "y") (.lit 1) (.lit 0)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [delta_lookup]
  rfl

theorem hctx_n (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("n",p),("v",q),("b",r)] ++ c.vars } : Ctx).lookupVar "n" = p := rfl
theorem hctx_v (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("n",p),("v",q),("b",r)] ++ c.vars } : Ctx).lookupVar "v" = q := rfl
theorem hctx_b (c : Ctx) (p q r : ℂ) :
    ({ c with vars := [("n",p),("v",q),("b",r)] ++ c.vars } : Ctx).lookupVar "b" = r := rfl

/-- **`delta` IS THE KRONECKER DELTA**, over any argument expressions with known values. -/
theorem delta_value_gen (F : Nat) (c : Ctx) (xE yE : SExpr) (x y : Nat)
    (hx : SExpr.evalF primerDefs F c xE = (x : ℂ))
    (hy : SExpr.evalF primerDefs F c yE = (y : ℂ)) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "delta" [xE, yE])
      = (if x = y then (1 : ℂ) else 0) := by
  rw [delta_unfold, hx, hy]
  refine (valN_iteCmp_eq primerDefs F _ _ _ _ _ x y (if x = y then 1 else 0)
    (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    (fun h => by rw [ite_eq_left h]; exact evalF_lit_any _ _ _ _)
    (fun h => by rw [ite_eq_right h]; exact evalF_lit_any _ _ _ _)).trans ?_
  by_cases h : x = y <;> simp [h]

theorem delta_value (F : Nat) (c : Ctx) (x y : Nat) :
    SExpr.evalF primerDefs (F + 1) c (SExpr.app "delta" [.lit x, .lit y])
      = (if x = y then (1 : ℂ) else 0) :=
  delta_value_gen F c _ _ x y (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

/-- **THE PARSED `hIter` IS THE PARITY CASE SPLIT — stated as the FILE writes it.**

No case analysis here: the theorem is the `.prog` expression with its three sub-values named, so a
row that consumes it does the splitting.  Two `.app` levels (`hIter` calls `delta`), hence
`F + 2`; but `hIter` is NOT recursive, so unlike `djF` there is no fuel BOUND to carry. -/
theorem hIter_value_gen (F : Nat) (c : Ctx) (nE vE bE : SExpr) (N v b : Nat)
    (hnE : SExpr.evalF primerDefs (F + 1) c nE = ((N : Nat) : ℂ))
    (hvE : SExpr.evalF primerDefs (F + 1) c vE = ((v : Nat) : ℂ))
    (hbE : SExpr.evalF primerDefs (F + 1) c bE = ((b : Nat) : ℂ)) :
    SExpr.evalF primerDefs (F + 2) c (SExpr.app "hIter" [nE, vE, bE])
      = (1 - ((N % 2 : Nat) : ℂ)) * (if b = v then (1 : ℂ) else 0)
        + ((N % 2 : Nat) : ℂ)
          * (((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)) := by
  rw [hIter_unfold (F + 1) c, hnE, hvE, hbE]
  set c' : Ctx :=
    { c with vars := [("n", ((N : Nat) : ℂ)), ("v", ((v : Nat) : ℂ)), ("b", ((b : Nat) : ℂ))]
               ++ c.vars } with hc'
  -- FUEL-GENERAL: `delta` is called one level down, so a fuel-`F+1`-only fact does not reach it.
  have hnv : ∀ G, SExpr.evalF primerDefs G c' (SExpr.var "n") = ((N : Nat) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ (hctx_n c _ _ _)
  have hvv : ∀ G, SExpr.evalF primerDefs G c' (SExpr.var "v") = ((v : Nat) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ (hctx_v c _ _ _)
  have hbv : ∀ G, SExpr.evalF primerDefs G c' (SExpr.var "b") = ((b : Nat) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ (hctx_b c _ _ _)
  have hmod : SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "n").mod (SExpr.lit 2))
      = ((N % 2 : Nat) : ℂ) :=
    valN_mod primerDefs (F + 1) c' _ _ N 2 (hnv _) (evalF_lit_any _ _ _ _) (by norm_num)
  have hdel : SExpr.evalF primerDefs (F + 1) c' (SExpr.app "delta" [.var "b", .var "v"])
      = (if b = v then (1 : ℂ) else 0) :=
    delta_value_gen F c' _ _ b v (hbv _) (hvv _)
  have hneg1 : SExpr.evalF primerDefs (F + 1) c' (SExpr.neg (SExpr.lit 1)) = (-1 : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c' (SExpr.neg (SExpr.lit 1))
          = -(SExpr.evalF primerDefs (F + 1) c' (SExpr.lit 1))
        from by conv_lhs => rw [SExpr.evalF], evalF_lit_any]
    norm_num
  have hexp : SExpr.evalF primerDefs (F + 1) c'
        ((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b")))
      = ((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) := by
    rw [show SExpr.evalF primerDefs (F + 1) c'
            ((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b")))
          = (SExpr.evalF primerDefs (F + 1) c' (SExpr.neg (SExpr.lit 1)))
            ^ toI (SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "v").mul (SExpr.var "b")))
        from by conv_lhs => rw [SExpr.evalF],
        hneg1, evalF_mul_nat primerDefs (F + 1) c' _ _ v b (hvv _) (hbv _),
        show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
  have hsq : SExpr.evalF primerDefs (F + 1) c' (SExpr.sqrt (SExpr.lit 2))
      = (Real.sqrt 2 : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c' (SExpr.sqrt (SExpr.lit 2))
          = ((Real.sqrt (SExpr.evalF primerDefs (F + 1) c' (SExpr.lit 2)).re : ℝ) : ℂ)
        from by conv_lhs => rw [SExpr.evalF], evalF_lit_any]
    norm_num
  have hsub : SExpr.evalF primerDefs (F + 1) c'
        ((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2)))
      = 1 - ((N % 2 : Nat) : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c'
            ((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2)))
          = SExpr.evalF primerDefs (F + 1) c' (SExpr.lit 1)
            - SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "n").mod (SExpr.lit 2))
        from by conv_lhs => rw [SExpr.evalF], evalF_lit_any, hmod]
    norm_num
  have hdiv : SExpr.evalF primerDefs (F + 1) c'
        (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
          (SExpr.sqrt (SExpr.lit 2)))
      = ((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) / (Real.sqrt 2 : ℂ) := by
    rw [show SExpr.evalF primerDefs (F + 1) c'
            (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
              (SExpr.sqrt (SExpr.lit 2)))
          = SExpr.evalF primerDefs (F + 1) c'
              ((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b")))
            / SExpr.evalF primerDefs (F + 1) c' (SExpr.sqrt (SExpr.lit 2))
        from by conv_lhs => rw [SExpr.evalF], hexp, hsq]
  rw [show SExpr.evalF primerDefs (F + 1) c' hIterBody
        = SExpr.evalF primerDefs (F + 1) c'
            (((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2))).mul
              (SExpr.app "delta" [.var "b", .var "v"]))
          + SExpr.evalF primerDefs (F + 1) c'
            (((SExpr.var "n").mod (SExpr.lit 2)).mul
              (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
                (SExpr.sqrt (SExpr.lit 2))))
      from by conv_lhs => rw [SExpr.evalF]]
  rw [show SExpr.evalF primerDefs (F + 1) c'
          (((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2))).mul
            (SExpr.app "delta" [.var "b", .var "v"]))
        = SExpr.evalF primerDefs (F + 1) c'
            ((SExpr.lit 1).sub ((SExpr.var "n").mod (SExpr.lit 2)))
          * SExpr.evalF primerDefs (F + 1) c' (SExpr.app "delta" [.var "b", .var "v"])
      from by conv_lhs => rw [SExpr.evalF],
      show SExpr.evalF primerDefs (F + 1) c'
          (((SExpr.var "n").mod (SExpr.lit 2)).mul
            (((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
              (SExpr.sqrt (SExpr.lit 2))))
        = SExpr.evalF primerDefs (F + 1) c' ((SExpr.var "n").mod (SExpr.lit 2))
          * SExpr.evalF primerDefs (F + 1) c'
            ((((SExpr.neg (SExpr.lit 1)).pow ((SExpr.var "v").mul (SExpr.var "b"))).div
              (SExpr.sqrt (SExpr.lit 2))))
      from by conv_lhs => rw [SExpr.evalF],
      hsub, hdel, hmod, hdiv]


/-- the literal-argument instance. -/
theorem hIter_value (F : Nat) (c : Ctx) (N v b : Nat) :
    SExpr.evalF primerDefs (F + 2) c (SExpr.app "hIter" [.lit N, .lit v, .lit b])
      = (1 - ((N % 2 : Nat) : ℂ)) * (if b = v then (1 : ℂ) else 0)
        + ((N % 2 : Nat) : ℂ)
          * (((-1 : ℂ) ^ ((v * b : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)) :=
  hIter_value_gen F c _ _ _ N v b (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

/-! ### §12c `hLayerCollapsed` meets its spec -/

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **`n` `H`s ON ONE WIRE MEET THE CORPUS SPEC**, ∀ `dim`, ∀ `n`, ∀ `v < 2`.

The whole content is `H² = I`: `BasisAsc.c_eval_hRepeat` (`Basis/AscProductBasis`) gives the
channel as `I` at even `n` and `H` at odd `n`, and §12b's `hIter_value` says the parsed
coefficients are exactly that case split.
The row matches them.

Not a Σ like `nparH`'s: this one carries a RELATIVE phase, `(-1)^(v*b)/√2`, which the density
does see. `v < 2` is what makes `(-1)^v` and `Nat.testBit v 0` agree — the binder earns its keep
here exactly as it did in `kickbackCX`. -/
theorem hLayer_correct (F : Nat) (c : Ctx) (dim B N : Nat) (hB : B < dim)
    -- FUEL-GENERAL, all three: the Σ re-reads them one level down.  A var lookup consumes no
    -- fuel, so this costs nothing to state and a fuel-specific version simply would not reach.
    (hBv : ∀ (G : Nat) (z : ℂ), SExpr.evalF primerDefs G (c.withVar "v" z) (SExpr.var "base")
            = ((B : Nat) : ℂ))
    (hBv' : ∀ (G : Nat) (z w : ℂ),
      SExpr.evalF primerDefs G ((c.withVar "v" z).withVar "b" w) (SExpr.var "base")
        = ((B : Nat) : ℂ))
    (hNv : ∀ (G : Nat) (z w : ℂ),
      SExpr.evalF primerDefs G ((c.withVar "v" z).withVar "b" w) (SExpr.var "n")
        = ((N : Nat) : ℂ))
    (hbnd : ∀ z : ℂ, toN (SExpr.evalF primerDefs (F + 2) (c.withVar "v" z) (SExpr.lit 2)) = 2) :
    specTriple hLayerReq primerDefs (F + 2) c dim
      ((List.range N).foldl
        (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.H B))) Com.cskip) := by
  refine BasisRail.specTriple_of_conjugation hLayerReq primerDefs (F + 2) c dim _
    (if N % 2 = 0 then 1 else uc_eval (BaseUCom.H B : BaseUCom dim))
    (FormalRV.QParamSpec.BasisAsc.c_eval_hRepeat dim B hB N) _ _ hLayer_assumes hLayer_ensures rfl ?_
  rw [hLayer_binders]
  intro jv hjv
  rw [show toN (SExpr.evalF primerDefs (F + 2) c (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hjv
  set cc : Ctx := c.withVar "v" ((jv : Nat) : ℂ) with hcc
  -- the ASSUMES basis state
  have hpre : Ket.toVec primerDefs (F + 2) cc dim
        (.w (.ketE (.var "v") (.one .q (.var "base"))))
      = f_to_vec dim (setAt (fun _ => false) B (Nat.testBit jv 0)) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    have hw : Band.wires primerDefs (F + 2) cc (Band.one Space.q (SExpr.var "base")) = [B] := by
      simp [Band.wires, hcc, valN_toN (hBv _ _)]
    have hv : toN (SExpr.evalF primerDefs (F + 2) cc (SExpr.var "v")) = jv := by
      refine valN_toN ?_
      refine valN_var _ _ _ _ _ ?_
      rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    simp [basisOf, writeBits, hw, hv, List.zipIdx]
  -- each Σ branch: the parsed coefficient times the basis ket it names
  have hbr : ∀ j : Nat,
      Ket.toVec primerDefs (F + 2) (cc.withVar "b" ((j : Nat) : ℂ)) dim
        (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
          (.w (.ketE (.var "b") (.one .q (.var "base")))))
      = ((1 - ((N % 2 : Nat) : ℂ)) * (if j = jv then (1 : ℂ) else 0)
          + ((N % 2 : Nat) : ℂ) * (((-1 : ℂ) ^ ((jv * j : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)))
        • f_to_vec dim (setAt (fun _ => false) B (Nat.testBit j 0)) := by
    intro j
    have hvj : ∀ G, SExpr.evalF primerDefs G (cc.withVar "b" ((j : Nat) : ℂ)) (SExpr.var "v")
        = ((jv : Nat) : ℂ) := by
      intro G; refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    have hbj : ∀ G, SExpr.evalF primerDefs G (cc.withVar "b" ((j : Nat) : ℂ)) (SExpr.var "b")
        = ((j : Nat) : ℂ) := by
      intro G; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
    rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl,
        hIter_value_gen F _ _ _ _ N jv j (by rw [hcc]; exact hNv _ _ _) (hvj _) (hbj _)]
    congr 2
    have hw : Band.wires primerDefs (F + 2) (cc.withVar "b" ((j : Nat) : ℂ))
        (Band.one Space.q (SExpr.var "base")) = [B] := by
      simp [Band.wires, hcc, valN_toN (hBv' _ _ _)]
    simp [basisOf, writeBits, hw, valN_toN (hbj _), List.zipIdx]
  have hpost : Ket.toVec primerDefs (F + 2) cc dim
        (Ket.sum "b" (.lit 2)
          (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
            (.w (.ketE (.var "b") (.one .q (.var "base"))))))
      = ((1 - ((N % 2 : Nat) : ℂ)) * (if 0 = jv then (1 : ℂ) else 0)
          + ((N % 2 : Nat) : ℂ) * (((-1 : ℂ) ^ ((jv * 0 : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)))
        • f_to_vec dim (setAt (fun _ => false) B (Nat.testBit 0 0))
        + (((1 - ((N % 2 : Nat) : ℂ)) * (if 1 = jv then (1 : ℂ) else 0)
          + ((N % 2 : Nat) : ℂ) * (((-1 : ℂ) ^ ((jv * 1 : Nat) : ℤ)) / (Real.sqrt 2 : ℂ)))
        • f_to_vec dim (setAt (fun _ => false) B (Nat.testBit 1 0)) + 0) := by
    rw [toVec_sum, show toN (SExpr.evalF primerDefs (F + 2) cc (SExpr.lit 2)) = 2 from by
          simp [SExpr.evalF, toN, toI]]
    -- `toVec_sum`'s `(j : ℂ)` coerces the LIST; `map_flatMap_singleton` turns it back into a
    -- map over ℕ, and it must go through `simp` (the `do`-notation form is not syntactically a
    -- `flatMap`).  Same trap as Rail §14d's.
    rw [show List.range 2 = [0, 1] from rfl]
    have h0 := hbr 0
    have h1 := hbr 1
    norm_num at h0 h1
    simp [BasisRail.map_flatMap_singleton, h0, h1]
  -- the `|0⟩`/`|1⟩` cells the two branches name
  have hset : ∀ w : Bool, setAt (fun _ => false) B w
      = FormalRV.Framework.update (setAt (fun _ => false) B (Nat.testBit jv 0)) B w := by
    intro w; funext k
    simp only [setAt, FormalRV.Framework.update]
    by_cases hk : k = B <;> simp [hk]
  -- the residual `underBinders … []` again — `show` strips it, `rw` cannot.
  show (if N % 2 = 0 then 1 else uc_eval (BaseUCom.H B : BaseUCom dim))
        * Ket.toVec primerDefs (F + 2) cc dim
            (.w (.ketE (.var "v") (.one .q (.var "base"))))
      = Ket.toVec primerDefs (F + 2) cc dim
          (Ket.sum "b" (.lit 2)
            (.smul (.app "hIter" [.var "n", .var "v", .var "b"])
              (.w (.ketE (.var "b") (.one .q (.var "base"))))))
  rw [hpre, hpost]
  by_cases hpar : N % 2 = 0
  · rw [ite_eq_left hpar, hpar, Matrix.one_mul]
    interval_cases jv <;> norm_num
  · have hpar1 : N % 2 = 1 := by omega
    rw [ite_eq_right hpar, hpar1,
        FormalRV.Framework.f_to_vec_H_uc_eval dim B hB
          (setAt (fun _ => false) B (Nat.testBit jv 0))]
    rw [← hset false, ← hset true,
        show setAt (fun _ => false) B (Nat.testBit jv 0) B = Nat.testBit jv 0 from by
          simp [setAt]]
    interval_cases jv <;>
      simp [FormalRV.QParam.Ex1.sqrt2_half_eq_inv, neg_smul] <;> module


open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **THE ANTI-VACUITY WITNESS.**  All five hypotheses are inhabited at `base = 0`, `n = 1`,
    `dim = 1`.  `n = 1`, not `0`: at `n = 0` the channel is the empty fold and the row would hold
    for the trivial reason, exercising neither `H` nor the odd branch of `hIter`. -/
theorem hLayer_row_is_satisfiable (F : Nat) :
    specTriple hLayerReq primerDefs (F + 2)
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      ((List.range 1).foldl
        (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.H 0))) Com.cskip) := by
  refine hLayer_correct F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro G z; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro G z w; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro G z w; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z; simp [SExpr.evalF, toN, toI]

end FormalRV.QParamSpec.CorpusPrimer
