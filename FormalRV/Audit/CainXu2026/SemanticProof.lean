/-
  FormalRV.Audit.CainXu2026.SemanticProof — ★★★★★ **CAIN–XU's `assumes`/`ensures` COLUMN,
  GADGET BY GADGET, AS THE PARSE OF `80_CainXu2026.prog`.**

  ⚠ REBUILD MARKER 2026-08-25/a: a `.prog` edit does NOT invalidate this olean (lake does not track
  `.prog`, and `touch` does not help — it hashes content).  After editing `80_CainXu2026.prog`,
  change THIS file or every constant below silently keeps the OLD parse.

  ## ★★★ WHAT THIS FILE IS

  The SEMANTIC half of the audit, beside `ResourceProof.lean`'s COST half and on the same canonical
  path.  `FormalRV/Audit/GidneyEkera2021/SemanticProof.lean` is the template; two lemma shapes per
  row and nothing else:

    `<g>_lower`   : `(elabAt cxGadgets … (Circ.call "<g>" …)).toBaseCom … = some <C>`
    `<g>_correct` : `specTriple <parsedReq> cxDefs <fuel> <ctx> dim <C>`

  ⚠⚠ **THE OBLIGATION IS THE PARSE.**  Every `specTriple` below is applied to a `qparmspec_def`
  constant the elaborator reads off `80_CainXu2026.prog` — never to a `SpecBlock` written in Lean.

  ## ★★ WHY CAIN–XU FIRST

  Measured over all 77 spec blocks of the three papers on 2026-08-25: **36 are basis-reachable**
  (gadget body `X`/`CX`/`CCX` only, transitively through its calls, AND both assertions plain
  kets), and **26 of those 36 are in this file**.  GE2021 contributes 7 and Gidney2025 exactly 1 —
  22 of Gidney2025's 25 blocks reach `measure`/`CZ`/`H`, which have no `gate_*_acts_on_basis` and
  never will.  That is the measurement/phase layer, not effort.

  ## ★★ NOTHING IS RE-DERIVED

  `FormalRV/QParamSpec/Corpus/Rail.lean` is the whole calculus: §2's gate corollaries, §4's
  `specTriple_of_basis_relabel`, §13's `c_eval_useq_basis`, §9e's one-wire band.  This file
  contributes no semantics.

  ## ⚠⚠ WHAT IS AND IS NOT PROVED HERE

  `specTriple` is the `assumes ⟹ ensures` column ONLY, and it is PHASE-BLIND.  `outcomes` and
  `resource` are separate obligations; neither is touched here.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding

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

/-! ## §1 THE FILE, BOUND -/

prog_env cxGadgets from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
qparmspec_defs cxDefs from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"

qparmspec_def cxMAJReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cuccaroMAJ"
qparmspec_def cxUMAReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cuccaroUMA"

/-- ★ ANTI-DRIFT: the file's shape, pinned.  Same number `ProgramProof.lean` pins, deliberately —
the two readers must not come to be about different files. -/
theorem cxGadgets_count : cxGadgets.length = 63 := rfl

theorem cxMAJReq_names_its_unit : cxMAJReq.unit = "cuccaroMAJ" := rfl
theorem cxUMAReq_names_its_unit : cxUMAReq.unit = "cuccaroUMA" := rfl

/-! ## §2 ★★★ READING `maj3` — the ONE way (Rail §3's recipe, at THIS file's `DefEnv`)

⚠⚠ A `define` THAT DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY (`SExpr.evalF`'s `.app` arm returns
`0` both when the name is missing and when the fuel runs out).  A row proved against `de = []`
would be a claim about the constant `0` and would still be green.  Hence: the parsed `cxDefs`, and
a `rfl` lookup pin. -/

/-- the `.prog`'s own line, as the kernel reads it:
`define maj3(u, v, z) = z ⊕ ((u ⊕ z) * (v ⊕ z))`. -/
theorem maj3_lookup : cxDefs.find? (fun p => p.1 == "maj3")
    = some ("maj3", { params := ["u","v","z"],
                      body := SExpr.xor (.var "z")
                                (SExpr.mul (SExpr.xor (.var "u") (.var "z"))
                                           (SExpr.xor (.var "v") (.var "z"))) }) := rfl

theorem maj3_unfold (F : Nat) (c : Ctx) (U V Z : SExpr) :
    SExpr.evalF cxDefs (F+1) c (SExpr.app "maj3" [U, V, Z])
      = SExpr.evalF cxDefs F
          { c with vars := [("u", SExpr.evalF cxDefs F c U),
                            ("v", SExpr.evalF cxDefs F c V),
                            ("z", SExpr.evalF cxDefs F c Z)] ++ c.vars }
          (SExpr.xor (.var "z")
            (SExpr.mul (SExpr.xor (.var "u") (.var "z")) (SExpr.xor (.var "v") (.var "z")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [maj3_lookup]
  rfl

/-- ★★★★ `maj3` AS A VALUE.  ⚠ Fuel `F+1`: `.app` is the only fuel-consuming arm and the body has
no further call in it, so one level is exactly enough — and stating it at `F` would make the whole
`ensures` cell evaluate to `0`. -/
theorem maj3_value (F : Nat) (c : Ctx) (U V Z : SExpr) (u v z : Nat)
    (hU : ∀ f, SExpr.evalF cxDefs f c U = ((u : ℕ) : ℂ))
    (hV : ∀ f, SExpr.evalF cxDefs f c V = ((v : ℕ) : ℂ))
    (hZ : ∀ f, SExpr.evalF cxDefs f c Z = ((z : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F+1) c (SExpr.app "maj3" [U, V, Z])
      = ((Nat.xor z (Nat.xor u z * Nat.xor v z) : Nat) : ℂ) := by
  rw [maj3_unfold, hU F, hV F, hZ F]
  set c' : Ctx := { c with vars := [("u", ((u : ℕ) : ℂ)), ("v", ((v : ℕ) : ℂ)),
                                    ("z", ((z : ℕ) : ℂ))] ++ c.vars } with hc'
  have hu : SExpr.evalF cxDefs F c' (SExpr.var "u") = ((u : ℕ) : ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hv : SExpr.evalF cxDefs F c' (SExpr.var "v") = ((v : ℕ) : ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hz : SExpr.evalF cxDefs F c' (SExpr.var "z") = ((z : ℕ) : ℂ) :=
    valN_var _ _ _ _ _ rfl
  exact valN_xor _ _ _ _ _ _ _ hz
    (valN_mul _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hu hz) (valN_xor _ _ _ _ _ _ _ hv hz))

/-! ## §3 THE THREE-WIRE CUCCARO CELLS — `cuccaroMAJ` and `cuccaroUMA`

Both blocks, as parsed:

    gadget cuccaroMAJ[q: max(a, max(b, cin)) + 1](a, b, cin):
      CX(cin, b) ; CX(cin, a) ; CCX(a, b, cin)
    gadget cuccaroUMA[…](a, b, cin):
      CCX(a, b, cin) ; CX(cin, a) ; CX(a, b)

★ These are the two straight-line blocks in the three papers: three gates, no loop, no call, three
one-wire bands, three `∀ · < 2` binders.  Everything harder reuses this skeleton.

⚠ THE FUEL IS `F+4` AND IT IS ARITHMETIC, NOT TASTE: a `.call` costs one, each `.seq` costs one,
and the leaf costs one.  `CorpusArithCuccaro.ccMajCell_lower` states the identical body at the
identical `F+4`. -/

/-- the basis action of `cuccaroMAJ`'s body — three `update`s, in the order the `.prog` writes
    them.  ⚠ NOT a specification: it is the CIRCUIT's action, and the row's whole content is that
    it agrees with the parsed `ensures` on the three cells. -/
def majAct (a b cin : Nat) (f : BasisFn) : BasisFn :=
  let f1 := update f b (xor (f b) (f cin))
  let f2 := update f1 a (xor (f1 a) (f1 cin))
  update f2 cin (xor (f2 cin) (f2 a && f2 b))

/-- the basis action of `cuccaroUMA`'s body. -/
def umaAct (a b cin : Nat) (f : BasisFn) : BasisFn :=
  let f1 := update f cin (xor (f cin) (f a && f b))
  let f2 := update f1 a (xor (f1 a) (f1 cin))
  update f2 b (xor (f2 b) (f2 a))

/-! ### §3a THE CIRCUIT -/

theorem cuccaroMAJ_lower (dim a b cin F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cuccaroMAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT cin b))
               (Com.useq (Com.embedU (BaseUCom.CNOT cin a))
                 (Com.embedU (BaseUCom.CCX a b cin)))) := by
  have h : (elabAt cxGadgets [] (F+4) env
      (Circ.call "cuccaroMAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
        MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (0+cin) (0+b)))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+cin) (0+a)))
                 (Com.embedU (BaseUCom.CCX (0+a) (0+b) (0+cin))))) := rfl
  rw [h]
  simp only [Nat.zero_add]

theorem cuccaroUMA_lower (dim a b cin F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cuccaroUMA" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX a b cin))
               (Com.useq (Com.embedU (BaseUCom.CNOT cin a))
                 (Com.embedU (BaseUCom.CNOT a b)))) := by
  have h : (elabAt cxGadgets [] (F+4) env
      (Circ.call "cuccaroUMA" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
        MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0+a) (0+b) (0+cin)))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+cin) (0+a)))
                 (Com.embedU (BaseUCom.CNOT (0+a) (0+b))))) := rfl
  rw [h]
  simp only [Nat.zero_add]

/-! ### §3b THE CHANNEL — §13's `c_eval_useq_basis` over §2's three gate corollaries -/

theorem majCom_basis (dim a b cin : Nat) (ha : a < dim) (hb : b < dim) (hc : cin < dim)
    (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin) (f : BasisFn) :
    c_eval (Com.useq (Com.embedU (BaseUCom.CNOT cin b))
             (Com.useq (Com.embedU (BaseUCom.CNOT cin a))
               (Com.embedU (BaseUCom.CCX a b cin)))) (pureOf dim f)
      = pureOf dim (majAct a b cin f) := by
  refine c_eval_useq_basis _ _ (fun g => update g b (xor (g b) (g cin)))
    (fun g => update (update g a (xor (g a) (g cin))) cin
                (xor ((update g a (xor (g a) (g cin))) cin)
                     ((update g a (xor (g a) (g cin))) a && (update g a (xor (g a) (g cin))) b)))
    (fun g => c_eval_cx_basis dim cin b hc hb (Ne.symm hbc) g) (fun g => ?_) f
  exact c_eval_useq_basis _ _ (fun h => update h a (xor (h a) (h cin)))
    (fun h => update h cin (xor (h cin) (h a && h b)))
    (fun h => c_eval_cx_basis dim cin a hc ha (Ne.symm hac) h)
    (fun h => c_eval_ccx_basis dim a b cin ha hb hc hab hac hbc h) g

theorem umaCom_basis (dim a b cin : Nat) (ha : a < dim) (hb : b < dim) (hc : cin < dim)
    (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin) (f : BasisFn) :
    c_eval (Com.useq (Com.embedU (BaseUCom.CCX a b cin))
             (Com.useq (Com.embedU (BaseUCom.CNOT cin a))
               (Com.embedU (BaseUCom.CNOT a b)))) (pureOf dim f)
      = pureOf dim (umaAct a b cin f) := by
  refine c_eval_useq_basis _ _ (fun g => update g cin (xor (g cin) (g a && g b)))
    (fun g => update (update g a (xor (g a) (g cin))) b
                (xor ((update g a (xor (g a) (g cin))) b) ((update g a (xor (g a) (g cin))) a)))
    (fun g => c_eval_ccx_basis dim a b cin ha hb hc hab hac hbc g) (fun g => ?_) f
  exact c_eval_useq_basis _ _ (fun h => update h a (xor (h a) (h cin)))
    (fun h => update h b (xor (h b) (h a)))
    (fun h => c_eval_cx_basis dim cin a hc ha (Ne.symm hac) h)
    (fun h => c_eval_cx_basis dim a b ha hb hab h) g

/-! ### §3c THE `assumes` ASSIGNMENT — three one-wire bands, read off the parse

★ `basisOf` of a `tensor` is the RIGHT writer applied to the LEFT's result, so the three
`writeBits_one` rewrites come out in `.prog` order and the outermost write is the LAST factor. -/

/-- the assignment the shared `assumes` writer names, at a context binding `a`/`b`/`cin` and the
    three binder values. -/
def ccIn (a b cin u v z : Nat) : BasisFn :=
  update (update (update (fun _ => false) a (Nat.testBit u 0)) b (Nat.testBit v 0))
    cin (Nat.testBit z 0)

theorem ccIn_basisOf (F : Nat) (c : Ctx) (a b cin u v z : Nat)
    (ha : c.lookupVar "a" = ((a : ℕ) : ℂ)) (hb : c.lookupVar "b" = ((b : ℕ) : ℂ))
    (hc : c.lookupVar "cin" = ((cin : ℕ) : ℂ))
    (hu : c.lookupVar "u" = ((u : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((v : ℕ) : ℂ))
    (hz : c.lookupVar "z" = ((z : ℕ) : ℂ)) :
    basisOf cxDefs F c
        (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                          (.ketE (.var "v") (.one .q (.var "b"))))
                 (.ketE (.var "z") (.one .q (.var "cin")))) (fun _ => false)
      = ccIn a b cin u v z := by
  simp only [basisOf,
    wires_one_q cxDefs F c (SExpr.var "a") a (valN_var _ _ _ _ _ ha),
    wires_one_q cxDefs F c (SExpr.var "b") b (valN_var _ _ _ _ _ hb),
    wires_one_q cxDefs F c (SExpr.var "cin") cin (valN_var _ _ _ _ _ hc),
    valN_toN (valN_var cxDefs F c "u" u hu),
    valN_toN (valN_var cxDefs F c "v" v hv),
    valN_toN (valN_var cxDefs F c "z" z hz),
    writeBits_one]
  rfl

/-! ### §3d THE BINDER PREFIX, DISCHARGED ONCE

⚠⚠ **THE BLOCK'S `∀` PREFIX IS PART OF THE CLAIM.**  `specTriple` applies `underBinders` to
`b.binders`, and both blocks here open with `∀ u < 2 . ∀ v < 2 . ∀ z < 2 .`.  Reading the
assertions in the CALLER's `Ctx` instead would leave `u`/`v`/`z` unbound — and an unbound name
evaluates to `0`, i.e. the row would silently mean only its `u = v = z = 0` instance. -/

/-- the context the three binders build, named so the lookups below can be stated about it. -/
def ccCtx (c : Ctx) (u v z : Nat) : Ctx :=
  ((c.withVar "u" ((u : ℕ) : ℂ)).withVar "v" ((v : ℕ) : ℂ)).withVar "z" ((z : ℕ) : ℂ)

theorem ccCtx_u (c : Ctx) (u v z : Nat) : (ccCtx c u v z).lookupVar "u" = ((u : ℕ) : ℂ) := by
  simp [ccCtx, Ctx.withVar, Ctx.lookupVar]
theorem ccCtx_v (c : Ctx) (u v z : Nat) : (ccCtx c u v z).lookupVar "v" = ((v : ℕ) : ℂ) := by
  simp [ccCtx, Ctx.withVar, Ctx.lookupVar]
theorem ccCtx_z (c : Ctx) (u v z : Nat) : (ccCtx c u v z).lookupVar "z" = ((z : ℕ) : ℂ) := by
  simp [ccCtx, Ctx.withVar, Ctx.lookupVar]

/-- ★ …and the gadget's OWN parameters survive the binders untouched, because `withVar` shadows by
name and `a`/`b`/`cin` are none of `u`/`v`/`z`.

⚠ Stated at the THREE LITERAL NAMES rather than at a generic `s`.  At a literal the three `String`
comparisons reduce by `decide`; at a generic `s` they do not, and the `s ≠ "u"` form needs
`beq_eq_false_iff_ne` plus a `symm` per name for no gain — these are the only three names any row
in this section reads. -/
theorem ccCtx_a (c : Ctx) (u v z : Nat) :
    (ccCtx c u v z).lookupVar "a" = c.lookupVar "a" := by
  simp [ccCtx, Ctx.withVar, Ctx.lookupVar]

theorem ccCtx_b (c : Ctx) (u v z : Nat) :
    (ccCtx c u v z).lookupVar "b" = c.lookupVar "b" := by
  simp [ccCtx, Ctx.withVar, Ctx.lookupVar]

theorem ccCtx_cin (c : Ctx) (u v z : Nat) :
    (ccCtx c u v z).lookupVar "cin" = c.lookupVar "cin" := by
  simp [ccCtx, Ctx.withVar, Ctx.lookupVar]

/-- the binder bound, read off the parse: `toN ⟦2⟧ = 2`. -/
theorem cc_bound (F : Nat) (cc : Ctx) : toN (SExpr.evalF cxDefs F cc (SExpr.lit 2)) = 2 :=
  valN_toN (valN_lit _ _ _ _)

/-! ### §3e THE ROWS -/

/-- ★★★★★★ **`cuccaroMAJ` MEETS ITS PARSED `assumes`/`ensures`.**

The row's entire content, once §4's driver has removed the matrix algebra and §3c has read the
`assumes` assignment off the parse, is three bit identities at `u, v, z ∈ {0,1}`:

    wire a  :  u ⊕ z                        -- CX(cin,a) fired
    wire b  :  v ⊕ z                        -- CX(cin,b) fired
    wire cin:  maj3(u,v,z) = z ⊕ (u⊕z)(v⊕z) -- CCX(a,b,cin) fired AFTER both CXs

★ The third is the interesting one and it is where a transcription error would show: the Toffoli
reads the ALREADY-XORED `a` and `b`, so the `.prog`'s `maj3(u,v,z) = z ⊕ ((u ⊕ z) * (v ⊕ z))` is
not a restatement of the gate, it is the composite. -/
theorem cuccaroMAJ_correct (F dim a b cin : Nat) (c : Ctx)
    (ha : c.lookupVar "a" = ((a : ℕ) : ℂ)) (hb : c.lookupVar "b" = ((b : ℕ) : ℂ))
    (hcn : c.lookupVar "cin" = ((cin : ℕ) : ℂ))
    (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin)
    (hda : a < dim) (hdb : b < dim) (hdc : cin < dim) :
    specTriple cxMAJReq cxDefs (F+1) c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT cin b))
        (Com.useq (Com.embedU (BaseUCom.CNOT cin a))
          (Com.embedU (BaseUCom.CCX a b cin)))) := by
  refine specTriple_of_basis_relabel cxMAJReq cxDefs (F+1) c dim _ _ _
    (fun c' => majAct a b cin
      (basisOf cxDefs (F+1) c'
        (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                          (.ketE (.var "v") (.one .q (.var "b"))))
                 (.ketE (.var "z") (.one .q (.var "cin")))) (fun _ => false)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F+1) [("u", some (SExpr.lit 2)), ("v", some (SExpr.lit 2)),
                                  ("z", some (SExpr.lit 2))] c _
  intro ju hju jv hjv jz hjz
  rw [cc_bound] at hju hjv hjz
  -- ⚠ `underBinders … [] c k` is `k c` DEFINITIONALLY, so after the last `intro` the goal is a
  --   BETA-REDEX: the writer sits under a bound `c'` and no `rw` can reach it.  `dsimp only`
  --   beta-reduces; the `rfl` fold then puts the exposed context into `ccCtx` form, which is what
  --   every `have` below is stated at.  (Rail §12c records the same trap for the transplant
  --   driver: "a rewrite before the `refine ⟨_,_⟩` finds nothing".)
  dsimp only
  rw [show ((c.withVar "u" ((ju : ℕ) : ℂ)).withVar "v" ((jv : ℕ) : ℂ)).withVar "z" ((jz : ℕ) : ℂ)
        = ccCtx c ju jv jz from rfl]
  have hin : basisOf cxDefs (F+1) (ccCtx c ju jv jz)
      (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                        (.ketE (.var "v") (.one .q (.var "b"))))
               (.ketE (.var "z") (.one .q (.var "cin")))) (fun _ => false)
      = ccIn a b cin ju jv jz :=
    ccIn_basisOf (F+1) _ a b cin ju jv jz
      (by rw [ccCtx_a]; exact ha)
      (by rw [ccCtx_b]; exact hb)
      (by rw [ccCtx_cin]; exact hcn)
      (ccCtx_u _ _ _ _) (ccCtx_v _ _ _ _) (ccCtx_z _ _ _ _)
  refine ⟨?_, ?_⟩
  · -- the ENSURES cells, one per wire
    have hwa := wires_one_q cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "a") a
      (valN_var _ _ _ _ _ (by rw [ccCtx_a]; exact ha))
    have hwb := wires_one_q cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "b") b
      (valN_var _ _ _ _ _ (by rw [ccCtx_b]; exact hb))
    have hwc := wires_one_q cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "cin") cin
      (valN_var _ _ _ _ _ (by rw [ccCtx_cin]; exact hcn))
    have hxa : toN (SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz)
        (SExpr.xor (.var "u") (.var "z"))) = Nat.xor ju jz :=
      valN_toN (valN_xor _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (ccCtx_u _ _ _ _))
        (valN_var _ _ _ _ _ (ccCtx_z _ _ _ _)))
    have hxb : toN (SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz)
        (SExpr.xor (.var "v") (.var "z"))) = Nat.xor jv jz :=
      valN_toN (valN_xor _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (ccCtx_v _ _ _ _))
        (valN_var _ _ _ _ _ (ccCtx_z _ _ _ _)))
    have hmj : toN (SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz)
        (SExpr.app "maj3" [.var "u", .var "v", .var "z"]))
          = Nat.xor jz (Nat.xor ju jz * Nat.xor jv jz) :=
      valN_toN (maj3_value F _ _ _ _ ju jv jz
        (fun _ => valN_var _ _ _ _ _ (ccCtx_u _ _ _ _))
        (fun _ => valN_var _ _ _ _ _ (ccCtx_v _ _ _ _))
        (fun _ => valN_var _ _ _ _ _ (ccCtx_z _ _ _ _)))
    intro p hp
    simp only [writerCells, hwa, hwb, hwc, hxa, hxb, hmj, List.zipIdx, List.map_cons,
               List.map_nil, List.nil_append, List.cons_append,
               List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hin]
    -- ⚠ `interval_cases` on the three binder bounds: the block is about SINGLE BITS, so the
    --   eight instances ARE the claim.  Nothing here is a shortcut past a general argument —
    --   `∀ u < 2` is the parsed binder.
    interval_cases ju <;> interval_cases jv <;> interval_cases jz <;>
      rcases hp with h | h | h <;> subst h <;>
      refine ⟨by assumption, ?_⟩ <;>
      simp [majAct, ccIn, update, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] <;>
      -- ⚠ `simp` leaves the bit arithmetic as `Nat.xor 0 1 % 2 = 1`: at CONCRETE binder
      --   values these are closed decidable facts, so the kernel finishes them.
      decide
  · rw [hin]
    exact majCom_basis dim a b cin hda hdb hdc hab hac hbc _

/-- ★★★★★★ **`cuccaroUMA` MEETS ITS PARSED `assumes`/`ensures`.**  Same skeleton; the three
`ensures` expressions are written out in the `.prog` rather than hidden behind a `define`, so this
row needs no `define` reader at all. -/
theorem cuccaroUMA_correct (F dim a b cin : Nat) (c : Ctx)
    (ha : c.lookupVar "a" = ((a : ℕ) : ℂ)) (hb : c.lookupVar "b" = ((b : ℕ) : ℂ))
    (hcn : c.lookupVar "cin" = ((cin : ℕ) : ℂ))
    (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin)
    (hda : a < dim) (hdb : b < dim) (hdc : cin < dim) :
    specTriple cxUMAReq cxDefs (F+1) c dim
      (Com.useq (Com.embedU (BaseUCom.CCX a b cin))
        (Com.useq (Com.embedU (BaseUCom.CNOT cin a))
          (Com.embedU (BaseUCom.CNOT a b)))) := by
  refine specTriple_of_basis_relabel cxUMAReq cxDefs (F+1) c dim _ _ _
    (fun c' => umaAct a b cin
      (basisOf cxDefs (F+1) c'
        (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                          (.ketE (.var "v") (.one .q (.var "b"))))
                 (.ketE (.var "z") (.one .q (.var "cin")))) (fun _ => false)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F+1) [("u", some (SExpr.lit 2)), ("v", some (SExpr.lit 2)),
                                  ("z", some (SExpr.lit 2))] c _
  intro ju hju jv hjv jz hjz
  rw [cc_bound] at hju hjv hjz
  -- ⚠ `underBinders … [] c k` is `k c` DEFINITIONALLY, so after the last `intro` the goal is a
  --   BETA-REDEX: the writer sits under a bound `c'` and no `rw` can reach it.  `dsimp only`
  --   beta-reduces; the `rfl` fold then puts the exposed context into `ccCtx` form, which is what
  --   every `have` below is stated at.  (Rail §12c records the same trap for the transplant
  --   driver: "a rewrite before the `refine ⟨_,_⟩` finds nothing".)
  dsimp only
  rw [show ((c.withVar "u" ((ju : ℕ) : ℂ)).withVar "v" ((jv : ℕ) : ℂ)).withVar "z" ((jz : ℕ) : ℂ)
        = ccCtx c ju jv jz from rfl]
  have hin : basisOf cxDefs (F+1) (ccCtx c ju jv jz)
      (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                        (.ketE (.var "v") (.one .q (.var "b"))))
               (.ketE (.var "z") (.one .q (.var "cin")))) (fun _ => false)
      = ccIn a b cin ju jv jz :=
    ccIn_basisOf (F+1) _ a b cin ju jv jz
      (by rw [ccCtx_a]; exact ha)
      (by rw [ccCtx_b]; exact hb)
      (by rw [ccCtx_cin]; exact hcn)
      (ccCtx_u _ _ _ _) (ccCtx_v _ _ _ _) (ccCtx_z _ _ _ _)
  refine ⟨?_, ?_⟩
  · have hwa := wires_one_q cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "a") a
      (valN_var _ _ _ _ _ (by rw [ccCtx_a]; exact ha))
    have hwb := wires_one_q cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "b") b
      (valN_var _ _ _ _ _ (by rw [ccCtx_b]; exact hb))
    have hwc := wires_one_q cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "cin") cin
      (valN_var _ _ _ _ _ (by rw [ccCtx_cin]; exact hcn))
    have hvu : SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "u") = ((ju : ℕ) : ℂ) :=
      valN_var _ _ _ _ _ (ccCtx_u _ _ _ _)
    have hvv : SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "v") = ((jv : ℕ) : ℂ) :=
      valN_var _ _ _ _ _ (ccCtx_v _ _ _ _)
    have hvz : SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz) (SExpr.var "z") = ((jz : ℕ) : ℂ) :=
      valN_var _ _ _ _ _ (ccCtx_z _ _ _ _)
    have hcinE : toN (SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz)
        (SExpr.xor (.var "z") (.mul (.var "u") (.var "v")))) = Nat.xor jz (ju * jv) :=
      valN_toN (valN_xor _ _ _ _ _ _ _ hvz (valN_mul _ _ _ _ _ _ _ hvu hvv))
    have haE : toN (SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz)
        (SExpr.xor (.var "u") (.xor (.var "z") (.mul (.var "u") (.var "v")))))
          = Nat.xor ju (Nat.xor jz (ju * jv)) :=
      valN_toN (valN_xor _ _ _ _ _ _ _ hvu
        (valN_xor _ _ _ _ _ _ _ hvz (valN_mul _ _ _ _ _ _ _ hvu hvv)))
    have hbE : toN (SExpr.evalF cxDefs (F+1) (ccCtx c ju jv jz)
        (SExpr.xor (.var "v") (.xor (.var "u") (.xor (.var "z") (.mul (.var "u") (.var "v"))))))
          = Nat.xor jv (Nat.xor ju (Nat.xor jz (ju * jv))) :=
      valN_toN (valN_xor _ _ _ _ _ _ _ hvv (valN_xor _ _ _ _ _ _ _ hvu
        (valN_xor _ _ _ _ _ _ _ hvz (valN_mul _ _ _ _ _ _ _ hvu hvv))))
    intro p hp
    simp only [writerCells, hwa, hwb, hwc, haE, hbE, hcinE, List.zipIdx, List.map_cons,
               List.map_nil, List.nil_append, List.cons_append,
               List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hin]
    interval_cases ju <;> interval_cases jv <;> interval_cases jz <;>
      rcases hp with h | h | h <;> subst h <;>
      refine ⟨by assumption, ?_⟩ <;>
      simp [umaAct, ccIn, update, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] <;>
      -- ⚠ `simp` leaves the bit arithmetic as `Nat.xor 0 1 % 2 = 1`: at CONCRETE binder
      --   values these are closed decidable facts, so the kernel finishes them.
      decide
  · rw [hin]
    exact umaCom_basis dim a b cin hda hdb hdc hab hac hbc _

/-! ### §3f THE WELD — the row is about what the parsed CALL lowers to

⚠ Stated separately and deliberately: `cuccaroMAJ_correct` alone is a claim about a `BaseCom` that
nothing connects to `80_CainXu2026.prog`.  This is the line that makes it an AUDIT. -/

theorem cuccaroMAJ_spec_is_about_the_parsed_call (F dim a b cin : Nat) (c : Ctx)
    (ha : c.lookupVar "a" = ((a : ℕ) : ℂ)) (hb : c.lookupVar "b" = ((b : ℕ) : ℂ))
    (hcn : c.lookupVar "cin" = ((cin : ℕ) : ℂ))
    (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin)
    (hda : a < dim) (hdb : b < dim) (hdc : cin < dim)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (F+4) env
          (Circ.call "cuccaroMAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxMAJReq cxDefs (F+1) c dim C :=
  ⟨_, cuccaroMAJ_lower dim a b cin F env venv,
     cuccaroMAJ_correct F dim a b cin c ha hb hcn hab hac hbc hda hdb hdc⟩

theorem cuccaroUMA_spec_is_about_the_parsed_call (F dim a b cin : Nat) (c : Ctx)
    (ha : c.lookupVar "a" = ((a : ℕ) : ℂ)) (hb : c.lookupVar "b" = ((b : ℕ) : ℂ))
    (hcn : c.lookupVar "cin" = ((cin : ℕ) : ℂ))
    (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin)
    (hda : a < dim) (hdb : b < dim) (hdc : cin < dim)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (F+4) env
          (Circ.call "cuccaroUMA" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxUMAReq cxDefs (F+1) c dim C :=
  ⟨_, cuccaroUMA_lower dim a b cin F env venv,
     cuccaroUMA_correct F dim a b cin c ha hb hcn hab hac hbc hda hdb hdc⟩

/-- ⚠⚠ **ANTI-VACUITY.**  Nine hypotheses each; unsatisfiable ones would be green and empty.  Both
are discharged here at the LIBRARY context — `ctxOf` of the block's own parse — so nothing was
hand-tuned to make a lookup succeed. -/
theorem cuccaro_cells_are_satisfiable :
    (∃ C : BaseCom 4,
      (elabAt cxGadgets [] 4 [] (Circ.call "cuccaroMAJ"
          [GExpr.lit 0, GExpr.lit 1, GExpr.lit 2] MapExpr.idM)).toBaseCom [] 4 [] 0 = some C
      ∧ specTriple cxMAJReq cxDefs 1 (ctxOf cxMAJReq 4 [("a",0),("b",1),("cin",2)]) 4 C)
    ∧ (∃ C : BaseCom 4,
      (elabAt cxGadgets [] 4 [] (Circ.call "cuccaroUMA"
          [GExpr.lit 0, GExpr.lit 1, GExpr.lit 2] MapExpr.idM)).toBaseCom [] 4 [] 0 = some C
      ∧ specTriple cxUMAReq cxDefs 1 (ctxOf cxUMAReq 4 [("a",0),("b",1),("cin",2)]) 4 C) :=
  ⟨cuccaroMAJ_spec_is_about_the_parsed_call 0 4 0 1 2 _
      (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) [] [],
   cuccaroUMA_spec_is_about_the_parsed_call 0 4 0 1 2 _
      (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) [] []⟩

end FormalRV.Audit.CainXu2026.SemanticProof
