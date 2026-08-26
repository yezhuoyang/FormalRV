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
-- for `emCell_basis` / `emFold_bands` — a MEASURING cell is a basis map, so `cxExpMeasure`
-- rides the ORDINARY basis rail (§5 `c_eval_loop_basis`), not a release calculus.
import FormalRV.QParamSpec.Corpus.MeasBasis
-- ⚠ §12 lives on the rail but the Cuccaro IMPORT deliberately does not, so a lane that reuses the
--   prior design names it here.  `RelocatedTransport` is the SEPARATED-band adder — see §12.
import FormalRV.Arithmetic.Adder.RelocatedTransport
-- ⚠ for `decodeReg_eq_mod_of_testBit` / `decodeReg_testBit`, the register-decode ↔ per-bit
--   bridge.  Both are `#verify_clean` there; re-proving them here would be a second rail.
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue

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

/-! ## §1 THE FILE, BOUND -/

prog_env cxGadgets from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
qparmspec_defs cxDefs from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"

qparmspec_def cxMAJReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cuccaroMAJ"
qparmspec_def cxUMAReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cuccaroUMA"
qparmspec_def cxNotBReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaNotB"
qparmspec_def cxInitPReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaInitP"
qparmspec_def cxSumOutReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaSumOut"
qparmspec_def cxSumInReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaSumIn"
qparmspec_def cxPrepConstReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cPrepConst"
qparmspec_def cxPrepMaskedReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cPrepMasked"
qparmspec_def cxInitGReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaInitG"
qparmspec_def cxMaskReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaMask"
qparmspec_def cxFanoutReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaFanout"
qparmspec_def cxFanoutInvReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaFanoutInv"
qparmspec_def cxRelocAdderReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "relocAdder"
qparmspec_def cxHadReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "hadamards"
qparmspec_def cxEMReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxExpMeasure"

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

/-! ## §4 THE FIRST **LOOP** ROW — `qclaNotB`

    gadget qclaNotB[q: qb + st*n](n, qb, st):
      for 0 ≤ k < n:
        X(qb + st*k)

    spec qclaNotB:
      ∀ v < 2^n .
        requires  0 < n  ∧  0 < st  ∧  qb + st*n ≤ dim
        assumes   {{ |v⟩_q[qb, qb + st*n : st) }}
        ensures   {{ |xorN(n, v, 2^n - 1)⟩_q[qb, qb + st*n : st) }}

★★ THIS IS THE ROW THAT UNLOCKS THE OTHER SEVEN.  `qclaInitP` / `qclaSumOut` / `qclaSumIn` /
`qclaFanout` / `qclaInitG` / `qclaMask` are the SAME three parts with a different cell: a `for` at
a SYMBOLIC trip count (Rail §10), a STRIDED band (Rail §9e), and an `xorN` `ensures` (Rail §8a′).

⚠ THE STRIDED BAND IS WHY §9d's `specTriple_of_range_row` DOES NOT APPLY — that driver is scoped
to `q[0, E)`, a CONTIGUOUS band at base ZERO.  Every QCLA band is `q[qb, qb + st*n : st)`.  So
these rows go through §4's `specTriple_of_basis_relabel` directly, with §9e reading the band. -/

/-! ### §4a TWO BAND FACTS §9e did not have — both about the STRIDED band, both one `funext` -/

/-- ★★★★ **A BAND WRITE ONLY READS THE BITS IT HAS CELLS FOR.**  Two values agreeing below `n`
    give the SAME band write.  ⚠ This is what lets a row quote `Nat.xor` (which `omega` and
    `Nat.testBit_xor` understand) while its `ensures` says `xorN` (which is a `define`): the two
    are equal on bits `< n` and the band never looks higher. -/
theorem writeBits_stride_congr (a st n : Nat) (hst : 0 < st) (V W : Nat) (f : BasisFn)
    (h : ∀ j, j < n → Nat.testBit V j = Nat.testBit W j) :
    writeBits (strideWires a st n) V f = writeBits (strideWires a st n) W f := by
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + st * i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [writeBits_stride_at a st V hst n f i hi, writeBits_stride_at a st W hst n f i hi]
    exact h i hi
  · push_neg at hx
    rw [writeBits_stride_off a st V n f x (fun i hi he => absurd he (hx i hi)),
        writeBits_stride_off a st W n f x (fun i hi he => absurd he (hx i hi))]

-- ★ `stride_cells` MOVED TO `CorpusRail` §9e (2026-08-25): `70_Gidney2025.prog`'s
--   `mzDescending` needs the same cell count, and a second copy would be a second rail.
--   Every use below now resolves to Rail's, through this file's `open … CorpusRail`.

/-! ### §4b THE CIRCUIT — a `for` at a SYMBOLIC trip count

⚠ FUEL `F+3`: `.call` (1) + `elab_forRange` (1) + the leaf (1).  The `for` itself does NOT unroll
at a numeral — `elab_forRange` is a `rfl` producing `unrollAsc`, and §10's `toBaseCom_unrollAsc`
lowers that fold whole.  Nothing here is instantiated at a concrete `n`. -/

theorem qclaNotB_lower (dim n qb st F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaNotB" [GExpr.lit n, GExpr.lit qb, GExpr.lit st]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X (qb + st * k)))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.X (GExpr.lit (qb + st * (0 + k)))) (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.X (0 + (qb + st * (0 + k))))) = _
  simp only [Nat.zero_add]

/-! ### §4c THE LOOP'S BASIS FOLD — `m` trips flip the low `m` bits

★ Stated at a GENERAL `m ≤ n`, exactly as `CorpusMeasAdder.vCas_fold_eq` is: the induction cannot
run at `m = n` alone, and `m ≤ n` is load-bearing — trip `k` writes wire `qb + st*k`, which is a
cell of the band only while `k < n`.  Past that the cell would write OUTSIDE the band and the two
sides would differ on a wire the band pins to `false`. -/
/-- ⚠ **`Nat.xor` AND `^^^` ARE THE SAME FUNCTION AND `rw` STILL WILL NOT CROSS THE GAP.**
Rail's `valN_xor` concludes at `Nat.xor x y` (it is stated over `Nat`), while core's bit lemmas
(`Nat.testBit_xor`, `Nat.xor_zero`) are stated at the `^^^` notation.  The two are `rfl`, but
`rw` matches syntactically and reports "did not find an occurrence" — which reads like a wrong
lemma rather than a spelling.  One `rfl` bridge, used everywhere below. -/
theorem nat_xor_eq (x y : Nat) : Nat.xor x y = x ^^^ y := rfl

/-- ⚠ …and the SAME gap for AND.  `Nat.land` is what `andNN` is written over; core's
`Nat.testBit_land` is stated at `&&&`. -/
theorem nat_land_eq (x y : Nat) : Nat.land x y = x &&& y := rfl

theorem notB_fold_eq (qb st n : Nat) (hst : 0 < st) (v : Nat) :
    ∀ m, m ≤ n →
      (List.range m).foldl (fun g k => update g (qb + st * k) (!g (qb + st * k)))
          (writeBits (strideWires qb st n) v (fun _ => false))
        = writeBits (strideWires qb st n) (Nat.xor v (2^m - 1)) (fun _ => false) := by
  intro m
  induction m with
  | zero => intro _; simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.sub_self,
                                nat_xor_eq, Nat.xor_zero]
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      -- ⚠ the cells are DISTINCT only because `0 < st`; at `st = 0` every trip writes one wire.
      have hcell : ∀ i, i < n → i ≠ M → qb + st * i ≠ qb + st * M := by
        intro i _ hiM he; exact hiM (Nat.eq_of_mul_eq_mul_left hst (by omega))
      funext x
      by_cases hx : ∃ i, i < n ∧ x = qb + st * i
      · obtain ⟨i, hi, rfl⟩ := hx
        rw [writeBits_stride_at qb st _ hst n _ i hi]
        by_cases hiM : i = M
        · subst hiM
          rw [update_eq, writeBits_stride_at qb st _ hst n _ i hi]
          -- the MASK bit is the whole content: `2^i-1` has bit `i` CLEAR, `2^(i+1)-1` has it SET,
          -- so one more trip is exactly one more flip at cell `i`.
          have h1 : Nat.testBit (2^i - 1) i = false := by
            simp [Nat.testBit_two_pow_sub_one]
          have h2 : Nat.testBit (2^(i+1) - 1) i = true := by
            simp [Nat.testBit_two_pow_sub_one]
          have hL : Nat.testBit (Nat.xor v (2^i - 1)) i = Nat.testBit v i := by
            rw [nat_xor_eq, Nat.testBit_xor, h1]; simp
          have hR : Nat.testBit (Nat.xor v (2^(i+1) - 1)) i = !Nat.testBit v i := by
            rw [nat_xor_eq, Nat.testBit_xor, h2]; simp
          rw [hL, hR]
        · rw [update_neq _ _ _ _ (hcell i hi hiM), writeBits_stride_at qb st _ hst n _ i hi]
          -- off the flipped cell the two masks agree: bit `i` of `2^M-1` and of `2^(M+1)-1` are
          -- both `decide (i < M)` / `decide (i < M+1)`, which differ ONLY at `i = M`.
          have hb : Nat.testBit (2^(M+1) - 1) i = Nat.testBit (2^M - 1) i := by
            simp only [Nat.testBit_two_pow_sub_one, decide_eq_decide]
            omega
          rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hb]
      · simp only [not_exists, not_and] at hx
        rw [update_neq _ _ _ _ (fun he => absurd he (hx M (by omega))),
            writeBits_stride_off qb st _ n _ x (fun i hi he => absurd he (hx i hi)),
            writeBits_stride_off qb st _ n _ x (fun i hi he => absurd he (hx i hi))]

/-- ★ every cell the loop RUNS is inside `dim`.  ⚠ This is exactly why Rail §5's cell hypothesis
is BOUNDED: at an arbitrary `k` no `dim` bounds `qb + st*k`, and `c_eval` of an out-of-range
`embedU` is not a relabelling. -/
theorem stride_lt_dim (qb st n k dim : Nat) (hst : 0 < st) (hk : k < n)
    (hdim : qb + st * n ≤ dim) : qb + st * k < dim := by
  have h2 : st * (k+1) ≤ st * n := Nat.mul_le_mul_left st (by omega)
  have h3 : st * (k+1) = st * k + st := by ring
  omega

/-! ### §4d READING `xorN` — Rail §8a′, INSTANTIATED, NOT COPIED

★★ `xorN_value_gen` is stated over an ARBITRARY `DefEnv` precisely so a second `.prog` over the
same `define` is nearly free.  These two `rfl` pins are the whole cost of using it here, and they
also PROVE the claim that would otherwise be a comment: **Cain–Xu's `xorN`/`bit` lines are the
same terms `50_Shor.prog` and `20_Grover.prog` declare.**  If either ever drifts, this breaks. -/

theorem cx_xorN_lookup : cxDefs.find? (fun p => p.1 == "xorN")
    = some ("xorN", { params := ["k","x","y"], body := xorNBody }) := rfl

theorem cx_andN_lookup : cxDefs.find? (fun p => p.1 == "andN")
    = some ("andN", { params := ["k","x","y"], body := andNBody }) := rfl

theorem cx_bit_lookup : cxDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-! ### §4e THE ROW -/

/-- ★★★★★★ **`qclaNotB` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ FUEL `F + (n+1)`, and it is not slack: `xorN` is a RECURSIVE `define` and Rail §8a′ costs ONE
level per bit.  At any smaller fuel the `ensures` cell evaluates to `0` and the row would be a
green claim about the constant zero (`recursive-defines-are-fuel-bounded`).

★ The content is one line of bit arithmetic — `xorN(n, v, 2^n-1)` has bit `j < n` equal to
`!v_j` — and everything else is Rail: §10 lowers the `for` at a SYMBOLIC trip count, §5 folds the
cell actions, §9e reads the strided band, §8a′ evaluates the `define`. -/
theorem qclaNotB_correct (F dim n qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hst : 0 < st) (hdim : qb + st * n ≤ dim) :
    specTriple cxNotBReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X (qb + st * k)))) Com.cskip) := by
  refine specTriple_of_basis_relabel cxNotBReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' => writeBits (strideWires qb st n)
      (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "v"))) (2^n - 1))
      (fun _ => false))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("v", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro jv hjv
  dsimp only
  set cc : Ctx := c.withVar "v" ((jv : ℕ) : ℂ) with hcc
  -- the gadget's own parameters survive the binder: `withVar` shadows by name and `v` is none of
  -- `n`/`qb`/`st`.
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hqq : cc.lookupVar "qb" = ((qb : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hss : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hvv : cc.lookupVar "v" = ((jv : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hvv
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hss
  have hEq : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hqq
  -- ★ THE BAND, off the parse: `q[qb, qb + st*n : st)` names exactly `strideWires qb st n`.
  have hwires : Band.wires cxDefs (F + (n+1)) cc
      (Band.strided Space.q (.var "qb") (.add (.var "qb") (.mul (.var "st") (.var "n")))
        (.var "st")) = strideWires qb st n := by
    rw [wires_strided_q cxDefs (F + (n+1)) cc _ _ _ qb (qb + st * n) st (hEq _)
          (valN_add _ _ _ _ _ qb (st * n) (hEq _) (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _)
          hst,
        show qb + st * n - qb + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  -- ★ the `ensures` value, off the parse: Rail §8a′ at THIS file's `DefEnv`.
  have hmask : ∀ f, SExpr.evalF cxDefs f cc
      (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))
        = (((2^n - 1 : Nat)) : ℂ) := fun f =>
    valN_sub _ _ _ _ _ (2^n) 1
      (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hEn _)) (valN_lit _ _ _ _)
      (Nat.one_le_two_pow)
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "v",
                         SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1)]))
        = xorNN n jv (2^n - 1) :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup jv (2^n - 1) n F cc _ _ _
      hEn hEv hmask)
  refine ⟨?_, ?_⟩
  · -- THE CELLS.  ⚠ `xorN(n, v, 2^n-1)` and `Nat.xor v (2^n-1)` agree on every bit `< n` — the
    --   first by Rail's `testBit_xorNN`, the second by `Nat.testBit_xor` — and the band reads no
    --   higher bit, so the two band writes are the SAME function.
    intro p hp
    simp only [writerCells, hwires, hxorN] at hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n q hq
    subst hqe
    refine ⟨by rw [hval]; exact stride_lt_dim qb st n q.2 dim hst hlt hdim, ?_⟩
    show writeBits (strideWires qb st n)
        (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "v"))) (2^n - 1))
        (fun _ => false) q.1 = _
    rw [hval, valN_toN (hEv (F + (n+1))), writeBits_stride_at qb st _ hst n _ q.2 hlt,
        testBit_xorNN jv (2^n - 1) n q.2 hlt, nat_xor_eq, Nat.testBit_xor]
  · -- THE CHANNEL.  §5's loop rule, then §4c's fold identity.
    have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.ketE (.var "v") (Band.strided Space.q (.var "qb")
          (.add (.var "qb") (.mul (.var "st") (.var "n"))) (.var "st"))) (fun _ => false)
        = writeBits (strideWires qb st n) jv (fun _ => false) := by
      simp only [basisOf, hwires, valN_toN (hEv (F + (n+1)))]
    rw [hbasis, valN_toN (hEv (F + (n+1)))]
    rw [c_eval_loop_basis _ (fun k g => update g (qb + st * k) (!g (qb + st * k)))
      (List.range n)
      (fun k hk g => c_eval_x_basis dim (qb + st * k)
        (stride_lt_dim qb st n k dim hst (List.mem_range.mp hk) hdim) g) _]
    rw [notB_fold_eq qb st n hst jv n (le_refl n)]

/-! ### §4f THE WELD -/

theorem qclaNotB_spec_is_about_the_parsed_call (F dim n qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hst : 0 < st) (hdim : qb + st * n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaNotB" [GExpr.lit n, GExpr.lit qb, GExpr.lit st]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxNotBReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, qclaNotB_lower dim n qb st G env venv,
     qclaNotB_correct F dim n qb st c hn hqb hsv hst hdim⟩

/-- ⚠⚠ ANTI-VACUITY, at a width where the band is genuinely strided (`st = 2`) and genuinely
non-trivial (`n = 3`, so three cells at wires 1, 3, 5). -/
theorem qclaNotB_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaNotB"
          [GExpr.lit 3, GExpr.lit 1, GExpr.lit 2] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple cxNotBReq cxDefs (0 + (3+1))
          (ctxOf cxNotBReq 8 [("n",3),("qb",1),("st",2)]) 8 C :=
  qclaNotB_spec_is_about_the_parsed_call 0 8 3 1 2 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) (by omega) 0 [] []

/-! ## §5 THE **TWO-BAND** LOOP — one lemma for `qclaInitP`, `qclaSumOut` and `qclaSumIn`

★★ WRITTEN ONCE, ON PURPOSE.  All three blocks are `for 0 ≤ k < n: CX(<src cell k>, <tgt cell k>)`
over two strided bands; they differ only in which band carries which stride:

    qclaInitP   CX(qa + st*k, qb + st*k)     src stride st, tgt stride st
    qclaSumOut  CX(qb + st*k, qz + k)        src stride st, tgt stride 1
    qclaSumIn   CX(qz + k,    qb + st*k)     src stride 1,  tgt stride st

⚠ THE DISJOINTNESS `requires` IS LOAD-BEARING, NOT HYGIENE.  It is what keeps the SOURCE band
readable after the target band has been written over it — without it the `k`-th trip could read a
wire the `(k-1)`-th trip had already flipped, and the `ensures` would be false, not merely
unprovable.  Each of the three blocks ships it as `∀ i < n . ∀ j < n . <src i> ≠ <tgt j>`.

★ THE ACCUMULATED VALUE IS `tv ^^^ (su % 2^m)` — the target xored with the source's LOW `m` BITS.
`% 2^m` is what makes the induction step local: one more trip adds exactly bit `m`. -/
theorem cxBand_fold_eq (sa ss ta ts n : Nat) (hss : 0 < ss) (hts : 0 < ts)
    (hdisj : ∀ i, i < n → ∀ j, j < n → sa + ss * i ≠ ta + ts * j) (su tv : Nat) :
    ∀ m, m ≤ n →
      (List.range m).foldl
          (fun g k => update g (ta + ts * k) (xor (g (ta + ts * k)) (g (sa + ss * k))))
          (writeBits (strideWires ta ts n) tv
            (writeBits (strideWires sa ss n) su (fun _ => false)))
        = writeBits (strideWires ta ts n) (Nat.xor tv (su % 2^m))
            (writeBits (strideWires sa ss n) su (fun _ => false)) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.mod_one, nat_xor_eq, Nat.xor_zero]
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      -- ★ the SOURCE wire is off the TARGET band, so the target write never hid it.
      have hsrc : writeBits (strideWires ta ts n) (Nat.xor tv (su % 2^M))
            (writeBits (strideWires sa ss n) su (fun _ => false)) (sa + ss * M)
          = Nat.testBit su M := by
        rw [writeBits_stride_off ta ts _ n _ (sa + ss * M)
              (fun j hj he => hdisj M (by omega) j hj he),
            writeBits_stride_at sa ss su hss n _ M (by omega)]
      funext x
      by_cases hx : ∃ i, i < n ∧ x = ta + ts * i
      · obtain ⟨i, hi, rfl⟩ := hx
        rw [writeBits_stride_at ta ts _ hts n _ i hi]
        by_cases hiM : i = M
        · subst hiM
          rw [update_eq, writeBits_stride_at ta ts _ hts n _ i hi, hsrc]
          -- bit `i` of `su % 2^i` is CLEAR and of `su % 2^(i+1)` is `su_i`: one more trip is
          -- exactly one more source bit.
          have h1 : Nat.testBit (su % 2^i) i = false := by
            simp [Nat.testBit_mod_two_pow]
          have h2 : Nat.testBit (su % 2^(i+1)) i = Nat.testBit su i := by
            simp [Nat.testBit_mod_two_pow]
          rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, h1, h2]
          simp
        · have hne : ta + ts * i ≠ ta + ts * M := by
            intro he; exact hiM (Nat.eq_of_mul_eq_mul_left hts (by omega))
          rw [update_neq _ _ _ _ hne, writeBits_stride_at ta ts _ hts n _ i hi]
          have hb : Nat.testBit (su % 2^(M+1)) i = Nat.testBit (su % 2^M) i := by
            simp only [Nat.testBit_mod_two_pow]
            have : (decide (i < M + 1)) = (decide (i < M)) := by
              simp only [decide_eq_decide]; omega
            rw [this]
          rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hb]
      · simp only [not_exists, not_and] at hx
        rw [update_neq _ _ _ _ (fun he => absurd he (hx M (by omega))),
            writeBits_stride_off ta ts _ n _ x (fun i hi he => absurd he (hx i hi)),
            writeBits_stride_off ta ts _ n _ x (fun i hi he => absurd he (hx i hi))]

/-! ### §5a′ THE **CCX** TWO-CONTROL BAND FOLD — one lemma for `qclaInitG` and `qclaMask`

    gadget qclaInitG[…](n, qa, qb, st, qz):  for 0 ≤ k < n: CCX(qa + st*k, qb + st*k, qz + k + 1)
    gadget qclaMask […](n, qcat, qa, st, qm): for 0 ≤ k < n: CCX(qcat + k, qa + st*k, qm + st*k)

★ Same shape, six band parameters: two CONTROL bands and one TARGET band, each with its own base
and stride.  `qclaInitG`'s controls are both strided and its target contiguous at `qz+1`;
`qclaMask`'s first control is contiguous and the rest strided.

⚠ THREE disjointness hypotheses, not two, and the third is easy to miss: the first control is read
THROUGH both later writes, so it must be off the TARGET band **and** off the second control's band.
Each block ships exactly these three as `requires` — `qclaMask` writes all three out explicitly.

★ THE ACCUMULATED VALUE IS `tv ^^^ ((pv &&& qv) % 2^m)` — the target xored with the low `m` bits of
the controls' AND, which is precisely what `andN` denotes (Rail §8a″).

⚠ NOTE ON HOME: this and `cxBand_fold_eq` are `DefEnv`-free facts about `writeBits`, so they could
live on the rail — they are here because Cain–Xu is the only lane with band-CCX rows today.  **If a
second `.prog` grows one, move them to `Corpus/Rail.lean` rather than copying**; that is the rule
§8a′ states for the `xorN` chain and the reason `andN_value_gen` went to the rail and not here. -/
theorem ccxBand_fold_eq (pa ps qb qs ta ts n : Nat) (hps : 0 < ps) (hqs : 0 < qs) (hts : 0 < ts)
    (hpq : ∀ i, i < n → ∀ j, j < n → pa + ps * i ≠ qb + qs * j)
    (hpt : ∀ i, i < n → ∀ j, j < n → pa + ps * i ≠ ta + ts * j)
    (hqt : ∀ i, i < n → ∀ j, j < n → qb + qs * i ≠ ta + ts * j)
    (pv qv tv : Nat) :
    ∀ m, m ≤ n →
      (List.range m).foldl
          (fun g k => update g (ta + ts * k)
            (xor (g (ta + ts * k)) (g (pa + ps * k) && g (qb + qs * k))))
          (writeBits (strideWires ta ts n) tv
            (writeBits (strideWires qb qs n) qv
              (writeBits (strideWires pa ps n) pv (fun _ => false))))
        = writeBits (strideWires ta ts n) (Nat.xor tv ((Nat.land pv qv) % 2^m))
            (writeBits (strideWires qb qs n) qv
              (writeBits (strideWires pa ps n) pv (fun _ => false))) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.mod_one, nat_xor_eq, Nat.xor_zero]
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      -- ★ BOTH controls survive BOTH later writes — the first through two of them.
      have hp : writeBits (strideWires ta ts n) (Nat.xor tv ((Nat.land pv qv) % 2^M))
            (writeBits (strideWires qb qs n) qv
              (writeBits (strideWires pa ps n) pv (fun _ => false))) (pa + ps * M)
          = Nat.testBit pv M := by
        rw [writeBits_stride_off ta ts _ n _ (pa + ps * M)
              (fun j hj he => hpt M (by omega) j hj he),
            writeBits_stride_off qb qs _ n _ (pa + ps * M)
              (fun j hj he => hpq M (by omega) j hj he),
            writeBits_stride_at pa ps pv hps n _ M (by omega)]
      have hq : writeBits (strideWires ta ts n) (Nat.xor tv ((Nat.land pv qv) % 2^M))
            (writeBits (strideWires qb qs n) qv
              (writeBits (strideWires pa ps n) pv (fun _ => false))) (qb + qs * M)
          = Nat.testBit qv M := by
        rw [writeBits_stride_off ta ts _ n _ (qb + qs * M)
              (fun j hj he => hqt M (by omega) j hj he),
            writeBits_stride_at qb qs qv hqs n _ M (by omega)]
      funext x
      by_cases hx : ∃ i, i < n ∧ x = ta + ts * i
      · obtain ⟨i, hi, rfl⟩ := hx
        rw [writeBits_stride_at ta ts _ hts n _ i hi]
        by_cases hiM : i = M
        · subst hiM
          rw [update_eq, writeBits_stride_at ta ts _ hts n _ i hi, hp, hq]
          have h1 : Nat.testBit ((Nat.land pv qv) % 2^i) i = false := by
            simp [Nat.testBit_mod_two_pow]
          have h2 : Nat.testBit ((Nat.land pv qv) % 2^(i+1)) i
              = (Nat.testBit pv i && Nat.testBit qv i) := by
            rw [Nat.testBit_mod_two_pow, nat_land_eq, Nat.testBit_land]
            simp
          rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, h1, h2]
          simp
        · have hne : ta + ts * i ≠ ta + ts * M := by
            intro he; exact hiM (Nat.eq_of_mul_eq_mul_left hts (by omega))
          rw [update_neq _ _ _ _ hne, writeBits_stride_at ta ts _ hts n _ i hi]
          have hb : Nat.testBit ((Nat.land pv qv) % 2^(M+1)) i
              = Nat.testBit ((Nat.land pv qv) % 2^M) i := by
            simp only [Nat.testBit_mod_two_pow]
            have : (decide (i < M + 1)) = (decide (i < M)) := by
              simp only [decide_eq_decide]; omega
            rw [this]
          rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hb]
      · simp only [not_exists, not_and] at hx
        rw [update_neq _ _ _ _ (fun he => absurd he (hx M (by omega))),
            writeBits_stride_off ta ts _ n _ x (fun i hi he => absurd he (hx i hi)),
            writeBits_stride_off ta ts _ n _ x (fun i hi he => absurd he (hx i hi))]

/-! ### §5a `qclaInitP` — THE FIRST **TENSOR** LOOP ROW

    gadget qclaInitP[q: max(qa + st*n, qb + st*n)](n, qa, qb, st):
      for 0 ≤ k < n:
        CX(qa + st*k, qb + st*k)

    spec qclaInitP:
      ∀ u < 2^n . ∀ v < 2^n .
        requires  0 < n ∧ 0 < st
                  ∧ (∀ i < n . ∀ j < n . qa + st*i ≠ qb + st*j)
                  ∧ qa + st*n ≤ dim ∧ qb + st*n ≤ dim
        assumes   {{ |u⟩_q[qa, qa + st*n : st) ⊗ |v⟩_q[qb, qb + st*n : st) }}
        ensures   {{ |u⟩_q[qa, qa + st*n : st) ⊗ |xorN(n, u, v)⟩_q[qb, qb + st*n : st) }}

★ Two binders, two strided bands, a PRESERVED band and a WRITTEN one.  The preserved band is the
part `qclaNotB` did not exercise, and it is discharged entirely by the disjointness `requires`. -/

theorem qclaInitP_lower (dim n qa qb st F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaInitP" [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (Com.embedU (BaseUCom.CNOT (qa + st * k) (qb + st * k)))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CX (GExpr.lit (qa + st * (0 + k))) (GExpr.lit (qb + st * (0 + k))))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.CNOT (0 + (qa + st * (0 + k))) (0 + (qb + st * (0 + k))))) = _
  simp only [Nat.zero_add]

/-- ★★★★★★ **`qclaInitP` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ `hdisj` IS THE BLOCK'S OWN `requires`, not an extra assumption: it is what keeps the SOURCE band
readable after the target band has been written, and what makes each cell's two wires distinct. -/
theorem qclaInitP_correct (F dim n qa qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hst : 0 < st)
    (hdisj : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (hda : qa + st * n ≤ dim) (hdb : qb + st * n ≤ dim) :
    specTriple cxInitPReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CNOT (qa + st * k) (qb + st * k)))) Com.cskip) := by
  refine specTriple_of_basis_relabel cxInitPReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' =>
      writeBits (strideWires qb st n)
        (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "v")))
                 (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "u")) % 2^n))
        (writeBits (strideWires qa st n)
          (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "u"))) (fun _ => false)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("u", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("v", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro ju hju jv hjv
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ hn))] at hju
  dsimp only
  set cc : Ctx := (c.withVar "u" ((ju : ℕ) : ℂ)).withVar "v" ((jv : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAA : cc.lookupVar "qa" = ((qa : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hBB : cc.lookupVar "qb" = ((qb : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hSS : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hUU : cc.lookupVar "u" = ((ju : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hVV : cc.lookupVar "v" = ((jv : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAA
  have hEb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hBB
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hSS
  have hEu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hUU
  have hEv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hVV
  have hband : ∀ (bexp : SExpr) (bv : Nat), (∀ f, SExpr.evalF cxDefs f cc bexp = ((bv : ℕ) : ℂ)) →
      Band.wires cxDefs (F + (n+1)) cc
        (Band.strided Space.q bexp (.add bexp (.mul (.var "st") (.var "n"))) (.var "st"))
        = strideWires bv st n := by
    intro bexp bv hb
    rw [wires_strided_q cxDefs (F + (n+1)) cc _ _ _ bv (bv + st * n) st (hb _)
          (valN_add _ _ _ _ _ bv (st * n) (hb _)
            (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _) hst,
        show bv + st * n - bv + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  have hwa := hband (SExpr.var "qa") qa hEa
  have hwb := hband (SExpr.var "qb") qb hEb
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN n ju jv :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup ju jv n F cc _ _ _ hEn hEu hEv)
  -- ⚠ the binder bound is LOAD-BEARING off the band: `su % 2^n = su` only because `u < 2^n`.
  have hmod : ju % 2^n = ju := Nat.mod_eq_of_lt hju
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwb, hxorN, valN_toN (hEu (F + (n+1))),
               List.mem_append] at hp
    rcases hp with hp | hp
    · -- the PRESERVED band.  Off the written band by `hdisj`, so the fold never touched it.
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qa st n q.2 dim hst hlt hda, ?_⟩
      show writeBits (strideWires qb st n) _ (writeBits (strideWires qa st n)
          (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "u"))) (fun _ => false)) q.1 = _
      rw [hval, valN_toN (hEu (F + (n+1))),
          writeBits_stride_off qb st _ n _ (qa + st * q.2)
            (fun j hj he => hdisj q.2 hlt j hj he),
          writeBits_stride_at qa st ju hst n _ q.2 hlt]
    · -- the WRITTEN band.  ⚠ `Bool.xor_comm`: the `.prog` says `xorN(n, u, v)` and the circuit
      --   xors the SOURCE into the TARGET, i.e. `v ⊕ u`.  Check it, do not assume it — a genuine
      --   operand swap would look exactly like this and would be a defect.
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n q.2 dim hst hlt hdb, ?_⟩
      show writeBits (strideWires qb st n)
          (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "v")))
                   (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "u")) % 2^n)) _ q.1 = _
      rw [hval, valN_toN (hEu (F + (n+1))), valN_toN (hEv (F + (n+1))), hmod,
          writeBits_stride_at qb st _ hst n _ q.2 hlt,
          testBit_xorNN ju jv n q.2 hlt, nat_xor_eq, Nat.testBit_xor, Bool.xor_comm]
  · have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.tensor (.ketE (.var "u") (Band.strided Space.q (.var "qa")
                    (.add (.var "qa") (.mul (.var "st") (.var "n"))) (.var "st")))
                 (.ketE (.var "v") (Band.strided Space.q (.var "qb")
                    (.add (.var "qb") (.mul (.var "st") (.var "n"))) (.var "st"))))
          (fun _ => false)
        = writeBits (strideWires qb st n) jv
            (writeBits (strideWires qa st n) ju (fun _ => false)) := by
      simp only [basisOf, hwa, hwb, valN_toN (hEu (F + (n+1))), valN_toN (hEv (F + (n+1)))]
    rw [hbasis, valN_toN (hEu (F + (n+1))), valN_toN (hEv (F + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => update g (qb + st * k) (xor (g (qb + st * k)) (g (qa + st * k))))
      (List.range n)
      (fun k hk g => c_eval_cx_basis dim (qa + st * k) (qb + st * k)
        (stride_lt_dim qa st n k dim hst (List.mem_range.mp hk) hda)
        (stride_lt_dim qb st n k dim hst (List.mem_range.mp hk) hdb)
        (hdisj k (List.mem_range.mp hk) k (List.mem_range.mp hk)) g) _]
    rw [cxBand_fold_eq qa st qb st n hst hst hdisj ju jv n (le_refl n)]

theorem qclaInitP_spec_is_about_the_parsed_call (F dim n qa qb st : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hst : 0 < st)
    (hdisj : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (hda : qa + st * n ≤ dim) (hdb : qb + st * n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaInitP" [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxInitPReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, qclaInitP_lower dim n qa qb st G env venv,
     qclaInitP_correct F dim n qa qb st c hn hqa hqb hsv hst hdisj hda hdb⟩

/-- ⚠⚠ ANTI-VACUITY — and note WHICH hypothesis is the interesting one.  `hdisj` is a `∀/∀` over
two bands and is exactly the kind of `requires` that can be quietly unsatisfiable; here it is
discharged at the INTERLEAVED layout `qa = 0, qb = 1, st = 2`, i.e. the two bands genuinely
alternate rather than being separated by a gap that would make disjointness trivial. -/
theorem qclaInitP_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaInitP"
          [GExpr.lit 3, GExpr.lit 0, GExpr.lit 1, GExpr.lit 2] MapExpr.idM)).toBaseCom
          [] 8 [] 0 = some C
      ∧ specTriple cxInitPReq cxDefs (0 + (3+1))
          (ctxOf cxInitPReq 8 [("n",3),("qa",0),("qb",1),("st",2)]) 8 C :=
  qclaInitP_spec_is_about_the_parsed_call 0 8 3 0 1 2 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by omega) (by intro i _ j _; omega) (by omega) (by omega) 0 [] []

/-! ### §5b `qclaSumOut` and `qclaSumIn` — THE SAME FOLD, WITH THE STRIDES SWAPPED

    gadget qclaSumOut[…](n, qb, st, qz):  for 0 ≤ k < n: CX(qb + st*k, qz + k)
    gadget qclaSumIn […](n, qb, st, qz):  for 0 ≤ k < n: CX(qz + k,    qb + st*k)

★★ NOT A COPY OF §5a — the SAME `cxBand_fold_eq`, instantiated at `(ss, ts) = (st, 1)` and at
`(1, st)`.  That is what the four-parameter statement was for.

⚠ THE SECOND BAND IS A `range`, NOT A `strided`: the `.prog` writes `q[qz, qz + n)`.  Rail §9e's
`strideWires` covers both — the contiguous band is the `st = 1` case (`strideWires_zero_one`) —
so the two shapes meet in ONE notion and no second rail is needed.  Its wires come from
`wires_range_q`, not `wires_strided_q`.

⚠ NEITHER ROW NEEDS `Bool.xor_comm`, and `qclaInitP` DID.  The `.prog` writes the operands of
`xorN` in the order the circuit xors them here (`xorN(n, z, v)` with `v` the source), and in the
opposite order there.  That asymmetry is real and is in the artifact, not in the proof. -/

theorem qclaSumOut_lower (dim n qb st qz F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaSumOut" [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (Com.embedU (BaseUCom.CNOT (qb + st * k) (qz + k)))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CX (GExpr.lit (qb + st * (0 + k))) (GExpr.lit (qz + (0 + k))))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.CNOT (0 + (qb + st * (0 + k))) (0 + (qz + (0 + k))))) = _
  simp only [Nat.zero_add]

theorem qclaSumIn_lower (dim n qb st qz F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaSumIn" [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (Com.embedU (BaseUCom.CNOT (qz + k) (qb + st * k)))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CX (GExpr.lit (qz + (0 + k))) (GExpr.lit (qb + st * (0 + k))))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.CNOT (0 + (qz + (0 + k))) (0 + (qb + st * (0 + k))))) = _
  simp only [Nat.zero_add]

/-- ★★★★★★ **`qclaSumOut` MEETS ITS PARSED `assumes`/`ensures`.**  Source = the STRIDED `b` band,
target = the CONTIGUOUS `z` band. -/
theorem qclaSumOut_correct (F dim n qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hst : 0 < st)
    (hdisj : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j)
    (hdb : qb + st * n ≤ dim) (hdz : qz + n ≤ dim) :
    specTriple cxSumOutReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CNOT (qb + st * k) (qz + k)))) Com.cskip) := by
  have hdisj' : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + 1 * j := by
    intro i hi j hj; have := hdisj i hi j hj; omega
  have hdz' : qz + 1 * n ≤ dim := by omega
  refine specTriple_of_basis_relabel cxSumOutReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' =>
      writeBits (strideWires qz 1 n)
        (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "z")))
                 (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "v")) % 2^n))
        (writeBits (strideWires qb st n)
          (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "v"))) (fun _ => false)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("v", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("z", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro jv hjv jz hjz
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))] at hjv
  dsimp only
  set cc : Ctx := (c.withVar "v" ((jv : ℕ) : ℂ)).withVar "z" ((jz : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hBB : cc.lookupVar "qb" = ((qb : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hSS : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hZZ : cc.lookupVar "qz" = ((qz : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hVV : cc.lookupVar "v" = ((jv : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEE : cc.lookupVar "z" = ((jz : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hBB
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hSS
  have hEz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hZZ
  have hEv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hVV
  have hEe : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "z") = ((jz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hEE
  have hwb : Band.wires cxDefs (F + (n+1)) cc
      (Band.strided Space.q (.var "qb") (.add (.var "qb") (.mul (.var "st") (.var "n")))
        (.var "st")) = strideWires qb st n := by
    rw [wires_strided_q cxDefs (F + (n+1)) cc _ _ _ qb (qb + st * n) st (hEb _)
          (valN_add _ _ _ _ _ qb (st * n) (hEb _)
            (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _) hst,
        show qb + st * n - qb + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + (n+1)) cc
      (Band.range Space.q (.var "qz") (.add (.var "qz") (.var "n"))) = strideWires qz 1 n := by
    rw [wires_range_q cxDefs (F + (n+1)) cc _ _ qz (qz + n) (hEz _)
          (valN_add _ _ _ _ _ qz n (hEz _) (hEn _)),
        show qz + n - qz = n by omega]
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "z", .var "v"])) = xorNN n jz jv :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup jz jv n F cc _ _ _ hEn hEe hEv)
  have hmod : jv % 2^n = jv := Nat.mod_eq_of_lt hjv
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwb, hwz, hxorN, valN_toN (hEv (F + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n q.2 dim hst hlt hdb, ?_⟩
      show writeBits (strideWires qz 1 n) _ (writeBits (strideWires qb st n)
          (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "v"))) (fun _ => false)) q.1 = _
      rw [hval, valN_toN (hEv (F + (n+1))),
          writeBits_stride_off qz 1 _ n _ (qb + st * q.2)
            (fun j hj he => hdisj' q.2 hlt j hj he),
          writeBits_stride_at qb st jv hst n _ q.2 hlt]
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qz 1 n q.2 dim (by omega) hlt hdz', ?_⟩
      show writeBits (strideWires qz 1 n)
          (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "z")))
                   (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "v")) % 2^n)) _ q.1 = _
      rw [hval, valN_toN (hEv (F + (n+1))), valN_toN (hEe (F + (n+1))), hmod,
          writeBits_stride_at qz 1 _ (by omega) n _ q.2 hlt,
          testBit_xorNN jz jv n q.2 hlt, nat_xor_eq, Nat.testBit_xor]
  · have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.tensor (.ketE (.var "v") (Band.strided Space.q (.var "qb")
                    (.add (.var "qb") (.mul (.var "st") (.var "n"))) (.var "st")))
                 (.ketE (.var "z") (Band.range Space.q (.var "qz")
                    (.add (.var "qz") (.var "n")))))
          (fun _ => false)
        = writeBits (strideWires qz 1 n) jz
            (writeBits (strideWires qb st n) jv (fun _ => false)) := by
      simp only [basisOf, hwb, hwz, valN_toN (hEv (F + (n+1))), valN_toN (hEe (F + (n+1)))]
    rw [hbasis, valN_toN (hEv (F + (n+1))), valN_toN (hEe (F + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => update g (qz + 1 * k) (xor (g (qz + 1 * k)) (g (qb + st * k))))
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        -- ⚠ the act is applied under a LAMBDA, so `rw` cannot reach the `1 * k` inside it.
        --   `show` beta-reduces and states the cell at the spelling the fold uses.
        show c_eval (Com.embedU (BaseUCom.CNOT (qb + st * k) (qz + k))) (pureOf dim g)
            = pureOf dim (update g (qz + 1 * k) (xor (g (qz + 1 * k)) (g (qb + st * k))))
        rw [show qz + 1 * k = qz + k from by omega]
        exact c_eval_cx_basis dim (qb + st * k) (qz + k)
          (stride_lt_dim qb st n k dim hst hk' hdb)
          (by have := stride_lt_dim qz 1 n k dim (by omega) hk' hdz'; omega)
          (by have := hdisj k hk' k hk'; omega) g) _]
    rw [cxBand_fold_eq qb st qz 1 n hst (by omega) hdisj' jv jz n (le_refl n)]

/-- ★★★★★★ **`qclaSumIn` MEETS ITS PARSED `assumes`/`ensures`.**  The mirror image: source = the
CONTIGUOUS `z` band, target = the STRIDED `b` band. -/
theorem qclaSumIn_correct (F dim n qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hst : 0 < st)
    (hdisj : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j)
    (hdb : qb + st * n ≤ dim) (hdz : qz + n ≤ dim) :
    specTriple cxSumInReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CNOT (qz + k) (qb + st * k)))) Com.cskip) := by
  have hdisj' : ∀ i, i < n → ∀ j, j < n → qz + 1 * i ≠ qb + st * j := by
    intro i hi j hj; have := hdisj j hj i hi; omega
  have hdz' : qz + 1 * n ≤ dim := by omega
  refine specTriple_of_basis_relabel cxSumInReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' =>
      writeBits (strideWires qb st n)
        (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "v")))
                 (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "z")) % 2^n))
        (writeBits (strideWires qz 1 n)
          (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "z"))) (fun _ => false)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("v", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("z", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro jv hjv jz hjz
  -- ⚠⚠ THE SECOND BINDER'S BOUND IS EVALUATED IN THE **EXTENDED** CONTEXT.  `underBinders` threads
  --   `c.withVar "v" jv` into the second binder, so `2^n` here is read there and not in `c` — a
  --   `valN_var … hn` (stated at `c`) simply does not match.
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hn)))] at hjz
  dsimp only
  set cc : Ctx := (c.withVar "v" ((jv : ℕ) : ℂ)).withVar "z" ((jz : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hBB : cc.lookupVar "qb" = ((qb : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hSS : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hZZ : cc.lookupVar "qz" = ((qz : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hVV : cc.lookupVar "v" = ((jv : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEE : cc.lookupVar "z" = ((jz : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hBB
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hSS
  have hEz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hZZ
  have hEv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hVV
  have hEe : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "z") = ((jz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hEE
  have hwb : Band.wires cxDefs (F + (n+1)) cc
      (Band.strided Space.q (.var "qb") (.add (.var "qb") (.mul (.var "st") (.var "n")))
        (.var "st")) = strideWires qb st n := by
    rw [wires_strided_q cxDefs (F + (n+1)) cc _ _ _ qb (qb + st * n) st (hEb _)
          (valN_add _ _ _ _ _ qb (st * n) (hEb _)
            (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _) hst,
        show qb + st * n - qb + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  have hwz : Band.wires cxDefs (F + (n+1)) cc
      (Band.range Space.q (.var "qz") (.add (.var "qz") (.var "n"))) = strideWires qz 1 n := by
    rw [wires_range_q cxDefs (F + (n+1)) cc _ _ qz (qz + n) (hEz _)
          (valN_add _ _ _ _ _ qz n (hEz _) (hEn _)),
        show qz + n - qz = n by omega]
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "v", .var "z"])) = xorNN n jv jz :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup jv jz n F cc _ _ _ hEn hEv hEe)
  have hmod : jz % 2^n = jz := Nat.mod_eq_of_lt hjz
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwb, hwz, hxorN, valN_toN (hEe (F + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qz 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qz 1 n q.2 dim (by omega) hlt hdz', ?_⟩
      show writeBits (strideWires qb st n) _ (writeBits (strideWires qz 1 n)
          (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "z"))) (fun _ => false)) q.1 = _
      rw [hval, valN_toN (hEe (F + (n+1))),
          writeBits_stride_off qb st _ n _ (qz + 1 * q.2)
            (fun j hj he => hdisj' q.2 hlt j hj he),
          writeBits_stride_at qz 1 jz (by omega) n _ q.2 hlt]
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qb st n q.2 dim hst hlt hdb, ?_⟩
      show writeBits (strideWires qb st n)
          (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "v")))
                   (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "z")) % 2^n)) _ q.1 = _
      rw [hval, valN_toN (hEv (F + (n+1))), valN_toN (hEe (F + (n+1))), hmod,
          writeBits_stride_at qb st _ hst n _ q.2 hlt,
          testBit_xorNN jv jz n q.2 hlt, nat_xor_eq, Nat.testBit_xor]
  · have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.tensor (.ketE (.var "z") (Band.range Space.q (.var "qz")
                    (.add (.var "qz") (.var "n"))))
                 (.ketE (.var "v") (Band.strided Space.q (.var "qb")
                    (.add (.var "qb") (.mul (.var "st") (.var "n"))) (.var "st"))))
          (fun _ => false)
        = writeBits (strideWires qb st n) jv
            (writeBits (strideWires qz 1 n) jz (fun _ => false)) := by
      simp only [basisOf, hwb, hwz, valN_toN (hEv (F + (n+1))), valN_toN (hEe (F + (n+1)))]
    rw [hbasis, valN_toN (hEv (F + (n+1))), valN_toN (hEe (F + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => update g (qb + st * k) (xor (g (qb + st * k)) (g (qz + 1 * k))))
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (Com.embedU (BaseUCom.CNOT (qz + k) (qb + st * k))) (pureOf dim g)
            = pureOf dim (update g (qb + st * k) (xor (g (qb + st * k)) (g (qz + 1 * k))))
        rw [show qz + 1 * k = qz + k from by omega]
        exact c_eval_cx_basis dim (qz + k) (qb + st * k)
          (by have := stride_lt_dim qz 1 n k dim (by omega) hk' hdz'; omega)
          (stride_lt_dim qb st n k dim hst hk' hdb)
          (by have := hdisj k hk' k hk'; omega) g) _]
    rw [cxBand_fold_eq qz 1 qb st n (by omega) hst hdisj' jz jv n (le_refl n)]

/-! ### §5c THE WELDS AND THE WITNESSES -/

theorem qclaSumOut_spec_is_about_the_parsed_call (F dim n qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hst : 0 < st) (hdisj : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j)
    (hdb : qb + st * n ≤ dim) (hdz : qz + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaSumOut" [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxSumOutReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, qclaSumOut_lower dim n qb st qz G env venv,
     qclaSumOut_correct F dim n qb st qz c hn hqb hsv hqz hst hdisj hdb hdz⟩

theorem qclaSumIn_spec_is_about_the_parsed_call (F dim n qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hst : 0 < st) (hdisj : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j)
    (hdb : qb + st * n ≤ dim) (hdz : qz + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaSumIn" [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxSumInReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, qclaSumIn_lower dim n qb st qz G env venv,
     qclaSumIn_correct F dim n qb st qz c hn hqb hsv hqz hst hdisj hdb hdz⟩

/-- ⚠⚠ ANTI-VACUITY for both, at `qb = 0, st = 2, qz = 7` — the strided band occupies the EVEN
wires `0,2,4` and the contiguous band `7,8,9`, so `hdisj` is met by genuinely separated bands and
neither row is being read at a degenerate layout. -/
theorem qclaSum_rows_are_satisfiable :
    (∃ C : BaseCom 12,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaSumOut"
          [GExpr.lit 3, GExpr.lit 0, GExpr.lit 2, GExpr.lit 7] MapExpr.idM)).toBaseCom
          [] 12 [] 0 = some C
      ∧ specTriple cxSumOutReq cxDefs (0 + (3+1))
          (ctxOf cxSumOutReq 12 [("n",3),("qb",0),("st",2),("qz",7)]) 12 C)
    ∧ (∃ C : BaseCom 12,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaSumIn"
          [GExpr.lit 3, GExpr.lit 0, GExpr.lit 2, GExpr.lit 7] MapExpr.idM)).toBaseCom
          [] 12 [] 0 = some C
      ∧ specTriple cxSumInReq cxDefs (0 + (3+1))
          (ctxOf cxSumInReq 12 [("n",3),("qb",0),("st",2),("qz",7)]) 12 C) :=
  ⟨qclaSumOut_spec_is_about_the_parsed_call 0 12 3 0 2 7 _
      (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by omega) (by intro i hi j hj; omega) (by omega) (by omega) 0 [] [],
   qclaSumIn_spec_is_about_the_parsed_call 0 12 3 0 2 7 _
      (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
      (by omega) (by intro i hi j hj; omega) (by omega) (by omega) 0 [] []⟩

/-! ## §6 `cPrepConst` — THE FIRST ROW WHOSE CELL IS AN `if`

    gadget cPrepConst[q: addBase + n](addBase, cst, n):
      for 0 ≤ i < n:
        if (cst >> i) % 2 = 1:
          X(addBase + i)

    spec cPrepConst:
      ∀ y < 2^n .
        requires  addBase + n ≤ dim
        assumes   {{ |y⟩_q[addBase, addBase + n) }}
        ensures   {{ |xorN(n, y, cst)⟩_q[addBase, addBase + n) }}

★★ **THE PREVIOUS DESIGN ALREADY SOLVED THE HARD PART OF THIS ROW, AND IT IS THE `if`.**
`FormalRV/Arithmetic/Corpus/CorpusArithCuccaro.ccPcCell_lower` is the same cell over
`cuccaro.prog`'s `ccPrepareConstRead`, and its docstring states the trap outright:

  ⚠ `(if p then a else b).toBaseCom` is NOT `rfl`-equal to `if p then a.toBaseCom else b.toBaseCom`
    at a symbolic `p` — do the `by_cases` FIRST, then `elab_ite`.

That is quoted, not rediscovered.  ★ The two `ensures` are also the same shape — `xorN(bits, u, cst)`
there, `xorN(n, y, cst)` here — which is the tell that `80_CainXu2026.prog` was transcribed from the
same family.

⚠ WHAT IS **NOT** REUSABLE: `ccPrepareConstRead`'s row goes through §12c's `gateCom` TRANSPLANT
because a `cuccaro_prepareConstRead` GATE exists to transplant from.  Cain–Xu's `cPrepConst` has no
`Gate`-level twin (`FormalRV/Shor/Program/QCLA.lean` validates by `#guard`, not by theorem), so this
row goes through §4 + §5 directly.  The `if` handling transfers; the transplant does not. -/

/-- ★★★★★ **`m` TRIPS OF A CONSTANT-MASKED FLIP XOR IN THE MASK'S LOW `m` BITS.**

★ `notB_fold_eq` is the `cst = 2^n - 1` case of this, but NOT an instance of it: there the cell is
an unconditional `update` and here it is an `if`, so the two `act` functions differ as TERMS and
`c_eval_loop_basis` needs the one the circuit actually produces.  Kept apart deliberately. -/
theorem constFlip_fold_eq (a st n cst : Nat) (hst : 0 < st) (y : Nat) :
    ∀ m, m ≤ n →
      (List.range m).foldl
          (fun g k => if Nat.testBit cst k then update g (a + st * k) (!g (a + st * k)) else g)
          (writeBits (strideWires a st n) y (fun _ => false))
        = writeBits (strideWires a st n) (Nat.xor y (cst % 2^m)) (fun _ => false) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.mod_one, nat_xor_eq, Nat.xor_zero]
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      -- the two masks differ ONLY at bit `M`, and the cell fires exactly when `cst` has it set.
      have hb : ∀ i, i ≠ M → Nat.testBit (cst % 2^(M+1)) i = Nat.testBit (cst % 2^M) i := by
        intro i hi
        simp only [Nat.testBit_mod_two_pow]
        have : (decide (i < M + 1)) = (decide (i < M)) := by
          simp only [decide_eq_decide]; omega
        rw [this]
      have hbM : Nat.testBit (cst % 2^(M+1)) M = Nat.testBit cst M := by
        simp [Nat.testBit_mod_two_pow]
      have hbM' : Nat.testBit (cst % 2^M) M = false := by
        simp [Nat.testBit_mod_two_pow]
      by_cases hc : Nat.testBit cst M
      · rw [if_pos hc]
        funext x
        by_cases hx : ∃ i, i < n ∧ x = a + st * i
        · obtain ⟨i, hi, rfl⟩ := hx
          rw [writeBits_stride_at a st _ hst n _ i hi]
          by_cases hiM : i = M
          · subst hiM
            rw [update_eq, writeBits_stride_at a st _ hst n _ i hi,
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hbM', hbM, hc]
            simp
          · have hne : a + st * i ≠ a + st * M := by
              intro he; exact hiM (Nat.eq_of_mul_eq_mul_left hst (by omega))
            rw [update_neq _ _ _ _ hne, writeBits_stride_at a st _ hst n _ i hi,
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hb i hiM]
        · simp only [not_exists, not_and] at hx
          rw [update_neq _ _ _ _ (fun he => absurd he (hx M (by omega))),
              writeBits_stride_off a st _ n _ x (fun i hi he => absurd he (hx i hi)),
              writeBits_stride_off a st _ n _ x (fun i hi he => absurd he (hx i hi))]
      · rw [if_neg hc]
        refine writeBits_stride_congr a st n hst _ _ _ ?_
        intro j hj
        rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor]
        by_cases hjM : j = M
        · -- ⚠ `rw [hjM]`, NOT `subst`: `subst` eliminates `M` in favour of `j`, and then every
          --   `hbM`/`hbM'` in scope is about a name that no longer exists.
          rw [hjM, hbM', hbM, (by simpa using hc : Nat.testBit cst M = false)]
        · rw [hb j hjM]

/-! ### §6a THE CIRCUIT — ⚠ the `if` must be split BEFORE `elab_ite`

⚠ FUEL `F+4`: `.call` (1) + `elab_forRange` (1) + the `ite` (1) + the leaf (1).  One more level
than `qclaNotB` and for exactly one reason — the conditional is a term the elaborator must step
through. -/

theorem cPrepConst_cell_lower (dim addBase cst k F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
          (Circ.X (GExpr.add (GExpr.lit addBase) (GExpr.var "i"))) Circ.skip)).toBaseCom
        [] dim venv 0
      = some (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k)) else Com.cskip) := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit cst k
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = true :=
      hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    show some (Com.embedU (BaseUCom.X (0 + (addBase + k)))) = _
    simp only [Nat.zero_add]
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem cPrepConst_lower (dim addBase cst n F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
                   else Com.cskip)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
              (Circ.X (GExpr.add (GExpr.lit addBase) (GExpr.var "i"))) Circ.skip))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => cPrepConst_cell_lower dim addBase cst k F env venv) n

/-! ### §6b THE ROW -/

/-- ★★★★★★ **`cPrepConst` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem cPrepConst_correct (F dim addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ))
    (hdim : addBase + n ≤ dim) :
    specTriple cxPrepConstReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
           else Com.cskip)) Com.cskip) := by
  refine specTriple_of_basis_relabel cxPrepConstReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' => writeBits (strideWires addBase 1 n)
      (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "y"))) (cst % 2^n))
      (fun _ => false))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("y", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro jy hjy
  dsimp only
  set cc : Ctx := c.withVar "y" ((jy : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAB : cc.lookupVar "addBase" = ((addBase : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCS : cc.lookupVar "cst" = ((cst : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hYY : cc.lookupVar "y" = ((jy : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "addBase") = ((addBase : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAB
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "cst") = ((cst : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCS
  have hEy : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hYY
  have hw : Band.wires cxDefs (F + (n+1)) cc
      (Band.range Space.q (.var "addBase") (.add (.var "addBase") (.var "n")))
      = strideWires addBase 1 n := by
    rw [wires_range_q cxDefs (F + (n+1)) cc _ _ addBase (addBase + n) (hEa _)
          (valN_add _ _ _ _ _ addBase n (hEa _) (hEn _)),
        show addBase + n - addBase = n by omega]
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "y", .var "cst"])) = xorNN n jy cst :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup jy cst n F cc _ _ _
      hEn hEy hEc)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw, hxorN] at hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨hlt, hval⟩ := stride_zipIdx_mem addBase 1 n q hq
    subst hqe
    refine ⟨by rw [hval]; exact stride_lt_dim addBase 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
    show writeBits (strideWires addBase 1 n)
        (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "y"))) (cst % 2^n))
        (fun _ => false) q.1 = _
    rw [hval, valN_toN (hEy (F + (n+1))),
        writeBits_stride_at addBase 1 _ (by omega) n _ q.2 hlt,
        testBit_xorNN jy cst n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
        show Nat.testBit (cst % 2^n) q.2 = Nat.testBit cst q.2 by
          simp [Nat.testBit_mod_two_pow, hlt]]
  · have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.ketE (.var "y") (Band.range Space.q (.var "addBase")
          (.add (.var "addBase") (.var "n")))) (fun _ => false)
        = writeBits (strideWires addBase 1 n) jy (fun _ => false) := by
      simp only [basisOf, hw, valN_toN (hEy (F + (n+1)))]
    rw [hbasis, valN_toN (hEy (F + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => if Nat.testBit cst k then update g (addBase + 1 * k) (!g (addBase + 1 * k))
                  else g)
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
                     else Com.cskip) (pureOf dim g)
            = pureOf dim (if Nat.testBit cst k
                          then update g (addBase + 1 * k) (!g (addBase + 1 * k)) else g)
        rw [show addBase + 1 * k = addBase + k from by omega]
        by_cases hc : Nat.testBit cst k
        · rw [if_pos hc, if_pos hc]
          exact c_eval_x_basis dim (addBase + k)
            (by have := stride_lt_dim addBase 1 n k dim (by omega) hk' (by omega : addBase + 1 * n ≤ dim)
                omega) g
        · rw [if_neg hc, if_neg hc]; rfl) _]
    rw [constFlip_fold_eq addBase 1 n cst (by omega) jy n (le_refl n)]

theorem cPrepConst_spec_is_about_the_parsed_call (F dim addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ)) (hdim : addBase + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+4) env
          (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxPrepConstReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, cPrepConst_lower dim addBase cst n G env venv,
     cPrepConst_correct F dim addBase cst n c hn hab hcs hdim⟩

/-- ⚠⚠ ANTI-VACUITY at a mask that is neither all-zeros nor all-ones: `cst = 5 = 0b101` over three
wires, so the `if` genuinely fires on two trips and genuinely does not on the third.  A witness at
`cst = 0` or `cst = 2^n-1` would exercise only one branch of the cell. -/
theorem cPrepConst_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 4 [] (Circ.call "cPrepConst"
          [GExpr.lit 1, GExpr.lit 5, GExpr.lit 3] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple cxPrepConstReq cxDefs (0 + (3+1))
          (ctxOf cxPrepConstReq 8 [("addBase",1),("cst",5),("n",3)]) 8 C :=
  cPrepConst_spec_is_about_the_parsed_call 0 8 1 5 3 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) 0 [] []

/-! ## §7 `cPrepMasked` — the `if` CELL, NOW WITH A CONTROL WIRE

    gadget cPrepMasked[q: addBase + n](ctrlIdx, addBase, cst, n):
      for 0 ≤ i < n:
        if (cst >> i) % 2 = 1:
          CX(ctrlIdx, addBase + i)

    spec cPrepMasked:
      ∀ y < 2^n . ∀ f < 2 .
        requires  (∀ i < n . ctrlIdx ≠ addBase + i)
                  ∧  addBase + n ≤ dim  ∧  ctrlIdx < dim
        assumes   {{ |f⟩_q[ctrlIdx] ⊗ |y⟩_q[addBase, addBase + n) }}
        ensures   {{ |f⟩_q[ctrlIdx] ⊗ |xorN(n, y, f*cst)⟩_q[addBase, addBase + n) }}

★ `§6`'s cell with the flip made CONDITIONAL on a wire instead of unconditional.  The `assumes` is
a TENSOR whose FIRST factor is a single wire, so the band write sits ON TOP of the control — which
is exactly the shape Rail §9e's `update_writeBits_stride` docstring records
(*"the base state is ARBITRARY, not `fun _ => false`"*).

⚠ THE CONTROL IS READ ON EVERY TRIP, THROUGH THE BAND WRITE.  `ctrlIdx ≠ addBase + i` is what makes
that read stable; without it the `k`-th trip could read a wire an earlier trip had flipped. -/

/-- ★★★★★ **`m` TRIPS OF A CONTROL-GATED, CONSTANT-MASKED FLIP.**  The band ends up xored with
`(if d then cst else 0)`'s low `m` bits — the control multiplies the whole mask, which is exactly
what the `.prog`'s `f*cst` says. -/
theorem ctrlFlip_fold_eq (a n cst ctl : Nat) (hctl : ∀ i, i < n → ctl ≠ a + 1 * i)
    (d : Bool) (y : Nat) :
    ∀ m, m ≤ n →
      (List.range m).foldl
          (fun g k => if Nat.testBit cst k
                      then update g (a + 1 * k) (xor (g (a + 1 * k)) (g ctl)) else g)
          (writeBits (strideWires a 1 n) y (update (fun _ => false) ctl d))
        = writeBits (strideWires a 1 n) (Nat.xor y ((if d then cst else 0) % 2^m))
            (update (fun _ => false) ctl d) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.mod_one, nat_xor_eq, Nat.xor_zero]
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      -- ★ the CONTROL survives the band write, on every trip — this is what `hctl` buys.
      have hctlv : ∀ V : Nat, writeBits (strideWires a 1 n) V
            (update (fun _ => false) ctl d) ctl = d := by
        intro V
        rw [writeBits_stride_off a 1 V n _ ctl (fun i hi he => hctl i hi he), update_eq]
      have hb : ∀ i, i ≠ M →
          Nat.testBit ((if d then cst else 0) % 2^(M+1)) i
            = Nat.testBit ((if d then cst else 0) % 2^M) i := by
        intro i hi
        simp only [Nat.testBit_mod_two_pow]
        have : (decide (i < M + 1)) = (decide (i < M)) := by
          simp only [decide_eq_decide]; omega
        rw [this]
      have hbM : Nat.testBit ((if d then cst else 0) % 2^(M+1)) M
          = Nat.testBit (if d then cst else 0) M := by
        simp [Nat.testBit_mod_two_pow]
      have hbM' : Nat.testBit ((if d then cst else 0) % 2^M) M = false := by
        simp [Nat.testBit_mod_two_pow]
      by_cases hc : Nat.testBit cst M
      · rw [if_pos hc, hctlv]
        funext x
        by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
        · obtain ⟨i, hi, rfl⟩ := hx
          rw [writeBits_stride_at a 1 _ (by omega) n _ i hi]
          by_cases hiM : i = M
          · rw [hiM, update_eq, writeBits_stride_at a 1 _ (by omega) n _ M (by omega),
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hbM', hbM]
            cases d <;> simp [hc]
          · have hne : a + 1 * i ≠ a + 1 * M := by omega
            rw [update_neq _ _ _ _ hne, writeBits_stride_at a 1 _ (by omega) n _ i hi,
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hb i hiM]
        · simp only [not_exists, not_and] at hx
          rw [update_neq _ _ _ _ (fun he => absurd he (hx M (by omega))),
              writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi)),
              writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi))]
      · rw [if_neg hc]
        refine writeBits_stride_congr a 1 n (by omega) _ _ _ ?_
        intro j hj
        rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor]
        by_cases hjM : j = M
        · rw [hjM, hbM', hbM]
          cases d <;> simp [(by simpa using hc : Nat.testBit cst M = false)]
        · rw [hb j hjM]

/-! ### §7a THE CIRCUIT -/

theorem cPrepMasked_cell_lower (dim ctrlIdx addBase cst k F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
          (Circ.CX (GExpr.lit ctrlIdx) (GExpr.add (GExpr.lit addBase) (GExpr.var "i")))
          Circ.skip)).toBaseCom [] dim venv 0
      = some (if Nat.testBit cst k
              then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k)) else Com.cskip) := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit cst k
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = true :=
      hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    show some (Com.embedU (BaseUCom.CNOT (0 + ctrlIdx) (0 + (addBase + k)))) = _
    simp only [Nat.zero_add]
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem cPrepMasked_lower (dim ctrlIdx addBase cst n F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cPrepMasked" [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst,
          GExpr.lit n] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
                   else Com.cskip)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
              (Circ.CX (GExpr.lit ctrlIdx) (GExpr.add (GExpr.lit addBase) (GExpr.var "i")))
              Circ.skip))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => cPrepMasked_cell_lower dim ctrlIdx addBase cst k F env venv) n

/-! ### §7b THE ROW -/

/-- ★★★★★★ **`cPrepMasked` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ THE `f*cst` IN THE `ensures` IS WHERE THE CONTROL ENTERS THE VALUE, and the binder `∀ f < 2` is
what makes it a MASK rather than a multiplication: at `f ∈ {0,1}` the product is `0` or `cst`, which
is what the circuit computes.  The two instances are discharged by `interval_cases`, and that is
the whole claim — the block is about a single control bit. -/
theorem cPrepMasked_correct (F dim ctrlIdx addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ))
    (hci : c.lookupVar "ctrlIdx" = ((ctrlIdx : ℕ) : ℂ))
    (hctl : ∀ i, i < n → ctrlIdx ≠ addBase + i)
    (hdim : addBase + n ≤ dim) (hcd : ctrlIdx < dim) :
    specTriple cxPrepMaskedReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
           else Com.cskip)) Com.cskip) := by
  have hctl' : ∀ i, i < n → ctrlIdx ≠ addBase + 1 * i := by
    intro i hi; have := hctl i hi; omega
  refine specTriple_of_basis_relabel cxPrepMaskedReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' => writeBits (strideWires addBase 1 n)
      (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "y")))
        ((if Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "f"))) 0
          then cst else 0) % 2^n))
      (update (fun _ => false) ctrlIdx
        (Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "f"))) 0)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("y", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))), ("f", some (SExpr.lit 2))] c _
  intro jy hjy jf hjf
  rw [cc_bound] at hjf
  dsimp only
  set cc : Ctx := (c.withVar "y" ((jy : ℕ) : ℂ)).withVar "f" ((jf : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAB : cc.lookupVar "addBase" = ((addBase : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCS : cc.lookupVar "cst" = ((cst : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCI : cc.lookupVar "ctrlIdx" = ((ctrlIdx : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hYY : cc.lookupVar "y" = ((jy : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hFF : cc.lookupVar "f" = ((jf : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "addBase") = ((addBase : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAB
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "cst") = ((cst : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCS
  have hEi : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "ctrlIdx") = ((ctrlIdx : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCI
  have hEy : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hYY
  have hEf : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "f") = ((jf : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hFF
  have hw : Band.wires cxDefs (F + (n+1)) cc
      (Band.range Space.q (.var "addBase") (.add (.var "addBase") (.var "n")))
      = strideWires addBase 1 n := by
    rw [wires_range_q cxDefs (F + (n+1)) cc _ _ addBase (addBase + n) (hEa _)
          (valN_add _ _ _ _ _ addBase n (hEa _) (hEn _)),
        show addBase + n - addBase = n by omega]
  have hwc : Band.wires cxDefs (F + (n+1)) cc (Band.one Space.q (.var "ctrlIdx")) = [ctrlIdx] :=
    wires_one_q cxDefs (F + (n+1)) cc (SExpr.var "ctrlIdx") ctrlIdx (hEi _)
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "y", .mul (.var "f") (.var "cst")]))
        = xorNN n jy (jf * cst) :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup jy (jf * cst) n F cc _ _ _
      hEn hEy (fun f => valN_mul _ _ _ _ _ _ _ (hEf f) (hEc f)))
  -- ★ THE MASK IDENTITY, and it is the whole content of the row: at `f < 2` the `.prog`'s
  --   `f*cst` IS the circuit's "flip the whole mask, or nothing".
  have hmask : ∀ j, (if Nat.testBit jf 0 then cst else 0).testBit j = (jf * cst).testBit j := by
    intro j; interval_cases jf <;> simp
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw, hwc, hxorN, valN_toN (hEf (F + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · -- the CONTROL wire, preserved
      simp only [List.zipIdx, List.map_cons, List.map_nil, List.mem_cons,
                 List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hcd, ?_⟩
      show writeBits (strideWires addBase 1 n) _
          (update (fun _ => false) ctrlIdx
            (Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "f"))) 0)) ctrlIdx = _
      rw [valN_toN (hEf (F + (n+1))),
          writeBits_stride_off addBase 1 _ n _ ctrlIdx (fun i hi he => hctl' i hi he), update_eq]
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem addBase 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim addBase 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show writeBits (strideWires addBase 1 n)
          (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "y")))
            ((if Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "f"))) 0
              then cst else 0) % 2^n)) _ q.1 = _
      rw [hval, valN_toN (hEy (F + (n+1))), valN_toN (hEf (F + (n+1))),
          writeBits_stride_at addBase 1 _ (by omega) n _ q.2 hlt,
          testBit_xorNN jy (jf * cst) n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
          show Nat.testBit ((if Nat.testBit jf 0 then cst else 0) % 2^n) q.2
              = Nat.testBit (jf * cst) q.2 by
            rw [Nat.testBit_mod_two_pow, hmask q.2]; simp [hlt]]
  · have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.tensor (.ketE (.var "f") (Band.one Space.q (.var "ctrlIdx")))
                 (.ketE (.var "y") (Band.range Space.q (.var "addBase")
                    (.add (.var "addBase") (.var "n"))))) (fun _ => false)
        = writeBits (strideWires addBase 1 n) jy
            (update (fun _ => false) ctrlIdx (Nat.testBit jf 0)) := by
      simp only [basisOf, hw, hwc, valN_toN (hEy (F + (n+1))), valN_toN (hEf (F + (n+1))),
                 writeBits_one]
    rw [hbasis, valN_toN (hEy (F + (n+1))), valN_toN (hEf (F + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => if Nat.testBit cst k
                  then update g (addBase + 1 * k) (xor (g (addBase + 1 * k)) (g ctrlIdx)) else g)
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
                     else Com.cskip) (pureOf dim g)
            = pureOf dim (if Nat.testBit cst k
                          then update g (addBase + 1 * k) (xor (g (addBase + 1 * k)) (g ctrlIdx))
                          else g)
        rw [show addBase + 1 * k = addBase + k from by omega]
        by_cases hc : Nat.testBit cst k
        · rw [if_pos hc, if_pos hc]
          exact c_eval_cx_basis dim ctrlIdx (addBase + k) hcd
            (by have := stride_lt_dim addBase 1 n k dim (by omega) hk'
                          (by omega : addBase + 1 * n ≤ dim)
                omega)
            (by have := hctl k hk'; omega) g
        · rw [if_neg hc, if_neg hc]; rfl) _]
    rw [ctrlFlip_fold_eq addBase n cst ctrlIdx hctl' (Nat.testBit jf 0) jy n (le_refl n)]

theorem cPrepMasked_spec_is_about_the_parsed_call (F dim ctrlIdx addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ))
    (hci : c.lookupVar "ctrlIdx" = ((ctrlIdx : ℕ) : ℂ))
    (hctl : ∀ i, i < n → ctrlIdx ≠ addBase + i)
    (hdim : addBase + n ≤ dim) (hcd : ctrlIdx < dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+4) env
          (Circ.call "cPrepMasked" [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst,
            GExpr.lit n] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxPrepMaskedReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, cPrepMasked_lower dim ctrlIdx addBase cst n G env venv,
     cPrepMasked_correct F dim ctrlIdx addBase cst n c hn hab hcs hci hctl hdim hcd⟩

/-- ⚠⚠ ANTI-VACUITY, again at a mask that fires on some trips and not others (`cst = 5`), and with
the control BELOW the band (`ctrlIdx = 0`, band at `1..3`) so `hctl` is met by a real separation. -/
theorem cPrepMasked_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 4 [] (Circ.call "cPrepMasked"
          [GExpr.lit 0, GExpr.lit 1, GExpr.lit 5, GExpr.lit 3] MapExpr.idM)).toBaseCom
          [] 8 [] 0 = some C
      ∧ specTriple cxPrepMaskedReq cxDefs (0 + (3+1))
          (ctxOf cxPrepMaskedReq 8 [("ctrlIdx",0),("addBase",1),("cst",5),("n",3)]) 8 C :=
  cPrepMasked_spec_is_about_the_parsed_call 0 8 0 1 5 3 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by intro i hi; omega) (by omega) (by omega) 0 [] []

/-! ## §8 `qclaInitG` — THE FIRST ROW WHOSE `ensures` NESTS ONE `define` INSIDE ANOTHER

    gadget qclaInitG[…](n, qa, qb, st, qz):
      for 0 ≤ k < n:
        CCX(qa + st*k, qb + st*k, qz + k + 1)

    spec qclaInitG:
      ∀ u < 2^n . ∀ v < 2^n . ∀ z < 2^n .
        assumes {{ |u⟩_q[qa, qa+st*n : st) ⊗ |v⟩_q[qb, qb+st*n : st) ⊗ |z⟩_q[qz+1, qz+n+1) }}
        ensures {{ |u⟩ ⊗ |v⟩ ⊗ |xorN(n, z, andN(n, u, v))⟩_q[qz+1, qz+n+1) }}

⚠⚠ **`xorN(n, z, andN(n, u, v))` IS WHY `xorN_value_at` HAD TO EXIST.**  The `∀ f` form demanded
its argument at EVERY fuel, which a nested `define` can never satisfy — `.app` is the one
fuel-consuming arm, so `andN(n,u,v)` evaluates to `0` at small fuel.  Rail §8a′ now ships the
single-fuel form and this is its first consumer.

★ THE FUEL ARITHMETIC IS THE WHOLE PLUMBING: the OUTER `xorN` at `k = n` needs its argument at
`F' + n`, and the INNER `andN` chain delivers at `F + (n+1)`.  Setting `F' = F + 1` makes those the
same number — which is why this block is stated at `(F+1) + (n+1)` and not at `F + (n+1)`.

★ NO BINDER BOUND IS NEEDED HERE, unlike `qclaInitP`: the mask is `(u &&& v) % 2^n` and the band
reads only bits `< n`, so `% 2^n` is invisible.  `qclaInitP` needed `u < 2^n` because its mask was
`u` itself. -/

theorem qclaInitG_lower (dim n qa qb st qz F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaInitG" [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st,
          GExpr.lit qz] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1))))
                Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CCX (GExpr.lit (qa + st * (0 + k))) (GExpr.lit (qb + st * (0 + k)))
            (GExpr.lit (qz + (0 + k) + 1))) (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.CCX (0 + (qa + st * (0 + k))) (0 + (qb + st * (0 + k)))
    (0 + (qz + (0 + k) + 1)))) = _
  simp only [Nat.zero_add]

/-- ★★★★★★ **`qclaInitG` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaInitG_correct (F dim n qa qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1)
    (hbz : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1)
    (hda : qa + st * n ≤ dim) (hdb : qb + st * n ≤ dim) (hdz : qz + n + 1 ≤ dim) :
    specTriple cxInitGReq cxDefs ((F+1) + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1)))) Com.cskip) := by
  have haz' : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ (qz+1) + 1 * j := by
    intro i hi j hj; have := haz i hi j hj; omega
  have hbz' : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ (qz+1) + 1 * j := by
    intro i hi j hj; have := hbz i hi j hj; omega
  refine specTriple_of_basis_relabel cxInitGReq cxDefs ((F+1) + (n+1)) c dim _ _ _
    (fun c' =>
      writeBits (strideWires (qz+1) 1 n)
        (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "z")))
          ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u")))
                     (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "v")))) % 2^n))
        (writeBits (strideWires qb st n)
          (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "v")))
          (writeBits (strideWires qa st n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u"))) (fun _ => false))))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs ((F+1) + (n+1))
    [("u", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("v", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("z", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro ju hju jv hjv jz hjz
  dsimp only
  set cc : Ctx := ((c.withVar "u" ((ju : ℕ) : ℂ)).withVar "v" ((jv : ℕ) : ℂ)).withVar
    "z" ((jz : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAA : cc.lookupVar "qa" = ((qa : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hBB : cc.lookupVar "qb" = ((qb : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hSS : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hZB : cc.lookupVar "qz" = ((qz : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hUU : cc.lookupVar "u" = ((ju : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hVV : cc.lookupVar "v" = ((jv : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hZZ : cc.lookupVar "z" = ((jz : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAA
  have hEb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hBB
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hSS
  have hEz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hZB
  have hEu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hUU
  have hEv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hVV
  have hEZ : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "z") = ((jz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hZZ
  have hband : ∀ (bexp : SExpr) (bv : Nat), (∀ f, SExpr.evalF cxDefs f cc bexp = ((bv : ℕ) : ℂ)) →
      Band.wires cxDefs ((F+1) + (n+1)) cc
        (Band.strided Space.q bexp (.add bexp (.mul (.var "st") (.var "n"))) (.var "st"))
        = strideWires bv st n := by
    intro bexp bv hb
    rw [wires_strided_q cxDefs ((F+1) + (n+1)) cc _ _ _ bv (bv + st * n) st (hb _)
          (valN_add _ _ _ _ _ bv (st * n) (hb _)
            (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _) hst,
        show bv + st * n - bv + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  have hwa := hband (SExpr.var "qa") qa hEa
  have hwb := hband (SExpr.var "qb") qb hEb
  have hwz : Band.wires cxDefs ((F+1) + (n+1)) cc
      (Band.range Space.q (.add (.var "qz") (.lit 1))
        (.add (.add (.var "qz") (.var "n")) (.lit 1))) = strideWires (qz+1) 1 n := by
    rw [wires_range_q cxDefs ((F+1) + (n+1)) cc _ _ (qz+1) (qz+n+1)
          (valN_add _ _ _ _ _ qz 1 (hEz _) (valN_lit _ _ _ _))
          (valN_add _ _ _ _ _ (qz+n) 1 (valN_add _ _ _ _ _ qz n (hEz _) (hEn _))
            (valN_lit _ _ _ _)),
        show qz + n + 1 - (qz + 1) = n by omega]
  -- ★★ THE NESTED `define`, and the fuel bookkeeping that makes it fit.
  have handN : SExpr.evalF cxDefs ((F+1) + n) cc
      (SExpr.app "andN" [.var "n", .var "u", .var "v"]) = ((andNN n ju jv : Nat) : ℂ) := by
    rw [show (F+1) + n = F + (n+1) from by omega]
    exact andN_value_at cxDefs cx_andN_lookup cx_bit_lookup ju jv n F cc _ _ _
      (hEn _) (hEu _) (hEv _)
  have hxorN : toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "z",
        SExpr.app "andN" [.var "n", .var "u", .var "v"]])) = xorNN n jz (andNN n ju jv) :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup jz (andNN n ju jv) n (F+1) cc
      _ _ _ (hEn _) (hEZ _) handN)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwb, hwz, hxorN, valN_toN (hEu ((F+1) + (n+1))),
               valN_toN (hEv ((F+1) + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · -- the FIRST preserved band
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qa st n q.2 dim hst hlt hda, ?_⟩
        show writeBits (strideWires (qz+1) 1 n) _ (writeBits (strideWires qb st n) _
            (writeBits (strideWires qa st n)
              (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u"))) (fun _ => false)))
            q.1 = _
        rw [hval, valN_toN (hEu ((F+1) + (n+1))),
            writeBits_stride_off (qz+1) 1 _ n _ (qa + st * q.2)
              (fun j hj he => haz' q.2 hlt j hj he),
            writeBits_stride_off qb st _ n _ (qa + st * q.2)
              (fun j hj he => hab q.2 hlt j hj he),
            writeBits_stride_at qa st ju hst n _ q.2 hlt]
      · -- the SECOND preserved band
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qb st n q.2 dim hst hlt hdb, ?_⟩
        show writeBits (strideWires (qz+1) 1 n) _ (writeBits (strideWires qb st n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "v"))) _) q.1 = _
        rw [hval, valN_toN (hEv ((F+1) + (n+1))),
            writeBits_stride_off (qz+1) 1 _ n _ (qb + st * q.2)
              (fun j hj he => hbz' q.2 hlt j hj he),
            writeBits_stride_at qb st jv hst n _ q.2 hlt]
    · -- the WRITTEN band
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (qz+1) 1 n q hq
      subst hqe
      refine ⟨by rw [hval]
                 exact stride_lt_dim (qz+1) 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show writeBits (strideWires (qz+1) 1 n)
          (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "z")))
            ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u")))
                       (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "v")))) % 2^n))
          _ q.1 = _
      rw [hval, valN_toN (hEu ((F+1) + (n+1))), valN_toN (hEv ((F+1) + (n+1))),
          valN_toN (hEZ ((F+1) + (n+1))),
          writeBits_stride_at (qz+1) 1 _ (by omega) n _ q.2 hlt,
          testBit_xorNN jz (andNN n ju jv) n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
          testBit_andNN ju jv n q.2 hlt, Nat.testBit_mod_two_pow, nat_land_eq, Nat.testBit_land]
      simp [hlt]
  · have hbasis : basisOf cxDefs ((F+1) + (n+1)) cc
        (.tensor (.tensor
            (.ketE (.var "u") (Band.strided Space.q (.var "qa")
              (.add (.var "qa") (.mul (.var "st") (.var "n"))) (.var "st")))
            (.ketE (.var "v") (Band.strided Space.q (.var "qb")
              (.add (.var "qb") (.mul (.var "st") (.var "n"))) (.var "st"))))
          (.ketE (.var "z") (Band.range Space.q (.add (.var "qz") (.lit 1))
            (.add (.add (.var "qz") (.var "n")) (.lit 1))))) (fun _ => false)
        = writeBits (strideWires (qz+1) 1 n) jz
            (writeBits (strideWires qb st n) jv
              (writeBits (strideWires qa st n) ju (fun _ => false))) := by
      simp only [basisOf, hwa, hwb, hwz, valN_toN (hEu ((F+1) + (n+1))),
                 valN_toN (hEv ((F+1) + (n+1))), valN_toN (hEZ ((F+1) + (n+1)))]
    rw [hbasis, valN_toN (hEu ((F+1) + (n+1))), valN_toN (hEv ((F+1) + (n+1))),
        valN_toN (hEZ ((F+1) + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => update g ((qz+1) + 1 * k)
        (xor (g ((qz+1) + 1 * k)) (g (qa + st * k) && g (qb + st * k))))
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1)))
              (pureOf dim g)
            = pureOf dim (update g ((qz+1) + 1 * k)
                (xor (g ((qz+1) + 1 * k)) (g (qa + st * k) && g (qb + st * k))))
        rw [show (qz+1) + 1 * k = qz + k + 1 from by omega]
        exact c_eval_ccx_basis dim (qa + st * k) (qb + st * k) (qz + k + 1)
          (stride_lt_dim qa st n k dim hst hk' hda)
          (stride_lt_dim qb st n k dim hst hk' hdb)
          (by have := stride_lt_dim (qz+1) 1 n k dim (by omega) hk'
                        (by omega : (qz+1) + 1 * n ≤ dim)
              omega)
          (hab k hk' k hk') (by have := haz k hk' k hk'; omega)
          (by have := hbz k hk' k hk'; omega) g) _]
    rw [ccxBand_fold_eq qa st qb st (qz+1) 1 n hst hst (by omega) hab haz' hbz'
          ju jv jz n (le_refl n)]

theorem qclaInitG_spec_is_about_the_parsed_call (F dim n qa qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1)
    (hbz : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1)
    (hda : qa + st * n ≤ dim) (hdb : qb + st * n ≤ dim) (hdz : qz + n + 1 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaInitG" [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st,
            GExpr.lit qz] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxInitGReq cxDefs ((F+1) + (n+1)) c dim C :=
  ⟨_, qclaInitG_lower dim n qa qb st qz G env venv,
     qclaInitG_correct F dim n qa qb st qz c hn hqa hqb hsv hqz hst hab haz hbz hda hdb hdz⟩

/-- ⚠⚠ ANTI-VACUITY.  THREE `∀/∀` disjointness hypotheses at once is exactly the shape that can be
quietly unsatisfiable.  Discharged at `qa = 0, qb = 1, st = 2, qz = 9`: the two control bands
INTERLEAVE on the even/odd wires below 6 and the target band sits at `10,11,12`. -/
theorem qclaInitG_is_satisfiable :
    ∃ C : BaseCom 16,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaInitG"
          [GExpr.lit 3, GExpr.lit 0, GExpr.lit 1, GExpr.lit 2, GExpr.lit 9]
          MapExpr.idM)).toBaseCom [] 16 [] 0 = some C
      ∧ specTriple cxInitGReq cxDefs ((0+1) + (3+1))
          (ctxOf cxInitGReq 16 [("n",3),("qa",0),("qb",1),("st",2),("qz",9)]) 16 C :=
  qclaInitG_spec_is_about_the_parsed_call 0 16 3 0 1 2 9 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega)
    (by intro i hi j hj; omega) (by intro i hi j hj; omega) (by intro i hi j hj; omega)
    (by omega) (by omega) (by omega) 0 [] []

/-! ## §9 `qclaMask` — the SECOND CCX row, on the same fold at different strides

    gadget qclaMask[…](n, qcat, qa, st, qm):
      for 0 ≤ k < n:
        CCX(qcat + k, qa + st*k, qm + st*k)

    spec qclaMask:
      ∀ cv < 2^n . ∀ u < 2^n . ∀ mv < 2^n .
        assumes {{ |cv⟩_q[qcat, qcat+n) ⊗ |u⟩_q[qa, qa+st*n : st) ⊗ |mv⟩_q[qm, qm+st*n : st) }}
        ensures {{ |cv⟩ ⊗ |u⟩ ⊗ |xorN(n, mv, andN(n, cv, u))⟩_q[qm, qm+st*n : st) }}

★ `ccxBand_fold_eq` at `(ps, qs, ts) = (1, st, st)` where `qclaInitG` used `(st, st, 1)`.  This
block is the one that writes its three disjointness `requires` out explicitly, which is why it is
the better witness that the fold's three hypotheses are the artifact's and not the proof's. -/

theorem qclaMask_lower (dim n qcat qa st qm F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaMask" [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st,
          GExpr.lit qm] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (Com.embedU (BaseUCom.CCX (qcat + k) (qa + st * k) (qm + st * k))))
                Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CCX (GExpr.lit (qcat + (0 + k))) (GExpr.lit (qa + st * (0 + k)))
            (GExpr.lit (qm + st * (0 + k)))) (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.CCX (0 + (qcat + (0 + k))) (0 + (qa + st * (0 + k)))
    (0 + (qm + st * (0 + k))))) = _
  simp only [Nat.zero_add]

/-- ★★★★★★ **`qclaMask` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaMask_correct (F dim n qcat qa st qm : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqm : c.lookupVar "qm" = ((qm : ℕ) : ℂ))
    (hst : 0 < st)
    (hca : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qa + st * j)
    (hcm : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qm + st * j)
    (ham : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qm + st * j)
    (hdc : qcat + n ≤ dim) (hda : qa + st * n ≤ dim) (hdm : qm + st * n ≤ dim) :
    specTriple cxMaskReq cxDefs ((F+1) + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CCX (qcat + k) (qa + st * k) (qm + st * k)))) Com.cskip) := by
  have hca' : ∀ i, i < n → ∀ j, j < n → qcat + 1 * i ≠ qa + st * j := by
    intro i hi j hj; have := hca i hi j hj; omega
  have hcm' : ∀ i, i < n → ∀ j, j < n → qcat + 1 * i ≠ qm + st * j := by
    intro i hi j hj; have := hcm i hi j hj; omega
  have hdc' : qcat + 1 * n ≤ dim := by omega
  refine specTriple_of_basis_relabel cxMaskReq cxDefs ((F+1) + (n+1)) c dim _ _ _
    (fun c' =>
      writeBits (strideWires qm st n)
        (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "mv")))
          ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "cv")))
                     (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u")))) % 2^n))
        (writeBits (strideWires qa st n)
          (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u")))
          (writeBits (strideWires qcat 1 n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "cv"))) (fun _ => false))))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs ((F+1) + (n+1))
    [("cv", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("u", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("mv", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro jc hjc ju hju jm hjm
  dsimp only
  set cc : Ctx := ((c.withVar "cv" ((jc : ℕ) : ℂ)).withVar "u" ((ju : ℕ) : ℂ)).withVar
    "mv" ((jm : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCC : cc.lookupVar "qcat" = ((qcat : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAA : cc.lookupVar "qa" = ((qa : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hSS : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hMM : cc.lookupVar "qm" = ((qm : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hcv : cc.lookupVar "cv" = ((jc : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have huu : cc.lookupVar "u" = ((ju : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hmv : cc.lookupVar "mv" = ((jm : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qcat") = ((qcat : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCC
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAA
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hSS
  have hEm : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qm") = ((qm : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hMM
  have hEcv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "cv") = ((jc : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hcv
  have hEu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ huu
  have hEmv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "mv") = ((jm : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hmv
  have hband : ∀ (bexp : SExpr) (bv : Nat), (∀ f, SExpr.evalF cxDefs f cc bexp = ((bv : ℕ) : ℂ)) →
      Band.wires cxDefs ((F+1) + (n+1)) cc
        (Band.strided Space.q bexp (.add bexp (.mul (.var "st") (.var "n"))) (.var "st"))
        = strideWires bv st n := by
    intro bexp bv hb
    rw [wires_strided_q cxDefs ((F+1) + (n+1)) cc _ _ _ bv (bv + st * n) st (hb _)
          (valN_add _ _ _ _ _ bv (st * n) (hb _)
            (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _) hst,
        show bv + st * n - bv + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  have hwa := hband (SExpr.var "qa") qa hEa
  have hwm := hband (SExpr.var "qm") qm hEm
  have hwc : Band.wires cxDefs ((F+1) + (n+1)) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))
      = strideWires qcat 1 n := by
    rw [wires_range_q cxDefs ((F+1) + (n+1)) cc _ _ qcat (qcat + n) (hEc _)
          (valN_add _ _ _ _ _ qcat n (hEc _) (hEn _)),
        show qcat + n - qcat = n by omega]
  have handN : SExpr.evalF cxDefs ((F+1) + n) cc
      (SExpr.app "andN" [.var "n", .var "cv", .var "u"]) = ((andNN n jc ju : Nat) : ℂ) := by
    rw [show (F+1) + n = F + (n+1) from by omega]
    exact andN_value_at cxDefs cx_andN_lookup cx_bit_lookup jc ju n F cc _ _ _
      (hEn _) (hEcv _) (hEu _)
  have hxorN : toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "mv",
        SExpr.app "andN" [.var "n", .var "cv", .var "u"]])) = xorNN n jm (andNN n jc ju) :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup jm (andNN n jc ju) n (F+1) cc
      _ _ _ (hEn _) (hEmv _) handN)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwm, hwc, hxorN, valN_toN (hEcv ((F+1) + (n+1))),
               valN_toN (hEu ((F+1) + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · -- the CONTROL band `cv`, read through BOTH later writes
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qcat 1 n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qcat 1 n q.2 dim (by omega) hlt hdc', ?_⟩
        show writeBits (strideWires qm st n) _ (writeBits (strideWires qa st n) _
            (writeBits (strideWires qcat 1 n)
              (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "cv"))) (fun _ => false)))
            q.1 = _
        rw [hval, valN_toN (hEcv ((F+1) + (n+1))),
            writeBits_stride_off qm st _ n _ (qcat + 1 * q.2)
              (fun j hj he => hcm' q.2 hlt j hj he),
            writeBits_stride_off qa st _ n _ (qcat + 1 * q.2)
              (fun j hj he => hca' q.2 hlt j hj he),
            writeBits_stride_at qcat 1 jc (by omega) n _ q.2 hlt]
      · -- the CONTROL band `u`
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qa st n q.2 dim hst hlt hda, ?_⟩
        show writeBits (strideWires qm st n) _ (writeBits (strideWires qa st n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u"))) _) q.1 = _
        rw [hval, valN_toN (hEu ((F+1) + (n+1))),
            writeBits_stride_off qm st _ n _ (qa + st * q.2)
              (fun j hj he => ham q.2 hlt j hj he),
            writeBits_stride_at qa st ju hst n _ q.2 hlt]
    · -- the WRITTEN band
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qm st n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qm st n q.2 dim hst hlt hdm, ?_⟩
      show writeBits (strideWires qm st n)
          (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "mv")))
            ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "cv")))
                       (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u")))) % 2^n))
          _ q.1 = _
      rw [hval, valN_toN (hEcv ((F+1) + (n+1))), valN_toN (hEu ((F+1) + (n+1))),
          valN_toN (hEmv ((F+1) + (n+1))),
          writeBits_stride_at qm st _ hst n _ q.2 hlt,
          testBit_xorNN jm (andNN n jc ju) n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
          testBit_andNN jc ju n q.2 hlt, Nat.testBit_mod_two_pow, nat_land_eq, Nat.testBit_land]
      simp [hlt]
  · have hbasis : basisOf cxDefs ((F+1) + (n+1)) cc
        (.tensor (.tensor
            (.ketE (.var "cv") (Band.range Space.q (.var "qcat")
              (.add (.var "qcat") (.var "n"))))
            (.ketE (.var "u") (Band.strided Space.q (.var "qa")
              (.add (.var "qa") (.mul (.var "st") (.var "n"))) (.var "st"))))
          (.ketE (.var "mv") (Band.strided Space.q (.var "qm")
            (.add (.var "qm") (.mul (.var "st") (.var "n"))) (.var "st")))) (fun _ => false)
        = writeBits (strideWires qm st n) jm
            (writeBits (strideWires qa st n) ju
              (writeBits (strideWires qcat 1 n) jc (fun _ => false))) := by
      simp only [basisOf, hwa, hwm, hwc, valN_toN (hEcv ((F+1) + (n+1))),
                 valN_toN (hEu ((F+1) + (n+1))), valN_toN (hEmv ((F+1) + (n+1)))]
    rw [hbasis, valN_toN (hEcv ((F+1) + (n+1))), valN_toN (hEu ((F+1) + (n+1))),
        valN_toN (hEmv ((F+1) + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => update g (qm + st * k)
        (xor (g (qm + st * k)) (g (qcat + 1 * k) && g (qa + st * k))))
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (Com.embedU (BaseUCom.CCX (qcat + k) (qa + st * k) (qm + st * k)))
              (pureOf dim g)
            = pureOf dim (update g (qm + st * k)
                (xor (g (qm + st * k)) (g (qcat + 1 * k) && g (qa + st * k))))
        rw [show qcat + 1 * k = qcat + k from by omega]
        exact c_eval_ccx_basis dim (qcat + k) (qa + st * k) (qm + st * k)
          (by have := stride_lt_dim qcat 1 n k dim (by omega) hk' hdc'; omega)
          (stride_lt_dim qa st n k dim hst hk' hda)
          (stride_lt_dim qm st n k dim hst hk' hdm)
          (by have := hca k hk' k hk'; omega) (by have := hcm k hk' k hk'; omega)
          (ham k hk' k hk') g) _]
    rw [ccxBand_fold_eq qcat 1 qa st qm st n (by omega) hst hst hca' hcm' ham
          jc ju jm n (le_refl n)]

theorem qclaMask_spec_is_about_the_parsed_call (F dim n qcat qa st qm : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqm : c.lookupVar "qm" = ((qm : ℕ) : ℂ)) (hst : 0 < st)
    (hca : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qa + st * j)
    (hcm : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qm + st * j)
    (ham : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qm + st * j)
    (hdc : qcat + n ≤ dim) (hda : qa + st * n ≤ dim) (hdm : qm + st * n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaMask" [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st,
            GExpr.lit qm] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxMaskReq cxDefs ((F+1) + (n+1)) c dim C :=
  ⟨_, qclaMask_lower dim n qcat qa st qm G env venv,
     qclaMask_correct F dim n qcat qa st qm c hn hqc hqa hsv hqm hst hca hcm ham hdc hda hdm⟩

/-- ⚠⚠ ANTI-VACUITY at `qcat = 0, qa = 3, qm = 4, st = 2` — the control band is contiguous at
`0,1,2` and the two strided bands interleave at `3,5,7` and `4,6,8`, so all THREE disjointness
`requires` are met by genuinely overlapping-in-range but wire-disjoint layouts. -/
theorem qclaMask_is_satisfiable :
    ∃ C : BaseCom 16,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaMask"
          [GExpr.lit 3, GExpr.lit 0, GExpr.lit 3, GExpr.lit 2, GExpr.lit 4]
          MapExpr.idM)).toBaseCom [] 16 [] 0 = some C
      ∧ specTriple cxMaskReq cxDefs ((0+1) + (3+1))
          (ctxOf cxMaskReq 16 [("n",3),("qcat",0),("qa",3),("st",2),("qm",4)]) 16 C :=
  qclaMask_spec_is_about_the_parsed_call 0 16 3 0 3 2 4 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega)
    (by intro i hi j hj; interval_cases i <;> interval_cases j <;> omega)
    (by intro i hi j hj; interval_cases i <;> interval_cases j <;> omega)
    (by intro i hi j hj; interval_cases i <;> interval_cases j <;> omega)
    (by omega) (by omega) (by omega) 0 [] []

/-! ## §10 `qclaFanout` — A **BINARY TREE**, AND THE FIRST ROW WHOSE CELL READS A CELL

    gadget qclaFanout[q: max(qc + 1, qcat + n)](n, qc, qcat):
      CX(qc, qcat)
      for 1 ≤ k < n:
        CX(qcat + (k - 1)//2, qcat + k)

    spec qclaFanout:
      ∀ d < 2 .
        requires  0 < n ∧ (∀ i < n . qc ≠ qcat + i) ∧ qc < dim ∧ qcat + n ≤ dim
        assumes   {{ |d⟩_q[qc] ⊗ |0⟩_q[qcat, qcat + n) }}
        ensures   {{ |d⟩_q[qc] ⊗ |d*(2^n - 1)⟩_q[qcat, qcat + n) }}

★★ EVERY EARLIER ROW'S CELL READ WIRES THE LOOP NEVER WRITES — a source band, a control, a
constant.  **This one reads a wire an EARLIER TRIP WROTE**: trip `k` copies cell `k/2` into cell
`k+1`, and `k/2 ≤ k`, so the source is inside the already-filled prefix.  The invariant is
therefore a PREFIX property, not a per-cell one:

    after `m` trips, cells `0 … m` hold `d` and cells `m+1 … n-1` hold `0`

which as a band value is `if d then 2^(m+1) - 1 else 0`.  At `m = n-1` that is `d*(2^n - 1)`, the
`.prog`'s own `ensures`.

⚠ THE LOOP STARTS AT `1`, so `elab_forRange` binds `lo + k = 1 + k` and the trip count is `n - 1`.
Cell `k` is therefore `CX(qcat + k/2, qcat + 1 + k)` — measured off the elaborator at `n = 4`
(`CX(1,2)`, `CX(1,3)`, `CX(2,4)` at `qcat = 1`), not read off the surface syntax.

★ THE `assumes` BAND IS A `ketConst`, NOT A `ketE` — `|0⟩` parses to `Writer.ketConst false`.  Rail
§11b's `basisOf_tensor_ketConst_of_agrees` peels it: the control write is already `false` on every
band wire (that IS the disjointness `requires`), so the clean band contributes nothing to the
`assumes` assignment. -/

/-- ★★★★★ **THE TREE INVARIANT.**  `m` trips fill the prefix `0 … m`.

⚠ `m + 1 ≤ n` is load-bearing at BOTH ends: trip `M` writes cell `M+1` (needs `M+1 < n`) and reads
cell `M/2` (needs `M/2 < n`), and only the bound gives both. -/
theorem fanout_fold_eq (a n : Nat) (d : Bool) (B : BasisFn) :
    ∀ m, m + 1 ≤ n →
      (List.range m).foldl
          (fun g k => update g (a + 1 * (k+1))
            (xor (g (a + 1 * (k+1))) (g (a + 1 * (k/2)))))
          (writeBits (strideWires a 1 n) (if d then 1 else 0) B)
        = writeBits (strideWires a 1 n) (if d then 2^(m+1) - 1 else 0) B := by
  intro m
  induction m with
  | zero => intro _; norm_num
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have htgt : M + 1 < n := by omega
      have hsrc : M / 2 < n := by omega
      -- the SOURCE cell is inside the filled prefix, the TARGET is the first one outside it.
      have hS : writeBits (strideWires a 1 n) (if d then 2^(M+1) - 1 else 0) B (a + 1 * (M/2))
          = d := by
        rw [writeBits_stride_at a 1 _ (by omega) n B (M/2) hsrc]
        cases d <;> simp [Nat.testBit_two_pow_sub_one] <;> omega
      have hT : writeBits (strideWires a 1 n) (if d then 2^(M+1) - 1 else 0) B (a + 1 * (M+1))
          = false := by
        rw [writeBits_stride_at a 1 _ (by omega) n B (M+1) htgt]
        cases d <;> simp [Nat.testBit_two_pow_sub_one]
      rw [hS, hT, Bool.false_xor]
      funext x
      by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
      · obtain ⟨i, hi, rfl⟩ := hx
        rw [writeBits_stride_at a 1 _ (by omega) n B i hi]
        by_cases hiM : i = M + 1
        · rw [hiM, update_eq]
          cases d <;> simp [Nat.testBit_two_pow_sub_one]
        · have hne : a + 1 * i ≠ a + 1 * (M+1) := by omega
          rw [update_neq _ _ _ _ hne, writeBits_stride_at a 1 _ (by omega) n B i hi]
          cases d <;> simp only [if_pos, if_neg, Nat.testBit_two_pow_sub_one, Bool.false_eq_true]
          · simp
          · simp only [decide_eq_decide]; omega
      · simp only [not_exists, not_and] at hx
        rw [update_neq _ _ _ _ (fun he => absurd he (hx (M+1) htgt)),
            writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi)),
            writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi))]

/-- ★ …and the SEED: the leading `CX(qc, qcat)` puts `d` into cell `0` and nothing else. -/
theorem fanout_seed (a n qc : Nat) (d : Bool) (hn : 0 < n)
    (hqc : ∀ i, i < n → qc ≠ a + 1 * i) :
    update (update (fun _ => false) qc d) a
        (xor ((update (fun _ => false) qc d) a) ((update (fun _ => false) qc d) qc))
      = writeBits (strideWires a 1 n) (if d then 1 else 0)
          (update (fun _ => false) qc d) := by
  have hqa : qc ≠ a := by have := hqc 0 hn; omega
  have hval : xor ((update (fun _ => false) qc d) a) ((update (fun _ => false) qc d) qc) = d := by
    simp [update, Ne.symm hqa]
  rw [hval]
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [writeBits_stride_at a 1 _ (by omega) n _ i hi]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.mul_zero, Nat.add_zero, update_eq]
      cases d <;> simp
    · have hne : ¬ (a + 1 * i = a) := by omega
      have hne2 : ¬ (a + 1 * i = qc) := fun he => (hqc i hi) he.symm
      simp only [update, if_neg hne, if_neg hne2]
      -- ⚠ `Nat.testBit 1 i` at `i ≠ 0`: read `1` as `2^0` and use `Nat.testBit_two_pow`.
      have h1 : Nat.testBit 1 i = false := by
        rw [show (1:Nat) = 2^0 from rfl, Nat.testBit_two_pow]
        simp only [decide_eq_false_iff_not]
        omega
      cases d <;> simp [h1]
  · simp only [not_exists, not_and] at hx
    have hne : ¬ (x = a) := fun he => absurd he (by simpa using hx 0 hn)
    rw [writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi))]
    simp only [update, if_neg hne]

/-! ### §10a THE CIRCUIT — a `seq` of a LEAF and a LOOP

⚠ FUEL `F+4`: `.call` (1) + `.seq` (1) + `elab_forRange` (1) + the leaf (1).  The leading `CX` is
elaborated at the same level as the loop, so it has fuel to spare; the LOOP's cell is what sets
the bound. -/

theorem qclaFanout_lower (dim n qc qcat F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "qclaFanout" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT qc qcat))
                ((List.range (n-1)).foldl
                  (fun acc k => Com.useq acc
                    (Com.embedU (BaseUCom.CNOT (qcat + k/2) (qcat + (1 + k)))))
                  Com.cskip)) := by
  have hleaf : (Circ.X (GExpr.lit 0)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X (0 + 0))) := rfl
  show ((Circ.seq (Circ.CX (GExpr.lit qc) (GExpr.lit qcat))
          (FormalRV.QParam.unrollAsc
            (fun k => Circ.CX (GExpr.lit (qcat + (1 + k - 1) / 2))
              (GExpr.lit (qcat + (1 + k)))) (n - 1)))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ ?_ ?_
  · show some (Com.embedU (BaseUCom.CNOT (0 + qc) (0 + qcat))) = _
    simp only [Nat.zero_add]
  · refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ (n-1)
    intro k
    show some (Com.embedU (BaseUCom.CNOT (0 + (qcat + (1 + k - 1) / 2))
      (0 + (qcat + (1 + k))))) = _
    simp only [Nat.zero_add, show 1 + k - 1 = k from by omega]

/-! ### §10b THE ROW -/

/-- ★★★★★★ **`qclaFanout` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaFanout_correct (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim) :
    specTriple cxFanoutReq cxDefs (F + 1) c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT qc qcat))
        ((List.range (n-1)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.CNOT (qcat + k/2) (qcat + (1 + k))))) Com.cskip)) := by
  have hsep' : ∀ i, i < n → qc ≠ qcat + 1 * i := by intro i hi; have := hsep i hi; omega
  refine specTriple_of_basis_relabel cxFanoutReq cxDefs (F + 1) c dim _ _ _
    (fun c' => writeBits (strideWires qcat 1 n)
      (if Nat.testBit (toN (SExpr.evalF cxDefs (F+1) c' (SExpr.var "d"))) 0
       then 2^n - 1 else 0)
      (update (fun _ => false) qc
        (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) c' (SExpr.var "d"))) 0)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F+1) [("d", some (SExpr.lit 2))] c _
  intro jd hjd
  rw [cc_bound] at hjd
  dsimp only
  set cc : Ctx := c.withVar "d" ((jd : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCC : cc.lookupVar "qc" = ((qc : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hTT : cc.lookupVar "qcat" = ((qcat : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hDD : cc.lookupVar "d" = ((jd : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qc") = ((qc : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCC
  have hEt : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qcat") = ((qcat : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hTT
  have hEd : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "d") = ((jd : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hDD
  have hwt : Band.wires cxDefs (F+1) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))
      = strideWires qcat 1 n := by
    rw [wires_range_q cxDefs (F+1) cc _ _ qcat (qcat + n) (hEt _)
          (valN_add _ _ _ _ _ qcat n (hEt _) (hEn _)),
        show qcat + n - qcat = n by omega]
  have hwc : Band.wires cxDefs (F+1) cc (Band.one Space.q (.var "qc")) = [qc] :=
    wires_one_q cxDefs (F+1) cc (SExpr.var "qc") qc (hEc _)
  have hEns : toN (SExpr.evalF cxDefs (F+1) cc
      (SExpr.mul (.var "d") (SExpr.sub (SExpr.pow (SExpr.lit 2) (.var "n")) (SExpr.lit 1))))
        = jd * (2^n - 1) :=
    valN_toN (valN_mul _ _ _ _ _ _ _ (hEd _)
      (valN_sub _ _ _ _ _ (2^n) 1 (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hEn _))
        (valN_lit _ _ _ _) Nat.one_le_two_pow))
  -- ★ THE MASK IDENTITY: at `d < 2` the `.prog`'s `d*(2^n-1)` IS "all ones, or nothing".
  have hmask : ∀ j, (if Nat.testBit jd 0 then 2^n - 1 else 0).testBit j
      = (jd * (2^n - 1)).testBit j := by
    intro j; interval_cases jd <;> simp
  -- ★ the `assumes` assignment: Rail §11b peels the clean `ketConst` band.
  have hinner : basisOf cxDefs (F+1) cc (.ketE (.var "d") (Band.one Space.q (.var "qc")))
      (fun _ => false) = update (fun _ => false) qc (Nat.testBit jd 0) := by
    simp only [basisOf, hwc, valN_toN (hEd (F+1)), writeBits_one]
  have hagree : ∀ w ∈ Band.wires cxDefs (F+1) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n"))),
      basisOf cxDefs (F+1) cc (.ketE (.var "d") (Band.one Space.q (.var "qc")))
        (fun _ => false) w = false := by
    intro w hw
    rw [hwt] at hw
    simp only [strideWires, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, he⟩ := hw
    have hne : ¬ (w = qc) := by rw [← he]; exact fun hh => (hsep' i hi) hh.symm
    rw [hinner]
    simp only [update, if_neg hne]
  have hbasis : basisOf cxDefs (F+1) cc
      (.tensor (.ketE (.var "d") (Band.one Space.q (.var "qc")))
               (.ketConst false (Band.range Space.q (.var "qcat")
                  (.add (.var "qcat") (.var "n"))))) (fun _ => false)
      = update (fun _ => false) qc (Nat.testBit jd 0) :=
    (basisOf_tensor_ketConst_of_agrees cxDefs (F+1) cc _ false _ _ hagree).trans hinner
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwc, hwt, hEns, valN_toN (hEd (F+1)), List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [List.zipIdx, List.map_cons, List.map_nil, List.mem_cons,
                 List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hcd, ?_⟩
      show writeBits (strideWires qcat 1 n) _ (update (fun _ => false) qc
          (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) cc (SExpr.var "d"))) 0)) qc = _
      rw [valN_toN (hEd (F+1)),
          writeBits_stride_off qcat 1 _ n _ qc (fun i hi he => hsep' i hi he), update_eq]
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qcat 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qcat 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show writeBits (strideWires qcat 1 n)
          (if Nat.testBit (toN (SExpr.evalF cxDefs (F+1) cc (SExpr.var "d"))) 0
           then 2^n - 1 else 0) _ q.1 = _
      rw [hval, valN_toN (hEd (F+1)),
          writeBits_stride_at qcat 1 _ (by omega) n _ q.2 hlt, hmask q.2]
  · -- ⚠ the ACT still names `toN (evalF … "d")`; normalise it to `jd` before anything matches.
    rw [hbasis, valN_toN (hEd (F+1))]
    -- ★ SEED then TREE INVARIANT, as an ASSIGNMENT identity FIRST.  ⚠ `congr 1` on a
    --   `pureOf dim _ = pureOf dim _` digs into `f_to_vec`'s argument and leaves an `e_f` goal;
    --   rewriting the argument BEFORE the composition rule avoids that entirely.
    have hfinal :
        (List.range (n-1)).foldl
            (fun h k => update h (qcat + 1 * (k+1))
              (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2)))))
            (update (update (fun _ => false) qc (Nat.testBit jd 0)) qcat
              (xor ((update (fun _ => false) qc (Nat.testBit jd 0)) qcat)
                   ((update (fun _ => false) qc (Nat.testBit jd 0)) qc)))
          = writeBits (strideWires qcat 1 n)
              (if Nat.testBit jd 0 then 2^n - 1 else 0)
              (update (fun _ => false) qc (Nat.testBit jd 0)) := by
      rw [fanout_seed qcat n qc (Nat.testBit jd 0) hn0 hsep',
          fanout_fold_eq qcat n (Nat.testBit jd 0) _ (n-1) (by omega),
          show n - 1 + 1 = n from by omega]
    rw [← hfinal]
    exact c_eval_useq_basis _ _
      (fun g => update g qcat (xor (g qcat) (g qc)))
      (fun g => (List.range (n-1)).foldl
        (fun h k => update h (qcat + 1 * (k+1))
          (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2))))) g)
      (fun g => c_eval_cx_basis dim qc qcat hcd (by omega) (by have := hsep 0 hn0; omega) g)
      (fun g => c_eval_loop_basis _
        (fun k h => update h (qcat + 1 * (k+1))
          (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2)))))
        (List.range (n-1))
        (fun k hk h => by
          have hk' := List.mem_range.mp hk
          show c_eval (Com.embedU (BaseUCom.CNOT (qcat + k/2) (qcat + (1 + k)))) (pureOf dim h)
              = pureOf dim (update h (qcat + 1 * (k+1))
                  (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2)))))
          rw [show qcat + 1 * (k+1) = qcat + (1 + k) from by omega,
              show qcat + 1 * (k/2) = qcat + k/2 from by omega]
          exact c_eval_cx_basis dim (qcat + k/2) (qcat + (1 + k)) (by omega) (by omega)
            (by omega) h) g) _

theorem qclaFanout_spec_is_about_the_parsed_call (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+4) env
          (Circ.call "qclaFanout" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxFanoutReq cxDefs (F + 1) c dim C :=
  ⟨_, qclaFanout_lower dim n qc qcat G env venv,
     qclaFanout_correct F dim n qc qcat c hn hqc hqt hn0 hsep hcd hdim⟩

/-- ⚠⚠ ANTI-VACUITY at `n = 4`, the smallest width where the tree is genuinely a TREE: cell 3 is
copied from cell 1, which was itself written by an earlier trip rather than by the seed.  At
`n ≤ 3` every source is cell 0 or 1 and the prefix invariant would never be exercised. -/
theorem qclaFanout_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 4 [] (Circ.call "qclaFanout"
          [GExpr.lit 4, GExpr.lit 0, GExpr.lit 1] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple cxFanoutReq cxDefs (0 + 1)
          (ctxOf cxFanoutReq 8 [("n",4),("qc",0),("qcat",1)]) 8 C :=
  qclaFanout_spec_is_about_the_parsed_call 0 8 4 0 1 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) (by intro i hi; omega)
    (by omega) (by omega) 0 [] []

/-! ## §11 `qclaFanoutInv` — THE SAME TREE, RUN BACKWARDS

    gadget qclaFanoutInv[q: max(qc + 1, qcat + n)](n, qc, qcat):
      for n > k ≥ 0:
        if k ≠ 0:
          CX(qcat + (k - 1)//2, qcat + k)
      CX(qc, qcat)

    spec qclaFanoutInv:
      ∀ d < 2 .
        assumes {{ |d⟩_q[qc] ⊗ |d*(2^n - 1)⟩_q[qcat, qcat + n) }}
        ensures {{ |d⟩_q[qc] ⊗ |0⟩_q[qcat, qcat + n) }}

★★ THIS IS THE ROW THAT NEEDED RAIL §10b.  It is a `for hi > k ≥ lo` — a DESCENDING loop — and the
only descending lowering in the tree concluded at `gateCom dim (downGate …)`, usable only by a row
TRANSPLANTING from an existing `Gate` tree.  This one has no `Gate` twin, so the plain-`Com`
`toBaseCom_unrollDown` / `c_eval_forRangeDown_basis` had to exist first.

⚠ THE CELL INDEX IS `k` ITSELF, not `lo + k`: `elab_forRangeDown` binds the variable directly.
Measured at `n = 4` (`CX(2,4)`, `CX(1,3)`, `CX(1,2)`, `skip`) — the `k = 0` trip is a genuine
`Circ.skip`, which is what makes cell 0 survive the loop for the trailing `CX(qc, qcat)` to clear.

★ THE INVARIANT RUNS THE OTHER WAY from §10's: trip `k` reads cell `(k-1)/2 < k`, which the
descending order has NOT yet cleared, and clears cell `k`. So after the trips `n-1 … m+1` the band
holds `if d then 2^(m+1) - 1 else 0` — the same family of values as the forward row, traversed in
the opposite direction. -/

/-- ★★★★★ the descending tree invariant.  ⚠ Stated at `m+1` rather than `m` because the `k = 0`
trip is the identity: at `m = 0` the list is `[0]` and the fold must be a NO-OP, which a statement
starting from `2^m - 1` could not express uniformly. -/
theorem fanoutInv_fold_eq (a n : Nat) (d : Bool) (B : BasisFn) :
    ∀ m, m + 1 ≤ n →
      ((List.range (m+1)).reverse).foldl
          (fun g k => if k ≠ 0
                      then update g (a + 1 * k)
                        (xor (g (a + 1 * k)) (g (a + 1 * ((k-1)/2))))
                      else g)
          (writeBits (strideWires a 1 n) (if d then 2^(m+1) - 1 else 0) B)
        = writeBits (strideWires a 1 n) (if d then 1 else 0) B := by
  intro m
  induction m with
  | zero => intro _; norm_num
  | succ M ih =>
      intro hM
      rw [show List.range (M+1+1) = List.range (M+1) ++ [M+1] from List.range_succ,
          List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
                 List.foldl_cons]
      have hne0 : (M+1) ≠ 0 := by omega
      rw [if_pos hne0]
      have htgt : M + 1 < n := by omega
      have hsrc : (M+1-1)/2 < n := by omega
      have hS : writeBits (strideWires a 1 n) (if d then 2^(M+1+1) - 1 else 0) B
            (a + 1 * ((M+1-1)/2)) = d := by
        rw [writeBits_stride_at a 1 _ (by omega) n B _ hsrc]
        cases d <;> simp [Nat.testBit_two_pow_sub_one] <;> omega
      have hT : writeBits (strideWires a 1 n) (if d then 2^(M+1+1) - 1 else 0) B (a + 1 * (M+1))
          = d := by
        rw [writeBits_stride_at a 1 _ (by omega) n B (M+1) htgt]
        cases d <;> simp [Nat.testBit_two_pow_sub_one] <;> omega
      rw [hS, hT, Bool.xor_self]
      -- one cleared cell turns `2^(M+2)-1` into `2^(M+1)-1`; then the IH finishes descending.
      rw [show update (writeBits (strideWires a 1 n) (if d then 2^(M+1+1) - 1 else 0) B)
              (a + 1 * (M+1)) false
            = writeBits (strideWires a 1 n) (if d then 2^(M+1) - 1 else 0) B from by
            funext x
            by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
            · obtain ⟨i, hi, rfl⟩ := hx
              rw [writeBits_stride_at a 1 _ (by omega) n B i hi]
              by_cases hiM : i = M + 1
              · rw [hiM, update_eq]
                cases d <;> simp [Nat.testBit_two_pow_sub_one]
              · have hnex : a + 1 * i ≠ a + 1 * (M+1) := by omega
                rw [update_neq _ _ _ _ hnex, writeBits_stride_at a 1 _ (by omega) n B i hi]
                cases d
                · simp
                · simp only [if_pos, Nat.testBit_two_pow_sub_one, decide_eq_decide]
                  omega
            · simp only [not_exists, not_and] at hx
              rw [update_neq _ _ _ _ (fun he => absurd he (hx (M+1) htgt)),
                  writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi)),
                  writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi))]]
      exact ih (by omega)

/-- ★ …and the trailing `CX(qc, qcat)` clears the last cell, returning the band to the state the
control write alone describes.  ⚠ `B` is `update (fun _ => false) qc d`, which is already `false`
on every band wire — so the result is `B` itself and no third value is needed. -/
theorem fanoutInv_final (a n qc : Nat) (d : Bool) (hn : 0 < n)
    (hqc : ∀ i, i < n → qc ≠ a + 1 * i) :
    update (writeBits (strideWires a 1 n) (if d then 1 else 0)
        (update (fun _ => false) qc d)) a
      (xor (writeBits (strideWires a 1 n) (if d then 1 else 0)
              (update (fun _ => false) qc d) a)
           (writeBits (strideWires a 1 n) (if d then 1 else 0)
              (update (fun _ => false) qc d) qc))
      = update (fun _ => false) qc d := by
  have hqa : qc ≠ a := by have := hqc 0 hn; omega
  have hc : writeBits (strideWires a 1 n) (if d then 1 else 0)
      (update (fun _ => false) qc d) qc = d := by
    rw [writeBits_stride_off a 1 _ n _ qc (fun i hi he => hqc i hi he), update_eq]
  have ha : writeBits (strideWires a 1 n) (if d then 1 else 0)
      (update (fun _ => false) qc d) a = d := by
    -- ⚠ do NOT `rw` `a = a + 1*0`: it fires inside `strideWires a 1 n` too and the pattern
    --   for `writeBits_stride_at` then no longer matches.  Normalise the LEMMA, not the goal.
    have hstep := writeBits_stride_at a 1 (if d then 1 else 0) (by omega) n
      (update (fun _ => false) qc d) 0 hn
    rw [show a + 1 * 0 = a from by omega] at hstep
    rw [hstep]
    cases d <;> simp
  rw [ha, hc, Bool.xor_self]
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
  · obtain ⟨i, hi, rfl⟩ := hx
    have hne2 : ¬ (a + 1 * i = qc) := fun he => (hqc i hi) he.symm
    by_cases hi0 : i = 0
    · subst hi0
      rw [show a + 1 * 0 = a from by omega, update_eq]
      simp only [update, if_neg (show ¬ (a = qc) from fun he => hqa he.symm)]
    · have hnex : ¬ (a + 1 * i = a) := by omega
      rw [update_neq _ _ _ _ hnex, writeBits_stride_at a 1 _ (by omega) n _ i hi]
      have h1 : Nat.testBit 1 i = false := by
        rw [show (1:Nat) = 2^0 from rfl, Nat.testBit_two_pow]
        simp only [decide_eq_false_iff_not]
        omega
      simp only [update, if_neg hne2]
      cases d <;> simp [h1]
  · simp only [not_exists, not_and] at hx
    have hnex : ¬ (x = a) := fun he => absurd he (by simpa using hx 0 hn)
    rw [update_neq _ _ _ _ hnex,
        writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi))]

/-! ### §11a THE CIRCUIT — ⚠ FUEL `F+5`: call, seq, forRangeDown, ite, leaf -/

theorem qclaFanoutInv_lower (dim n qc qcat F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+5) env
        (Circ.call "qclaFanoutInv" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq
                (((List.range n).reverse).foldl
                  (fun acc k => Com.useq acc
                    (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
                     else Com.cskip))
                  Com.cskip)
                (Com.embedU (BaseUCom.CNOT qc qcat))) := by
  show ((Circ.seq
          (FormalRV.QParam.unrollDown
            (fun k => elabAt cxGadgets [] (F+2) (("k", k) :: env)
              (Circ.ite (GPred.nonzero (GExpr.var "k"))
                (Circ.CX (GExpr.add (GExpr.lit qcat)
                    (GExpr.div (GExpr.sub (GExpr.var "k") (GExpr.lit 1)) (GExpr.lit 2)))
                  (GExpr.add (GExpr.lit qcat) (GExpr.var "k")))
                Circ.skip)) n)
          (Circ.CX (GExpr.lit qc) (GExpr.lit qcat)))).toBaseCom [] dim venv 0 = _
  have hcell : ∀ k, (elabAt cxGadgets [] (F+2) (("k", k) :: env)
        (Circ.ite (GPred.nonzero (GExpr.var "k"))
          (Circ.CX (GExpr.add (GExpr.lit qcat)
              (GExpr.div (GExpr.sub (GExpr.var "k") (GExpr.lit 1)) (GExpr.lit 2)))
            (GExpr.add (GExpr.lit qcat) (GExpr.var "k")))
          Circ.skip)).toBaseCom [] dim venv 0
      = some (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
              else Com.cskip) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [if_neg (show ¬ ((0:Nat) ≠ 0) from by simp)]
      have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", 0) :: env) [] = false := by
        simp [GPred.eval, GExpr.eval]
      rw [FormalRV.QParam.elab_ite, hp]
      rfl
    · rw [if_pos hk]
      have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", k) :: env) [] = true := by
        simp [GPred.eval, GExpr.eval, hk]
      rw [FormalRV.QParam.elab_ite, hp]
      show some (Com.embedU (BaseUCom.CNOT (0 + (qcat + (k-1)/2)) (0 + (qcat + k)))) = _
      simp only [Nat.zero_add]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (toBaseCom_unrollDown [] venv 0 _ _ hcell n) ?_
  show some (Com.embedU (BaseUCom.CNOT (0 + qc) (0 + qcat))) = _
  simp only [Nat.zero_add]

/-! ### §11b THE ROW -/

/-- ★★★★★★ **`qclaFanoutInv` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaFanoutInv_correct (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim) :
    specTriple cxFanoutInvReq cxDefs (F + 1) c dim
      (Com.useq
        (((List.range n).reverse).foldl
          (fun acc k => Com.useq acc
            (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
             else Com.cskip)) Com.cskip)
        (Com.embedU (BaseUCom.CNOT qc qcat))) := by
  have hsep' : ∀ i, i < n → qc ≠ qcat + 1 * i := by intro i hi; have := hsep i hi; omega
  refine specTriple_of_basis_relabel cxFanoutInvReq cxDefs (F + 1) c dim _ _ _
    (fun c' => update (fun _ => false) qc
      (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) c' (SExpr.var "d"))) 0))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F+1) [("d", some (SExpr.lit 2))] c _
  intro jd hjd
  rw [cc_bound] at hjd
  dsimp only
  set cc : Ctx := c.withVar "d" ((jd : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCC : cc.lookupVar "qc" = ((qc : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hTT : cc.lookupVar "qcat" = ((qcat : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hDD : cc.lookupVar "d" = ((jd : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qc") = ((qc : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCC
  have hEt : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qcat") = ((qcat : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hTT
  have hEd : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "d") = ((jd : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hDD
  have hwt : Band.wires cxDefs (F+1) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))
      = strideWires qcat 1 n := by
    rw [wires_range_q cxDefs (F+1) cc _ _ qcat (qcat + n) (hEt _)
          (valN_add _ _ _ _ _ qcat n (hEt _) (hEn _)),
        show qcat + n - qcat = n by omega]
  have hwc : Band.wires cxDefs (F+1) cc (Band.one Space.q (.var "qc")) = [qc] :=
    wires_one_q cxDefs (F+1) cc (SExpr.var "qc") qc (hEc _)
  have hAss : toN (SExpr.evalF cxDefs (F+1) cc
      (SExpr.mul (.var "d") (SExpr.sub (SExpr.pow (SExpr.lit 2) (.var "n")) (SExpr.lit 1))))
        = jd * (2^n - 1) :=
    valN_toN (valN_mul _ _ _ _ _ _ _ (hEd _)
      (valN_sub _ _ _ _ _ (2^n) 1 (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hEn _))
        (valN_lit _ _ _ _) Nat.one_le_two_pow))
  have hmask : jd * (2^n - 1) = (if Nat.testBit jd 0 then 2^n - 1 else 0) := by
    interval_cases jd <;> simp
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwc, hwt, valN_toN (hEd (F+1)), List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [List.zipIdx, List.map_cons, List.map_nil, List.mem_cons,
                 List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hcd, by simp only [valN_toN (hEd (F+1)), update_eq]⟩
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qcat 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qcat 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show update (fun _ => false) qc
          (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) cc (SExpr.var "d"))) 0) q.1 = _
      rw [hval]
      have hne : ¬ (qcat + 1 * q.2 = qc) := fun he => (hsep' q.2 hlt) he.symm
      simp only [update, if_neg hne]
  · have hbasis : basisOf cxDefs (F+1) cc
        (.tensor (.ketE (.var "d") (Band.one Space.q (.var "qc")))
                 (.ketE (SExpr.mul (.var "d")
                    (SExpr.sub (SExpr.pow (SExpr.lit 2) (.var "n")) (SExpr.lit 1)))
                   (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))))
          (fun _ => false)
        = writeBits (strideWires qcat 1 n) (if Nat.testBit jd 0 then 2^n - 1 else 0)
            (update (fun _ => false) qc (Nat.testBit jd 0)) := by
      simp only [basisOf, hwc, hwt, valN_toN (hEd (F+1)), hAss, writeBits_one, hmask]
    rw [hbasis, valN_toN (hEd (F+1))]
    -- ★ LOOP then the trailing CX, as an ASSIGNMENT identity first (the §10 lesson).
    have hfinal :
        (fun g => update g qcat (xor (g qcat) (g qc)))
          (((List.range n).reverse).foldl
            (fun g k => if k ≠ 0
                        then update g (qcat + 1 * k)
                          (xor (g (qcat + 1 * k)) (g (qcat + 1 * ((k-1)/2))))
                        else g)
            (writeBits (strideWires qcat 1 n) (if Nat.testBit jd 0 then 2^n - 1 else 0)
              (update (fun _ => false) qc (Nat.testBit jd 0))))
          = update (fun _ => false) qc (Nat.testBit jd 0) := by
      have hn1 : n = (n-1) + 1 := by omega
      rw [show ((List.range n).reverse) = ((List.range ((n-1)+1)).reverse) from by rw [← hn1],
          show (if Nat.testBit jd 0 then 2^n - 1 else 0)
             = (if Nat.testBit jd 0 then 2^((n-1)+1) - 1 else 0) from by rw [← hn1],
          fanoutInv_fold_eq qcat n (Nat.testBit jd 0) _ (n-1) (by omega)]
      exact fanoutInv_final qcat n qc (Nat.testBit jd 0) hn0 hsep'
    -- ⚠ STATE THE LOOP HALF AS A TYPED `have`.  Left to `exact`, `cell` and `act` stay
    --   metavariables and the composition rule fails to unify with a message about `dim`.
    have hloop : ∀ g : BasisFn,
        c_eval (((List.range n).reverse).foldl
            (fun acc k => Com.useq acc
              (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
               else Com.cskip)) (Com.cskip : BaseCom dim)) (pureOf dim g)
          = pureOf dim (((List.range n).reverse).foldl
              (fun h k => if k ≠ 0
                          then update h (qcat + 1 * k)
                            (xor (h (qcat + 1 * k)) (h (qcat + 1 * ((k-1)/2))))
                          else h) g) := by
      intro g
      refine c_eval_foldl_basis _ _ ((List.range n).reverse) ?_ Com.cskip g g rfl
      intro k hk h
      have hk' : k < n := List.mem_range.mp (List.mem_reverse.mp hk)
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_neg (show ¬ ((0:Nat) ≠ 0) from by simp),
            if_neg (show ¬ ((0:Nat) ≠ 0) from by simp)]
        rfl
      · rw [if_pos hk0, if_pos hk0,
            show qcat + 1 * k = qcat + k from by omega,
            show qcat + 1 * ((k-1)/2) = qcat + (k-1)/2 from by omega]
        exact c_eval_cx_basis dim (qcat + (k-1)/2) (qcat + k) (by omega) (by omega)
          (by omega) h
    -- ⚠⚠ `conv_rhs`, NOT a bare `rw`: here the ACT *is* the base assignment
    --   (`update (fun _ => false) qc d`), so `rw [← hfinal]` also fires on the LEFT side and
    --   nests the whole circuit inside its own input.  `qclaFanout` did not hit this because its
    --   act was a `writeBits` that did not contain the base.
    conv_rhs => rw [← hfinal]
    exact c_eval_useq_basis _ _ _ _ hloop
      (fun g => c_eval_cx_basis dim qc qcat hcd (by omega) (by have := hsep 0 hn0; omega) g) _

theorem qclaFanoutInv_spec_is_about_the_parsed_call (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+5) env
          (Circ.call "qclaFanoutInv" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxFanoutInvReq cxDefs (F + 1) c dim C :=
  ⟨_, qclaFanoutInv_lower dim n qc qcat G env venv,
     qclaFanoutInv_correct F dim n qc qcat c hn hqc hqt hn0 hsep hcd hdim⟩

/-- ⚠⚠ ANTI-VACUITY at `n = 4`, again the smallest genuinely-branching width. -/
theorem qclaFanoutInv_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 5 [] (Circ.call "qclaFanoutInv"
          [GExpr.lit 4, GExpr.lit 0, GExpr.lit 1] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple cxFanoutInvReq cxDefs (0 + 1)
          (ctxOf cxFanoutInvReq 8 [("n",4),("qc",0),("qcat",1)]) 8 C :=
  qclaFanoutInv_spec_is_about_the_parsed_call 0 8 4 0 1 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) (by intro i hi; omega)
    (by omega) (by omega) 0 [] []

/-! ## §12 ★★★★★★ `relocAdder` — THE PRIOR DESIGN ALREADY PROVES ITS ARITHMETIC

⚠⚠⚠ **A CORRECTION TO THIS LANE'S OWN RECORD.**  It was written down that `relocAdder` needed the
Cuccaro correctness RE-DERIVED, because `FormalRV/Arithmetic/Cuccaro/` proves the INTERLEAVED
layout (`cuccaro_input_F`, wires `base + 2i`) while `relocAdder` uses SEPARATED bands.  **That is
wrong.**  `FormalRV/Arithmetic/Adder/RelocatedTransport.lean` proves exactly the separated layout:

    relocatedAdderCircuit accBase addBase n
      = relabelGate (relocate accBase addBase n) (cuccaro_n_bit_adder_full n accBase)

    relocated_sumCorrect      accumulator holds `(x + y) % 2^n`
    relocated_addendRestored  the addend band is returned unchanged
    relocated_ancRestored     the carry at `addBase + n` is returned clean
    relocated_frame           everything outside `[accBase, addBase+n]` is untouched
    relocated_wellTyped       the `Gate.WellTyped` §12c asks for

Those four are the four conjuncts of `spec relocAdder`'s `ensures`, verbatim.  ⇒ **The arithmetic
is DONE; what `relocAdder` still owes is the SHAPE bridge** — that the `.prog`'s fold IS that
`Gate` — which is §12b/§12c's business and not new mathematics.

★★ AND THE `.prog` WAS AUTHORED AGAINST THIS LAYER.  `relocate` sends

    carry-in  `accBase`        ↦ `addBase + n`
    augend i  `accBase+2i+1`   ↦ `accBase + i`
    addend i  `accBase+2i+2`   ↦ `addBase + i`

so the relabelled MAJ of trip `k` lands on `(addBase+n, accBase, addBase)` at `k = 0` and on
`(addBase+k-1, accBase+k, addBase+k)` after — which is CHARACTER FOR CHARACTER what
`80_CainXu2026.prog` writes:

    if k = 0: cuccaroMAJ(addBase + n, accBase, addBase)
    else:     cuccaroMAJ(addBase + k - 1, accBase + k, addBase + k)

⚠ THAT CORRESPONDENCE IS DERIVED BY HAND ABOVE AND **KERNEL-CHECKED BELOW**, because a hand
derivation over a four-branch `if` with `%` and `/` is exactly the kind that is plausible and
wrong.  `corpus-gates-are-not-term-equal-to-arithmetic-legacy` is this tree's record of a name
match that was not a term match. -/

/-- ★★★★★★ **THE INDEX CORRESPONDENCE, BY KERNEL.**  `relocate` carries Cuccaro's interleaved trip
`k` onto exactly the three wires `relocMajChain`/`relocUmaChainRev` name.

⚠ The `k = 0` case is genuinely different — it is the CARRY, not an addend — which is why the
`.prog` has an `if k = 0` at all.  Both branches are checked. -/
theorem relocate_cuccaro_trip (accBase addBase n k : Nat)
    (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.BQAlgo.relocate accBase addBase n (accBase + 2*k)
        = (if k = 0 then addBase + n else addBase + (k - 1))
      ∧ FormalRV.BQAlgo.relocate accBase addBase n (accBase + 2*k + 1) = accBase + k
      ∧ FormalRV.BQAlgo.relocate accBase addBase n (accBase + 2*k + 2) = addBase + k := by
  -- ⚠ `split_ifs <;> omega` throughout: `relocate` is a four-branch `if` over `%` and `/` by the
  --   LITERAL 2, which `omega` handles natively.  Reducing the modulus by hand first (`simp only`
  --   on the `% 2 = 0` fact) leaves an `if 0 = 1` that `simp` does not discharge.
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : k = 0
    · subst h0
      simp only [Nat.mul_zero, Nat.add_zero, if_pos rfl]
      unfold FormalRV.BQAlgo.relocate
      split_ifs <;> omega
    · rw [if_neg h0]
      unfold FormalRV.BQAlgo.relocate
      split_ifs <;> omega
  · unfold FormalRV.BQAlgo.relocate
    split_ifs <;> omega
  · unfold FormalRV.BQAlgo.relocate
    split_ifs <;> omega

/-! ### §12a THE CELL TIDY — `relabelGate σ` of Cuccaro's trip `k` IS the `.prog`'s cell

★ §12b‴ says the per-family work in a transplant is exactly ONE fact about ONE CELL, stated in a
hypothesis rather than inside an induction.  This is that fact, for both halves.

⚠ `relabelGate σ (cuccaro_MAJ a b c) = cuccaro_MAJ (σ a) (σ b) (σ c)` is `rfl`: `relabelGate`
distributes over `seq` definitionally and maps each leaf's wires, and `cuccaro_MAJ` is three
leaves.  So the whole content is `relocate_cuccaro_trip`, which is already kernel-checked. -/

theorem relocMajCell_eq (accBase addBase n k : Nat) (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
        (FormalRV.BQAlgo.cuccaro_MAJ (accBase + 2*k) (accBase + 2*k + 1) (accBase + 2*k + 2))
      = FormalRV.BQAlgo.cuccaro_MAJ
          (if k = 0 then addBase + n else addBase + (k - 1)) (accBase + k) (addBase + k) := by
  obtain ⟨h0, h1, h2⟩ := relocate_cuccaro_trip accBase addBase n k hk hv
  show FormalRV.BQAlgo.cuccaro_MAJ _ _ _ = _
  rw [h0, h1, h2]

theorem relocUmaCell_eq (accBase addBase n k : Nat) (hk : k < n) (hv : accBase + n ≤ addBase) :
    FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
        (FormalRV.BQAlgo.cuccaro_UMA (accBase + 2*k) (accBase + 2*k + 1) (accBase + 2*k + 2))
      = FormalRV.BQAlgo.cuccaro_UMA
          (if k = 0 then addBase + n else addBase + (k - 1)) (accBase + k) (addBase + k) := by
  obtain ⟨h0, h1, h2⟩ := relocate_cuccaro_trip accBase addBase n k hk hv
  show FormalRV.BQAlgo.cuccaro_UMA _ _ _ = _
  rw [h0, h1, h2]

/-- ⚠⚠ **AND THE `.prog`'s CELL IS THAT, VERBATIM — CHECKED AT A CONCRETE TRIP, NOT ASSERTED.**

`80_CainXu2026.prog` writes

    if k = 0: cuccaroMAJ(addBase + n, accBase, addBase)
    else:     cuccaroMAJ(addBase + k - 1, accBase + k, addBase + k)

and the two branches of `relocMajCell_eq`'s right-hand side are exactly those two triples.  At
`accBase = 0, addBase = 4, n = 3` the four trips are pinned below.  ⚠ A hand reading of a
four-branch `if` over `%` and `/` is precisely what
`corpus-gates-are-not-term-equal-to-arithmetic-legacy` records going wrong, so it is `decide`d. -/
theorem relocMajCell_matches_the_prog_text :
    (FormalRV.BQAlgo.relocate 0 4 3 0, FormalRV.BQAlgo.relocate 0 4 3 1,
     FormalRV.BQAlgo.relocate 0 4 3 2) = (4 + 3, 0, 4)
  ∧ (FormalRV.BQAlgo.relocate 0 4 3 2, FormalRV.BQAlgo.relocate 0 4 3 3,
     FormalRV.BQAlgo.relocate 0 4 3 4) = (4 + 0, 0 + 1, 4 + 1)
  ∧ (FormalRV.BQAlgo.relocate 0 4 3 4, FormalRV.BQAlgo.relocate 0 4 3 5,
     FormalRV.BQAlgo.relocate 0 4 3 6) = (4 + 1, 0 + 2, 4 + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold FormalRV.BQAlgo.relocate; norm_num)

/-! ### §12b THE TWO CHAIN FOLDS — and they need DIFFERENT nestings, which is the point

★★ MEASURED OFF THE LEGACY DEFINITIONS, not assumed:

    cuccaro_maj_chain (n+1) q         = seq (MAJ q …) (cuccaro_maj_chain n (q+2))
    cuccaro_uma_chain_reverse (n+1) q = seq (cuccaro_uma_chain_reverse n (q+2)) (UMA q …)

The MAJ chain is RIGHT-nested with the cell FIRST — `headGate`'s shape.  The UMA chain is
LEFT-nested with the cell LAST and the indices DESCENDING — which is `ascGate`'s shape with the
cell family REVERSED.  So:

* the MAJ half needs §12b⁗'s nesting bridge (the `.prog` loop is ascending, the legacy is head-first);
* the UMA half needs NO bridge at all — `ascGate (fun k => cell (n-1-k)) n` IS the legacy term.

⚠ AND THE `.prog` ALREADY REVERSES ITS UMA INDICES: `relocUmaChainRev`'s trip `k` fires at Cuccaro
index `n-1-k` (`if n - 1 - k = 0` … `addBase + n - 2 - k`, `accBase + n - 1 - k`).  Substituting
`i := n-1-k` into §12a's cell turns those two branches into §12a's two branches exactly.  That the
artifact reverses where the legacy reverses is the second independent sign it was authored against
this layer. -/

/-- ★★★★★★ the MAJ chain, relabelled, IS the head-first tree over §12a's cells.
⚠ The induction generalises the BASE (`q ↦ q+2`), because the legacy recursion shifts it. -/
theorem relabel_majChain_eq_headGate (σ : Nat → Nat) :
    ∀ (n q : Nat) (gt : Nat → FormalRV.Framework.Gate),
      (∀ k, k < n → gt k = FormalRV.BQAlgo.relabelGate σ
        (FormalRV.BQAlgo.cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2))) →
      FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_maj_chain n q) = headGate gt n := by
  intro n
  induction n with
  | zero => intro q gt _; rfl
  | succ m ih =>
      intro q gt h
      show FormalRV.Framework.Gate.seq
             (FormalRV.BQAlgo.relabelGate σ
               (FormalRV.BQAlgo.cuccaro_MAJ q (q+1) (q+2)))
             (FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_maj_chain m (q+2)))
           = FormalRV.Framework.Gate.seq (gt 0) (headGate (fun k => gt (k+1)) m)
      have h0 : gt 0 = FormalRV.BQAlgo.relabelGate σ
          (FormalRV.BQAlgo.cuccaro_MAJ q (q+1) (q+2)) := by
        have := h 0 (by omega); simpa using this
      -- ⚠ the shifted family arrives as an UNAPPLIED lambda; `show` beta-reduces it, and the
      --   index identity is rewritten rather than left to `congr`, which does not reach through
      --   `relabelGate ∘ cuccaro_MAJ` to the three arguments.
      rw [h0, ih (q+2) (fun k => gt (k+1)) (fun k hk => by
        show gt (k+1) = _
        have e : q + 2*(k+1) = q + 2 + 2*k := by omega
        rw [h (k+1) (by omega), e])]

/-- ★★★★★★ the REVERSED UMA chain, relabelled, IS the ASCENDING tree over the REVERSED cells —
no nesting bridge needed. -/
theorem relabel_umaChainRev_eq_ascGate (σ : Nat → Nat) :
    ∀ (n q : Nat) (gt : Nat → FormalRV.Framework.Gate),
      (∀ k, k < n → gt k = FormalRV.BQAlgo.relabelGate σ
        (FormalRV.BQAlgo.cuccaro_UMA (q + 2*(n-1-k)) (q + 2*(n-1-k) + 1) (q + 2*(n-1-k) + 2))) →
      FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_uma_chain_reverse n q)
        = ascGate gt n := by
  intro n
  induction n with
  | zero => intro q gt _; rfl
  | succ m ih =>
      intro q gt h
      show FormalRV.Framework.Gate.seq
             (FormalRV.BQAlgo.relabelGate σ
               (FormalRV.BQAlgo.cuccaro_uma_chain_reverse m (q+2)))
             (FormalRV.BQAlgo.relabelGate σ (FormalRV.BQAlgo.cuccaro_UMA q (q+1) (q+2)))
           = FormalRV.Framework.Gate.seq (ascGate gt m) (gt m)
      have hlast : gt m = FormalRV.BQAlgo.relabelGate σ
          (FormalRV.BQAlgo.cuccaro_UMA q (q+1) (q+2)) := by
        have e : m + 1 - 1 - m = 0 := by omega
        rw [h m (by omega), e]
        norm_num
      rw [hlast, ih (q+2) gt (fun k hk => by
        have e : q + 2*(m + 1 - 1 - k) = q + 2 + 2*(m - 1 - k) := by omega
        rw [h k (by omega), e])]

/-- ⚠⚠ ANTI-VACUITY for §12b: both hypotheses are INHABITED at the real cell family, so neither
fold lemma is discharging an empty premise.  Instantiated at the identity relabel, where the two
sides are still genuinely different trees. -/
theorem relabel_chain_hyps_are_satisfiable (q : Nat) :
    FormalRV.BQAlgo.relabelGate id (FormalRV.BQAlgo.cuccaro_maj_chain 2 q)
      = headGate (fun k => FormalRV.BQAlgo.relabelGate id
          (FormalRV.BQAlgo.cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2))) 2
  ∧ FormalRV.BQAlgo.relabelGate id (FormalRV.BQAlgo.cuccaro_uma_chain_reverse 2 q)
      = ascGate (fun k => FormalRV.BQAlgo.relabelGate id
          (FormalRV.BQAlgo.cuccaro_UMA (q + 2*(2-1-k)) (q + 2*(2-1-k) + 1)
            (q + 2*(2-1-k) + 2))) 2 :=
  ⟨relabel_majChain_eq_headGate id 2 q _ (fun _ _ => rfl),
   relabel_umaChainRev_eq_ascGate id 2 q _ (fun _ _ => rfl)⟩

/-! ### §12c THE CIRCUIT — the parse IS the two ascending folds

★ `gateCom` distributes over `seq` DEFINITIONALLY, so all of `relocAdder` lowers to ONE `Gate`:
`Gate.seq (ascGate majGt n) (ascGate umaGt n)` — the term §12d's transplant is handed.

⚠⚠ **`elab_call` SUBSTITUTES THE PARAMETERS INTO THE BODY; IT DOES NOT EXTEND THE ENVIRONMENT.**
`Elab.lean:221` is `d.body.substE (d.params.zip (args.map …))` elaborated in the SAME `env`.  So the
cell's environment is just `("k", lo + k) :: env` — the loop binder and nothing else — and the
gadget's own `n`/`accBase`/`addBase` appear as LITERALS inside the substituted body, not as
bindings.  Guessing an extended environment here is the natural mistake and it costs a build.

⚠ FUEL `F+9`, a chain of nine consumers with none skippable: `.call relocAdder`, the body's `.seq`,
`.call relocMajChain`, `elab_forRange`, the cell's `.ite`, `.call cuccaroMAJ`, then the callee's two
`.seq`s and its leaves. -/

/-- the MAJ cell family the `.prog` writes, as a `Gate` — §12a's right-hand side. -/
def relocMajGt (n accBase addBase : Nat) (k : Nat) : FormalRV.Framework.Gate :=
  if k = 0 then FormalRV.BQAlgo.cuccaro_MAJ (addBase + n) accBase addBase
  else FormalRV.BQAlgo.cuccaro_MAJ (addBase + k - 1) (accBase + k) (addBase + k)

/-- the UMA cell family, at the `.prog`'s REVERSED index. -/
def relocUmaGt (n accBase addBase : Nat) (k : Nat) : FormalRV.Framework.Gate :=
  if n - 1 - k = 0 then FormalRV.BQAlgo.cuccaro_UMA (addBase + n) accBase addBase
  else FormalRV.BQAlgo.cuccaro_UMA (addBase + n - 2 - k) (accBase + n - 1 - k)
         (addBase + n - 1 - k)

theorem relocMajChain_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt cxGadgets [] (F+5) (("k", 0 + k) :: env)
            (Circ.ite (GPred.isZero (GExpr.var "k"))
              (Circ.call "cuccaroMAJ"
                [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase,
                 GExpr.lit addBase] MapExpr.idM)
              (Circ.call "cuccaroMAJ"
                [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
                 GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
                 GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM)))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (relocMajGt n accBase addBase) ?_ n
  intro k
  unfold relocMajGt
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have hp : (GPred.isZero (GExpr.var "k")).eval (("k", 0 + 0) :: env) [] = true := by
      simp [GPred.eval, GExpr.eval]
    -- ⚠ `hp` rewrites the PREDICATE; the `if … = true` it sits in still has to be reduced.
    rw [FormalRV.QParam.elab_ite, hp, if_pos rfl]
    have h : (elabAt cxGadgets [] (F+4) (("k", 0 + 0) :: env)
        (Circ.call "cuccaroMAJ"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + accBase)))
            (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + (addBase + n))))
              (Com.embedU (BaseUCom.CCX (0 + (addBase + n)) (0 + accBase) (0 + addBase))))) := rfl
    rw [h]
    simp only [Nat.zero_add]
    rfl
  · rw [if_neg hk]
    have hp : (GPred.isZero (GExpr.var "k")).eval (("k", 0 + k) :: env) [] = false := by
      simp [GPred.eval, GExpr.eval, hk]
    rw [FormalRV.QParam.elab_ite, hp, if_neg (by decide)]
    have h : (elabAt cxGadgets [] (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroMAJ"
          [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
           GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
           GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CNOT (0 + (addBase + (0 + k))) (0 + (accBase + (0 + k)))))
            (Com.useq
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + (0 + k))) (0 + (addBase + (0 + k) - 1))))
              (Com.embedU (BaseUCom.CCX (0 + (addBase + (0 + k) - 1)) (0 + (accBase + (0 + k)))
                (0 + (addBase + (0 + k))))))) := rfl
    rw [h]
    simp only [Nat.zero_add]
    rfl

/-- ★ the UMA half.  ⚠ Its predicate is `n - 1 - k = 0`, not `k = 0` — the `.prog` fires the
BOUNDARY cell on the LAST trip, because the reversed chain's index is `n-1-k`. -/
theorem relocUmaChainRev_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt cxGadgets [] (F+5) (("k", 0 + k) :: env)
            (Circ.ite (GPred.isZero
                (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))
              (Circ.call "cuccaroUMA"
                [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase,
                 GExpr.lit addBase] MapExpr.idM)
              (Circ.call "cuccaroUMA"
                [GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 2))
                   (GExpr.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit accBase) (GExpr.lit n)) (GExpr.lit 1))
                   (GExpr.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 1))
                   (GExpr.var "k")] MapExpr.idM)))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (relocUmaGt n accBase addBase) ?_ n
  intro k
  unfold relocUmaGt
  by_cases hk : n - 1 - k = 0
  · rw [if_pos hk]
    have hp : (GPred.isZero
        (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))).eval
        (("k", 0 + k) :: env) [] = true := by
      simp [GPred.eval, GExpr.eval, hk]
    rw [FormalRV.QParam.elab_ite, hp, if_pos rfl]
    have h : (elabAt cxGadgets [] (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroUMA"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CCX (0 + (addBase + n)) (0 + accBase) (0 + addBase)))
            (Com.useq (Com.embedU (BaseUCom.CNOT (0 + addBase) (0 + (addBase + n))))
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n)) (0 + accBase))))) := rfl
    rw [h]
    simp only [Nat.zero_add]
    rfl
  · rw [if_neg hk]
    have hp : (GPred.isZero
        (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))).eval
        (("k", 0 + k) :: env) [] = false := by
      simp [GPred.eval, GExpr.eval, hk]
    rw [FormalRV.QParam.elab_ite, hp, if_neg (by decide)]
    have h : (elabAt cxGadgets [] (F+4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroUMA"
          [GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 2))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit accBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k"),
           GExpr.sub (GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.lit n)) (GExpr.lit 1))
             (GExpr.var "k")] MapExpr.idM)).toBaseCom [] dim venv 0
        = some (Com.useq
            (Com.embedU (BaseUCom.CCX (0 + (addBase + n - 2 - (0 + k)))
              (0 + (accBase + n - 1 - (0 + k))) (0 + (addBase + n - 1 - (0 + k)))))
            (Com.useq
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n - 1 - (0 + k)))
                (0 + (addBase + n - 2 - (0 + k)))))
              (Com.embedU (BaseUCom.CNOT (0 + (addBase + n - 2 - (0 + k)))
                (0 + (accBase + n - 1 - (0 + k))))))) := rfl
    rw [h]
    simp only [Nat.zero_add]
    rfl

/-- ★★★★★★ **THE WHOLE `relocAdder`, LOWERED** — obligation 1 of `TRANSPLANT.md`, both halves.
`gateCom` distributes over `seq` definitionally, so the two folds compose into ONE `Gate`. -/
theorem relocAdder_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (FormalRV.Framework.Gate.seq
                (ascGate (relocMajGt n accBase addBase) n)
                (ascGate (relocUmaGt n accBase addBase) n))) := by
  show (Circ.seq
          (elabAt cxGadgets [] (F+7) env
            (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt cxGadgets [] (F+7) env
            (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (relocMajChain_lower dim n accBase addBase F env venv)
    (relocUmaChainRev_lower dim n accBase addBase F env venv)

/-! ### §12d ★★★★★★ THE ACTION BRIDGE — the parse's `Gate` and the legacy `Gate` are the SAME MAP

⚠⚠ THEY ARE **NOT** THE SAME TERM, and this is the whole reason §12b⁷ exists.  The parse gives
`Gate.seq (ascGate majGt n) (ascGate umaGt n)`; the legacy is
`relabelGate σ (cuccaro_n_bit_adder_full n accBase)`, whose MAJ half is RIGHT-nested.  As `Gate`s
they differ (checked below).  As `BasisFn → BasisFn` they agree, because `applyNat (seq a b) f` is
`applyNat b (applyNat a f)` and composition is associative.

⚠ THE CELL FAMILIES NEED A SHAPE STEP FIRST.  `relocMajGt` puts its `if` OUTSIDE `cuccaro_MAJ`
(choosing between two whole gates, which is how the `.prog` reads); §12a's cell lemma puts it INSIDE
the first argument (which is how `relocate` produces it).  Those are equal but not syntactically —
at `k = 0` one says `accBase` where the other says `accBase + 0`. -/

/-- ★ `relocMajGt`, with the `if` pushed INSIDE — §12a's shape. -/
theorem relocMajGt_eq (n accBase addBase k : Nat) :
    relocMajGt n accBase addBase k
      = FormalRV.BQAlgo.cuccaro_MAJ (if k = 0 then addBase + n else addBase + (k - 1))
          (accBase + k) (addBase + k) := by
  unfold relocMajGt
  by_cases h : k = 0
  · subst h; simp
  · rw [if_neg h, if_neg h, show addBase + k - 1 = addBase + (k - 1) from by omega]

/-- ★ the same for `relocUmaGt`, at the REVERSED index `n-1-k`. -/
theorem relocUmaGt_eq (n accBase addBase k : Nat) :
    relocUmaGt n accBase addBase k
      = FormalRV.BQAlgo.cuccaro_UMA
          (if n - 1 - k = 0 then addBase + n else addBase + (n - 1 - k - 1))
          (accBase + (n - 1 - k)) (addBase + (n - 1 - k)) := by
  unfold relocUmaGt
  by_cases h : n - 1 - k = 0
  · rw [if_pos h, if_pos h, h]; simp
  · rw [if_neg h, if_neg h,
        show addBase + n - 2 - k = addBase + (n - 1 - k - 1) from by omega,
        show accBase + n - 1 - k = accBase + (n - 1 - k) from by omega,
        show addBase + n - 1 - k = addBase + (n - 1 - k) from by omega]

/-- ★★★★★★ **THE BRIDGE.**  Everything in it is assembly of pieces already proved:
§12a the cell tidy, §12b the two chain folds, §12b⁷ the nesting bridge, and `relabelGate`
distributing over `seq` (definitional). -/
theorem relocAdder_applyNat (accBase addBase n : Nat) (hv : accBase + n ≤ addBase)
    (f : Nat → Bool) :
    FormalRV.BQAlgo.Gate.applyNat
        (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
          (ascGate (relocUmaGt n accBase addBase) n)) f
      = FormalRV.BQAlgo.Gate.applyNat
          (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase n) f := by
  have hmaj : FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
      (FormalRV.BQAlgo.cuccaro_maj_chain n accBase)
      = headGate (relocMajGt n accBase addBase) n := by
    refine relabel_majChain_eq_headGate _ n accBase _ (fun k hk => ?_)
    rw [relocMajGt_eq]
    exact (relocMajCell_eq accBase addBase n k hk hv).symm
  have huma : FormalRV.BQAlgo.relabelGate (FormalRV.BQAlgo.relocate accBase addBase n)
      (FormalRV.BQAlgo.cuccaro_uma_chain_reverse n accBase)
      = ascGate (relocUmaGt n accBase addBase) n := by
    refine relabel_umaChainRev_eq_ascGate _ n accBase _ (fun k hk => ?_)
    rw [relocUmaGt_eq]
    exact (relocUmaCell_eq accBase addBase n (n - 1 - k) (by omega) hv).symm
  show FormalRV.BQAlgo.Gate.applyNat (ascGate (relocUmaGt n accBase addBase) n)
        (FormalRV.BQAlgo.Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) f) = _
  rw [← huma, applyNat_ascGate_eq_headGate (relocMajGt n accBase addBase) n f, ← hmaj]
  rfl

/-- ⚠⚠ ANTI-VACUITY for §12d: the two `Gate`s really ARE different terms, so the bridge is not a
restatement of `rfl`.  At `n = 2, accBase = 0, addBase = 4` — the smallest width where the MAJ
chain has two cells and its nesting can differ — they are checked unequal. -/
theorem relocAdder_gate_ne_legacy_as_terms :
    FormalRV.Framework.Gate.seq (ascGate (relocMajGt 2 0 4) 2) (ascGate (relocUmaGt 2 0 4) 2)
      ≠ FormalRV.BQAlgo.relocatedAdderCircuit 0 4 2 := by decide

/-! ### §12e THE ROW — §12c's transplant, with the arithmetic quoted and none re-proved

★ The `assumes` assignment: two contiguous bands and a clean carry.  ⚠ `RelocatedTransport`'s
theorems take an ARBITRARY `f` with `f (addBase+n) = false`, so — unlike `50_Shor.prog`'s adder row,
which had to match `cuccaro_input_F` wire for wire — there is NO legacy encoding to hit.  The
corpus's own assignment IS the `f` those theorems are about. -/

/-- the `assumes` assignment, named.  ⚠ The trailing `|0⟩_q[addBase+n]` factor is a NO-OP on it —
the two band writes never touch that wire — which is what Rail §11b's peel formalises. -/
def encReloc (n accBase addBase x y : Nat) : BasisFn :=
  writeBits (strideWires addBase 1 n) y (writeBits (strideWires accBase 1 n) x (fun _ => false))

theorem encReloc_acc (n accBase addBase x y j : Nat) (hj : j < n) (hv : accBase + n ≤ addBase) :
    encReloc n accBase addBase x y (accBase + j) = Nat.testBit x j := by
  unfold encReloc
  rw [writeBits_stride_off addBase 1 y n _ (accBase + j) (fun i hi he => by omega),
      show accBase + j = accBase + 1 * j from by omega,
      writeBits_stride_at accBase 1 x (by omega) n _ j hj]

theorem encReloc_add (n accBase addBase x y j : Nat) (hj : j < n) :
    encReloc n accBase addBase x y (addBase + j) = Nat.testBit y j := by
  unfold encReloc
  rw [show addBase + j = addBase + 1 * j from by omega,
      writeBits_stride_at addBase 1 y (by omega) n _ j hj]

theorem encReloc_carry (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) :
    encReloc n accBase addBase x y (addBase + n) = false := by
  unfold encReloc
  rw [writeBits_stride_off addBase 1 y n _ (addBase + n) (fun i hi he => by omega),
      writeBits_stride_off accBase 1 x n _ (addBase + n) (fun i hi he => by omega)]

/-- ★ the two register decodes of the `assumes` assignment, quoted through
`decodeReg_eq_mod_of_testBit`.  ⚠ The binder bounds `x, y < 2^n` are what turn `% 2^n` into the
value itself. -/
theorem encReloc_decodes (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase)
    (hx : x < 2^n) (hy : y < 2^n) :
    FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n (encReloc n accBase addBase x y) = x
  ∧ FormalRV.BQAlgo.decodeReg (fun i => addBase + i) n (encReloc n accBase addBase x y) = y := by
  refine ⟨?_, ?_⟩
  · rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n x _
      (fun i hi => encReloc_acc n accBase addBase x y i hi hv)]
    exact Nat.mod_eq_of_lt hx
  · rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ n y _
      (fun i hi => encReloc_add n accBase addBase x y i hi)]
    exact Nat.mod_eq_of_lt hy

/-- ★ `Gate.WellTyped` for the parse's own term — §12b″'s `ascGate_wellTyped` over a per-cell
bound.  ⚠ BOUNDED at `k < n`: a cell above the trip count is never built. -/
theorem relocAdder_wellTyped (dim n accBase addBase : Nat)
    (hv : accBase + n ≤ addBase) (hdim : addBase + n + 1 ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim
      (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
        (ascGate (relocUmaGt n accBase addBase) n)) := by
  -- ⚠ `Gate.WellTyped` and `cuccaro_MAJ` are both `def`s that whnf, so the anonymous constructor
  --   reaches the six wire facts directly; `simp only […, if_pos, if_neg]` does NOT fire (those
  --   need their hypothesis as an argument) and leaves the goal in a shape `refine` cannot match.
  refine ⟨ascGate_wellTyped _ (by omega) n (fun k hk => ?_),
          ascGate_wellTyped _ (by omega) n (fun k hk => ?_)⟩
  · rw [relocMajGt_eq]
    by_cases h0 : k = 0
    · subst h0
      rw [if_pos rfl]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
             by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg h0]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
             by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [relocUmaGt_eq]
    by_cases h0 : n - 1 - k = 0
    · rw [if_pos h0]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
    · rw [if_neg h0]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

/-- the trailing `|0⟩_q[addBase+n]` factor of the `assumes` is a NO-OP on the two band writes —
which is exactly what makes `encReloc` (with no carry write in it) the writer's `basisOf`. -/
theorem encReloc_setAt (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) :
    setAt (encReloc n accBase addBase x y) (addBase + n) false
      = encReloc n accBase addBase x y := by
  funext w
  unfold setAt
  by_cases hw : w = addBase + n
  · subst hw
    simp only [beq_self_eq_true, if_true]
    exact (encReloc_carry n accBase addBase x y hv).symm
  · simp only [beq_iff_eq, if_neg hw]

/-! ### §12f ★★★★★★ **THE ROW** — §12c's transplant, and it proves NO arithmetic

★ Every arithmetic fact is QUOTED:
  the SUM band  — `relocated_sumCorrect`, read per-bit through `decodeReg_testBit`;
  the ADD band  — `relocated_addendRestored`, then `encReloc_add`;
  the CARRY     — `relocated_ancRestored`.
⚠ Unlike `50_Shor.prog`'s adder row, there is NO legacy encoding to hit: those three theorems take
an ARBITRARY `f` with `f (addBase+n) = false`, so the corpus's own `assumes` assignment IS their
`f`.  That is the whole reason this row needed no new mathematics. -/

theorem relocAdder_binders : cxRelocAdderReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.var "n"))),
       ("y", some (SExpr.pow (.lit 2) (.var "n")))] := rfl

set_option maxHeartbeats 4000000 in
theorem relocAdder_correct (F dim n accBase addBase : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ))
    (hacc : c.lookupVar "accBase" = ((accBase : ℕ) : ℂ))
    (hadd : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hv : accBase + n ≤ addBase) (hdim : addBase + n + 1 ≤ dim) :
    specTriple cxRelocAdderReq cxDefs F c dim
      (gateCom dim (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
        (ascGate (relocUmaGt n accBase addBase) n))) := by
  refine specTriple_of_gate_transplant cxRelocAdderReq cxDefs F c dim _ _ _
    (fun c' => encReloc n accBase addBase
        (toN (SExpr.evalF cxDefs F c' (.var "x"))) (toN (SExpr.evalF cxDefs F c' (.var "y"))))
    rfl rfl rfl rfl (relocAdder_wellTyped dim n accBase addBase hv hdim) ?_
  rw [relocAdder_binders]
  intro jx hjx jy hjy
  set cc := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hcc
  have hn' : SExpr.evalF cxDefs F cc (SExpr.var "n") = (n : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hn)
  have hacc' : SExpr.evalF cxDefs F cc (SExpr.var "accBase") = (accBase : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hacc)
  have hadd' : SExpr.evalF cxDefs F cc (SExpr.var "addBase") = (addBase : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hadd)
  have hx : SExpr.evalF cxDefs F cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hy : SExpr.evalF cxDefs F cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have haccn : SExpr.evalF cxDefs F cc (SExpr.add (.var "accBase") (.var "n"))
      = ((accBase + n : Nat) : ℂ) := valN_add _ _ _ _ _ _ _ hacc' hn'
  have haddn : SExpr.evalF cxDefs F cc (SExpr.add (.var "addBase") (.var "n"))
      = ((addBase + n : Nat) : ℂ) := valN_add _ _ _ _ _ _ _ hadd' hn'
  -- ⚠ the two binder bounds ARE `< 2^n`, and they are what turn `decodeReg`'s `% 2^n` into
  --   the values themselves (`encReloc_decodes`).
  have hpow : ∀ (d : Ctx), SExpr.evalF cxDefs F d (SExpr.var "n") = (n : ℂ) →
      toN (SExpr.evalF cxDefs F d (SExpr.pow (.lit 2) (.var "n"))) = 2^n := by
    intro d hd; exact valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) hd)
  have hjxN : jx < 2^n := by rw [hpow c (valN_var _ _ _ _ _ hn)] at hjx; exact hjx
  have hjyN : jy < 2^n := by
    rw [hpow (c.withVar "x" ((jx : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hn))] at hjy
    exact hjy
  -- ★ `enc` normalised ONCE, then rewritten INSIDE each branch (Rail §12c's trap).
  have henc : encReloc n accBase addBase
      (toN (SExpr.evalF cxDefs F cc (.var "x"))) (toN (SExpr.evalF cxDefs F cc (.var "y")))
      = encReloc n accBase addBase jx jy := by rw [valN_toN hx, valN_toN hy]
  have hclean : encReloc n accBase addBase jx jy (addBase + n) = false :=
    encReloc_carry n accBase addBase jx jy hv
  have hdec := encReloc_decodes n accBase addBase jx jy hv hjxN hjyN
  have hsum : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n
        (FormalRV.BQAlgo.Gate.applyNat (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase n)
          (encReloc n accBase addBase jx jy)) = (jx + jy) % 2^n := by
    rw [FormalRV.BQAlgo.relocated_sumCorrect n accBase addBase _ hv hclean, hdec.1, hdec.2]
  refine ⟨?_, ?_⟩
  · -- (A) THE ENCODING BRIDGE
    -- ⚠ `henc` is NOT needed here: `basisOf` unfolds to the two `writeBits`, and `valN_toN`
    --   normalises the two values in place — the beta-redex never survives to need rewriting.
    simp only [basisOf,
      wires_range_q cxDefs F cc _ _ accBase (accBase+n) hacc' haccn,
      wires_range_q cxDefs F cc _ _ addBase (addBase+n) hadd' haddn,
      wires_one_q cxDefs F cc _ (addBase+n) haddn,
      Nat.add_sub_cancel_left, valN_toN hx, valN_toN hy,
      List.foldl_cons, List.foldl_nil]
    exact encReloc_setAt n accBase addBase jx jy hv
  · -- (B) THE OLD THEOREMS, PER CELL.
    intro p hp
    simp only [henc]
    rw [relocAdder_applyNat accBase addBase n hv]
    have hV : toN (SExpr.evalF cxDefs F cc
        (SExpr.mod (SExpr.add (.var "x") (.var "y")) (SExpr.pow (.lit 2) (.var "n"))))
        = (jx + jy) % 2^n :=
      valN_toN (valN_mod _ _ _ _ _ (jx+jy) (2^n)
        (valN_add _ _ _ _ _ jx jy hx hy)
        (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) hn') (Nat.two_pow_pos n))
    simp only [writerCells,
      wires_range_q cxDefs F cc _ _ accBase (accBase+n) hacc' haccn,
      wires_range_q cxDefs F cc _ _ addBase (addBase+n) hadd' haddn,
      wires_one_q cxDefs F cc _ (addBase+n) haddn,
      Nat.add_sub_cancel_left, hV, valN_toN hy, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · -- the SUM band — `relocated_sumCorrect`, read per-bit
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem accBase 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show accBase + 1 * q.2 = accBase + q.2 from by omega]
      rw [← hsum, FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit
            (fun i => accBase + i) n _ q.2 hlt]
    · -- the ADD band, restored
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem addBase 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show addBase + 1 * q.2 = addBase + q.2 from by omega]
      rw [FormalRV.BQAlgo.relocated_addendRestored n accBase addBase _ hv q.2 hlt]
      exact encReloc_add n accBase addBase jx jy q.2 hlt
    · -- the CARRY ancilla, returned clean
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, FormalRV.BQAlgo.relocated_ancRestored n accBase addBase _ hv hclean⟩

/-- ★★★★★★ **THE TWO HALVES MEET.**  The `Gate` is the PARSE (§12c's `_lower`), and the row is
about it — so the theorem above is a statement about `80_CainXu2026.prog`, not about a
hand-built circuit. -/
theorem relocAdder_spec_is_about_the_parsed_call (F dim n accBase addBase : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ))
    (hacc : c.lookupVar "accBase" = ((accBase : ℕ) : ℂ))
    (hadd : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hv : accBase + n ≤ addBase) (hdim : addBase + n + 1 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+9) env
          (Circ.call "relocAdder"
            [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)).toBaseCom
          [] dim venv 0 = some C
      ∧ specTriple cxRelocAdderReq cxDefs F c dim C :=
  ⟨_, relocAdder_lower dim n accBase addBase G env venv,
     relocAdder_correct F dim n accBase addBase c hn hacc hadd hv hdim⟩

/-- ⚠⚠ ANTI-VACUITY at `n = 2, accBase = 0, addBase = 4, dim = 7` — the smallest width at which the
MAJ chain has two cells (so §12b⁗'s re-association is doing real work) and the requires holds. -/
theorem relocAdder_is_satisfiable :
    ∃ C : BaseCom 7,
      (elabAt cxGadgets [] 9 [] (Circ.call "relocAdder"
          [GExpr.lit 2, GExpr.lit 0, GExpr.lit 4] MapExpr.idM)).toBaseCom [] 7 [] 0 = some C
      ∧ specTriple cxRelocAdderReq cxDefs 0
          (ctxOf cxRelocAdderReq 7 [("n",2),("accBase",0),("addBase",4)]) 7 C :=
  relocAdder_spec_is_about_the_parsed_call 0 7 2 0 4 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) (by omega) 0 [] []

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
