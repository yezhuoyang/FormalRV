/-
  **THE `lookup` ROW, AS A REDUCTION TO THE `unaryQROMCoh` ROW — GENERIC IN THE LAYOUT, IN `d`,
  IN `W`, IN `dim`, IN THE TABLE, IN THE `DefEnv` AND IN THE FUEL.**

  `40_Lookup.prog`'s `program lookup` body is TWO lines: `X(ctlW)` and one call to
  `unaryQROMCoh` at `cb = ctlW + 1` (`lkProgC_pin` — the `.prog` TEXT writes `0`).  Its spec differs
  from `unaryQROMCoh`'s in exactly two places, and both are handled here:

  * the `assumes` carries `|0⟩_q[ctlW]` where the callee's carries `|1⟩` — that IS the `X(ctlW)`;
  * the `ensures` reads `T[k]` where the callee's reads `T[tOff + base + k]` — and `lookup` calls
    at `tOff = base = 0`.

  ⇒ **`lookup` IS NOT A THIRD CIRCUIT OBLIGATION.**  §5's `lookup_row_of_coh_row` proves it, for
  EVERY channel `C`, every `dim`, every layout and every `Ctx`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.LookupD1Run

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FormalRV.QParamSpec.CorpusLookup.LookupGeneric

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusLookup.LookupD1
open FormalRV.QParamSpec.CorpusLookup.LookupD1Run
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §1 THE FOUR KETS OF THE TWO BLOCKS, OFF THE PARSE, IN ONE SHAPE

★ `LookupD1Run.wrapWL e b` is already the common writer: three fixed factors plus a one-wire
`|b⟩_q[ctlW]`.  All four assertions of the two blocks are `Σ k < 2^d . α(k) * wrapWL e b`. -/

/-- the ket shape shared by `lookup`'s and `unaryQROMCoh`'s `assumes` AND `ensures`. -/
noncomputable def sumKet (e : SExpr) (b : Bool) : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k")) (Ket.w (wrapWL e b)))

/-- the pos-value expression of `unaryQROMCoh`'s `ensures` — `T` read at `tOff + base + k`. -/
noncomputable def xorECoh : SExpr :=
  SExpr.app "xorLow"
    [.var "W", .var "y",
     SExpr.idx "T" (SExpr.add (SExpr.add (.var "tOff") (.var "base")) (.var "k"))]

/-! ### §1a THE LEDGER BINDING — this file binds the `.prog` ITSELF

⚠⚠ `scripts/survey_basis_rows.py` only scans Lean files that THEMSELVES bind a `Corpus/` `.prog`.
Without the two `qparmspec_def`s below the rows proved here would be proved and UNCOUNTED; the two
`rfl` pins are what stops them from being about a second, drifting parse. -/

qparmspec_def lkLookupReqHere from "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog" for "lookup"
qparmspec_def lkCohReqHere from "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog"
  for "unaryQROMCoh"

theorem lkLookupReqHere_is_the_corpus_req : lkLookupReqHere = lkLookupReq := rfl
theorem lkCohReqHere_is_the_corpus_req : lkCohReqHere = lkCohReq := rfl

/-! ### the four `rfl` pins — a drifting `.prog` moves these lines -/

theorem lkupPreKet_pin : lkupPreKet = sumKet (.var "y") false := rfl
theorem lkupKet_pin    : lkupKet    = sumKet xorEL true := rfl

/-- ★ `unaryQROMCoh`'s `assumes` — the SAME writer as `lookup`'s, with the ctl bit at `|1⟩`. -/
theorem lkCohPre_pin : lkCohReq.assumes = some { ket := sumKet (.var "y") true } := rfl

/-- ★ …and its `ensures` — the same writer as `lookup`'s with `T[k]` replaced by
    `T[tOff + base + k]`. -/
theorem lkCohKet_pin : lkCohReq.ensures = some { ket := sumKet xorECoh true } := rfl

/-- and `lookup`'s two, for symmetry (`LookupD1` proves them; restated in `sumKet` form). -/
theorem lkLookupPre_pin : lkLookupReq.assumes = some { ket := sumKet (.var "y") false } := rfl
theorem lkLookupKet_pin : lkLookupReq.ensures = some { ket := sumKet xorEL true } := rfl

/-- ⚠ **THE TWO BLOCKS OPEN THE SAME `∀` PREFIX**, so `specTriple`'s binder structure — and the
    bound `y < 2^W`, which is what the deleted `lkSeg_row_at_d2_of_run` threw away — is literally
    the same quantifier on both sides. -/
theorem binders_agree : lkLookupReq.binders = lkCohReq.binders := rfl

theorem wrapWL_isBasis (e : SExpr) (b : Bool) : isBasisWriter (wrapWL e b) = true := rfl

/-! ## §2 THE CONTEXT `underBinders` HANDS EITHER BODY — generic in the outer `Ctx` -/

/-- `∀ y < 2^W . ∀α .`, in that order.  ⚠ `LookupD1.ctxAtL jy g` is `ctxAtG ctxL jy g` by `rfl`. -/
noncomputable def ctxAtG (c : Ctx) (jy : Nat) (g : ℕ → ℂ) : Ctx :=
  { (c.withVar "y" ((jy : Nat) : ℂ)) with
      amps := ("α", g) :: (c.withVar "y" ((jy : Nat) : ℂ)).amps }

theorem ctxAtG_ctxL (jy : Nat) (g : ℕ → ℂ) : ctxAtL jy g = ctxAtG ctxL jy g := rfl

/-- the context the `Σ k` binder hands the writer. -/
noncomputable def ctxK (c : Ctx) (jy : Nat) (g : ℕ → ℂ) (j : Nat) : Ctx :=
  (ctxAtG c jy g).withVar "k" ((j : Nat) : ℂ)

theorem ctxK_cKL (jy : Nat) (g : ℕ → ℂ) (j : Nat) : cKL jy g j = ctxK ctxL jy g j := rfl

/-! ## §3 THE WRITER, WIRE BY WIRE — the ctl bit factors out, GENERICALLY

⚠ Nothing below mentions a numeral: `dim`, the six band expressions and the table all stay
symbolic.  The ONLY thing that is read is the LAST tensor factor, `|b⟩_q[ctlW]`. -/

/-- the three factors of `wrapWL` OTHER than the ctl wire — address, pos, ancilla. -/
noncomputable def coreW (e : SExpr) : Writer :=
  Writer.tensor
    (Writer.tensor
      (Writer.ketE (.var "k")
        (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
      (Writer.ketE e posBandL))
    (Writer.ketConst false
      (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d"))))

theorem wrapWL_eq_tensor (e : SExpr) (b : Bool) :
    wrapWL e b = Writer.tensor (coreW e) (Writer.ketConst b (Band.one .q (.var "ctlW"))) := rfl

/-- ★★★★★ **THE CTL BIT IS AN `update` ON TOP OF A `b`-INDEPENDENT CORE.**  Generic in `de`,
    `fuel`, `c`, the pos expression `e` and the ambient assignment `f`. -/
theorem basisOf_wrapWL (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (b : Bool) (f : BasisFn) :
    basisOf de fuel c (wrapWL e b) f
      = update (basisOf de fuel c (coreW e) f)
          (toN (SExpr.evalF de fuel c (SExpr.var "ctlW"))) b := by
  show ((Band.one Space.q (SExpr.var "ctlW")).wires de fuel c).foldl
      (fun g w => setAt g w b) (basisOf de fuel c (coreW e) f) = _
  show (List.foldl (fun g w => setAt g w b) (basisOf de fuel c (coreW e) f)
      [0 + toN (SExpr.evalF de fuel c (SExpr.var "ctlW"))]) = _
  funext i
  simp only [List.foldl_cons, List.foldl_nil, setAt, update, Nat.zero_add, beq_iff_eq]

/-- ★★★★★ …AND THE POS EXPRESSION ENTERS ONLY THROUGH ITS `toN` VALUE. -/
theorem basisOf_wrapWL_pos_congr (de : DefEnv) (fuel : Nat) (c : Ctx) (e1 e2 : SExpr) (b : Bool)
    (f : BasisFn) (h : toN (SExpr.evalF de fuel c e1) = toN (SExpr.evalF de fuel c e2)) :
    basisOf de fuel c (wrapWL e1 b) f = basisOf de fuel c (wrapWL e2 b) f := by
  show basisOf de fuel c (Writer.ketConst b _)
      (basisOf de fuel c (Writer.ketConst false _)
        (basisOf de fuel c (Writer.ketE e1 posBandL)
          (basisOf de fuel c (Writer.ketE (SExpr.var "k") _) f))) = _
  show _ = basisOf de fuel c (Writer.ketConst b _)
      (basisOf de fuel c (Writer.ketConst false _)
        (basisOf de fuel c (Writer.ketE e2 posBandL)
          (basisOf de fuel c (Writer.ketE (SExpr.var "k") _) f)))
  simp only [basisOf, h]

/-! ## §4 THE THREE STATE-LEVEL TRANSFERS -/

/-- the `toVec` normal form of a `sumKet`, off `LookupD1Run.toVec_sumBasis`. -/
theorem toVec_sumKet_nf (de : DefEnv) (fuel dim : Nat) (c : Ctx) (e : SExpr) (b : Bool) :
    Ket.toVec de fuel c dim (sumKet e b)
      = ((List.range (toN (SExpr.evalF de fuel c ((SExpr.lit 2).pow (SExpr.var "d"))))).map
          (fun j =>
            (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) (SExpr.amp "α" (.var "k")) * 1)
              • f_to_vec dim
                  (basisOf de fuel (c.withVar "k" ((j : Nat) : ℂ)) (wrapWL e b)
                    (fun _ => false)))).sum :=
  toVec_sumBasis de fuel c dim "k" _ "α" _ (wrapWL e b) (wrapWL_isBasis e b) _ rfl

/-- ★★★★★★ **THE `X(ctlW)` PREFIX, PROVED — GENERIC.**  `lookup`'s `assumes` state, hit by one
    `X` on the control wire, IS `unaryQROMCoh`'s `assumes` state.  This is the whole difference
    between the two blocks' preconditions. -/
theorem toVec_ctl_flip (de : DefEnv) (fuel dim w : Nat) (c : Ctx) (e : SExpr) (hw : w < dim)
    (hctl : ∀ j : Nat,
      toN (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) (SExpr.var "ctlW")) = w) :
    uc_eval (BaseUCom.X w : BaseUCom dim) * Ket.toVec de fuel c dim (sumKet e false)
      = Ket.toVec de fuel c dim (sumKet e true) := by
  rw [toVec_sumKet_nf, toVec_sumKet_nf, mul_map_sum]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [basisOf_wrapWL, basisOf_wrapWL, hctl j, f_to_vec_X_uc_eval dim w hw, update_eq]
  simp only [Bool.not_false, update_idem]

/-- ★★★★★ **THE TWO `ensures` DENOTE THE SAME STATE** whenever the table index agrees. -/
theorem toVec_sumKet_pos_congr (de : DefEnv) (fuel dim : Nat) (c : Ctx) (e1 e2 : SExpr) (b : Bool)
    (h : ∀ j : Nat, toN (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) e1)
      = toN (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) e2)) :
    Ket.toVec de fuel c dim (sumKet e1 b) = Ket.toVec de fuel c dim (sumKet e2 b) := by
  rw [toVec_sumKet_nf, toVec_sumKet_nf]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [basisOf_wrapWL_pos_congr de fuel _ e1 e2 b _ (h j)]

/-- ★★★★★ **…AND THEY NAME THE SAME WIRES, UNCONDITIONALLY.**  `Writer.wires` reads BANDS, and a
    `ketE`'s value expression is not a band — so the rest-set `satisfiesKetStab` forgets is the
    same for the two blocks at every `Ctx`, with no hypothesis at all. -/
theorem wires_sumKet_congr (de : DefEnv) (fuel : Nat) (c : Ctx) (e1 e2 : SExpr) (b : Bool) :
    Ket.wires de fuel c (sumKet e1 b) = Ket.wires de fuel c (sumKet e2 b) := rfl

/-! ## §5 ★★★★★★★ THE REDUCTION — `lookup` IS `X(ctlW)` THEN `unaryQROMCoh`, AT EVERY POINT

⚠ THE TWO HYPOTHESES ARE *EVALUATION* FACTS ABOUT THE POINT, NOT CIRCUIT FACTS:
  * `hctl` — the control wire the two `assumes` disagree on is the wire the `X` is applied to;
  * `hpos` — the two `ensures` read the SAME table entry, i.e. the caller's `tOff = base = 0`.
§6 discharges `hpos` from `tOff`/`base` alone, and §7 exhibits a model of the WHOLE bundle. -/

theorem lookup_row_of_coh_row
    (de : DefEnv) (fuel dim w : Nat) (c : Ctx) (C : BaseCom dim)
    (hw : w < dim)
    (hctl : ∀ (jy : Nat) (g : ℕ → ℂ) (j : Nat),
      toN (SExpr.evalF de fuel (ctxK c jy g j) (SExpr.var "ctlW")) = w)
    (hpos : ∀ (jy : Nat) (g : ℕ → ℂ) (j : Nat),
      toN (SExpr.evalF de fuel (ctxK c jy g j) xorEL)
        = toN (SExpr.evalF de fuel (ctxK c jy g j) xorECoh))
    (hcoh : specTriple lkCohReq de fuel c dim C) :
    specTriple lkLookupReq de fuel c dim (Com.useq (Com.embedU (BaseUCom.X w)) C) := by
  intro jy hjy g
  have hc := hcoh jy hjy g
  have hpre : uc_eval (BaseUCom.X w : BaseUCom dim)
        * Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") false)
      = Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") true) :=
    toVec_ctl_flip de fuel dim w (ctxAtG c jy g) (.var "y") hw (hctl jy g)
  have hout : Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet xorEL true)
      = Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet xorECoh true) :=
    toVec_sumKet_pos_congr de fuel dim (ctxAtG c jy g) xorEL xorECoh true (hpos jy g)
  have hwires : Ket.wires de fuel (ctxAtG c jy g) (sumKet xorEL true)
      = Ket.wires de fuel (ctxAtG c jy g) (sumKet xorECoh true) :=
    wires_sumKet_congr de fuel (ctxAtG c jy g) xorEL xorECoh true
  have hrun : c_eval (Com.useq (Com.embedU (BaseUCom.X w)) C)
        (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") false)
          * (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") false))ᴴ)
      = c_eval C (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") true)
          * (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") true))ᴴ) := by
    rw [FormalRV.Framework.BaseCom.c_eval_useq,
      cEval_embedU_pure dim (BaseUCom.X w) _, hpre]
  have hcc : forgetRest dim
        (restWires dim (Ket.wires de fuel (ctxAtG c jy g) (sumKet xorECoh true)))
        (c_eval C (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") true)
          * (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") true))ᴴ))
      = forgetRest dim
        (restWires dim (Ket.wires de fuel (ctxAtG c jy g) (sumKet xorECoh true)))
        (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet xorECoh true)
          * (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet xorECoh true))ᴴ) := hc
  show forgetRest dim
        (restWires dim (Ket.wires de fuel (ctxAtG c jy g) (sumKet xorEL true)))
        (c_eval (Com.useq (Com.embedU (BaseUCom.X w)) C)
          (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") false)
            * (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet (.var "y") false))ᴴ))
      = forgetRest dim
        (restWires dim (Ket.wires de fuel (ctxAtG c jy g) (sumKet xorEL true)))
        (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet xorEL true)
          * (Ket.toVec de fuel (ctxAtG c jy g) dim (sumKet xorEL true))ᴴ)
  rw [hrun, hwires, hout]
  exact hcc

/-! ## §6 THE TWO HYPOTHESES, REDUCED TO THREE SCALARS OF THE CALLER'S `Ctx`

★ `lookup` calls `unaryQROMCoh(…, base := 0, tOff := 0, cb := ctlW + 1)` (`lkProgC_pin`).  Only
`base` and `tOff` reach the SPEC side — `cb` appears in no assertion of either block — so the whole
`ensures` difference is discharged by "`tOff` and `base` evaluate to `0`". -/

/-- the `Σ k` context reads every OUTER name straight off the caller's `Ctx`. -/
theorem ctxK_ctlW (c : Ctx) (jy : Nat) (g : ℕ → ℂ) (j : Nat) :
    (ctxK c jy g j).lookupVar "ctlW" = c.lookupVar "ctlW" := rfl

theorem ctxK_tOff (c : Ctx) (jy : Nat) (g : ℕ → ℂ) (j : Nat) :
    (ctxK c jy g j).lookupVar "tOff" = c.lookupVar "tOff" := rfl

theorem ctxK_base (c : Ctx) (jy : Nat) (g : ℕ → ℂ) (j : Nat) :
    (ctxK c jy g j).lookupVar "base" = c.lookupVar "base" := rfl

theorem ctxK_arr (c : Ctx) (jy : Nat) (g : ℕ → ℂ) (j : Nat) (nm : String) :
    (ctxK c jy g j).lookupArr nm = c.lookupArr nm := rfl

/-- ★★★★★ **`SExpr.evalF` IS A CONGRUENCE IN A `define`'s ARGUMENT VALUES.**  ⚠ the arguments are
    evaluated at ONE LESS fuel than the call — that is the whole reason this lemma is stated at
    `f + 1` and not at a symbolic `fuel`. -/
theorem evalF_app_congr (de : DefEnv) (f : Nat) (c : Ctx) (nm : String) (as bs : List SExpr)
    (h : as.map (fun a => SExpr.evalF de f c a) = bs.map (fun a => SExpr.evalF de f c a)) :
    SExpr.evalF de (f + 1) c (SExpr.app nm as) = SExpr.evalF de (f + 1) c (SExpr.app nm bs) := by
  simp only [SExpr.evalF, h]

/-- ★★★★★★ **`xorLow(W, y, T[k])` AND `xorLow(W, y, T[tOff+base+k])` AGREE WHEN THE CALLER PASSES
    `tOff = base = 0`** — at ANY table, ANY `W`, ANY `d`.  This is `lookup`'s whole `ensures`
    difference from its callee's. -/
theorem xorE_agree (de : DefEnv) (f : Nat) (c : Ctx)
    (ht : c.lookupVar "tOff" = 0) (hb : c.lookupVar "base" = 0) :
    SExpr.evalF de (f + 1) c xorEL = SExpr.evalF de (f + 1) c xorECoh := by
  refine evalF_app_congr de f c "xorLow" _ _ ?_
  have hidx : SExpr.evalF de f c (SExpr.idx "T" (SExpr.var "k"))
      = SExpr.evalF de f c
          (SExpr.idx "T" (SExpr.add (SExpr.add (SExpr.var "tOff") (SExpr.var "base"))
            (SExpr.var "k"))) := by
    simp only [SExpr.evalF]
    rw [ht, hb, zero_add, zero_add]
  simp only [xorEL, xorECoh, List.map_cons, List.map_nil, hidx]

/-- the same at a symbolic fuel — ⚠ ONE unit of fuel is genuinely needed, and that is the `.app`
    arm's, not a technicality: at fuel `0` `xorLow(…)` evaluates to `0` on BOTH sides and the
    statement is true for the wrong reason. -/
theorem xorE_agree' (de : DefEnv) (fuel : Nat) (c : Ctx) (hf : 0 < fuel)
    (ht : c.lookupVar "tOff" = 0) (hb : c.lookupVar "base" = 0) :
    SExpr.evalF de fuel c xorEL = SExpr.evalF de fuel c xorECoh := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  exact xorE_agree de f c ht hb

/-- ★★★★★★★ **THE REDUCTION, PACKAGED: THREE SCALARS AND THE CALLEE'S ROW.**
    `ctlW ↦ w`, `w < dim`, `tOff ↦ 0`, `base ↦ 0` — nothing else about the point is used, and
    `d`, `W`, `dim`, the whole layout, the table `T` and the amplitude family stay symbolic. -/
theorem lookup_row_of_coh_row_of_offsets
    (de : DefEnv) (fuel dim w : Nat) (c : Ctx) (C : BaseCom dim)
    (hfuel : 0 < fuel) (hw : w < dim)
    (hctl : toN (c.lookupVar "ctlW") = w)
    (ht : c.lookupVar "tOff" = 0) (hb : c.lookupVar "base" = 0)
    (hcoh : specTriple lkCohReq de fuel c dim C) :
    specTriple lkLookupReq de fuel c dim (Com.useq (Com.embedU (BaseUCom.X w)) C) :=
  lookup_row_of_coh_row de fuel dim w c C hw
    (fun jy g j => by
      have hv : SExpr.evalF de fuel (ctxK c jy g j) (SExpr.var "ctlW") = c.lookupVar "ctlW" := by
        simp only [SExpr.evalF]; exact ctxK_ctlW c jy g j
      rw [hv, hctl])
    (fun jy g j => by
      rw [xorE_agree' de fuel (ctxK c jy g j) hfuel (by rw [ctxK_tOff, ht])
        (by rw [ctxK_base, hb])])
    hcoh

/-! ## §7 ★★★★★★ THE WHOLE HYPOTHESIS BUNDLE HAS A MODEL — AND THE REDUCTION REPROVES A KNOWN ROW

⚠⚠ **AN ANTI-VACUITY WITNESS MUST BE ABOUT THE WHOLE HYPOTHESIS.**  §7 exhibits a CONCRETE
`(de, fuel, dim, w, c, C)` satisfying `0 < fuel`, `w < dim`, `ctlW ↦ w`, `tOff ↦ 0`, `base ↦ 0`
**and** `specTriple lkCohReq …` — the last one PROVED, not assumed — and then shows the conclusion
the reduction yields at that model is `LookupD1Run.lookup_row_at_d1` on the nose.

★ THE CHANNEL IS THE REAL ONE.  `lkupTail` is `lkupC` with its leading `X(4)` removed, and
`lkupC_split` is `rfl` against `LookupD1.lkupC` — the `Option.get` of the actual
`elabAt … |>.toBaseCom`.  So `C` here is `unaryQROMCoh`'s own lowering at this point, not a
lookalike. -/

/-- `lkupC` minus its leading `X(ctlW)` — i.e. the CALLEE's channel. -/
noncomputable def lkupTail : BaseCom 6 :=
  Com.useq (Com.embedU (BaseUCom.CCX 4 0 1 : BaseUCom 6))
    (Com.useq (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 3))) Com.cskip)
      (Com.useq (Com.embedU (BaseUCom.CNOT 4 1))
        (Com.useq (Com.useq (Com.useq Com.cskip Com.cskip) (Com.embedU (BaseUCom.CNOT 1 2)))
          (Com.useq (Com.embedU (BaseUCom.CNOT 4 1)) (blockCom 6 1 4 0 5)))))

/-- ★★★★★★ **THE PROGRAM'S LOWERING *IS* `X(4)` THEN THE CALLEE'S** — `rfl`, against `lkupC`. -/
theorem lkupC_split : lkupC = Com.useq (Com.embedU (BaseUCom.X 4 : BaseUCom 6)) lkupTail := rfl

/-! ### the three scalars, at `LookupD1.ctxL` -/

theorem ctxL_ctlW : toN (ctxL.lookupVar "ctlW") = 4 := by
  show toN (((4 : Nat) : ℂ)) = 4
  exact toN_cast 4

theorem ctxL_tOff : ctxL.lookupVar "tOff" = 0 := rfl
theorem ctxL_base : ctxL.lookupVar "base" = 0 := rfl

/-- ⚠ **AND `ctxL` LEAVES `cb` UNBOUND, HENCE `0`.**  `unaryQROMCoh`'s own `ctlW < cb` conjunct is
    therefore FALSE at `ctxL`: §7 is a MODEL of the reduction's hypothesis bundle (which does not
    contain the callee's `requires`) and a re-proof of `lookup`'s row at a point `lookup`'s OWN
    `requires` DOES admit (`LookupD1.lkup_requires_holds_at_the_point`) — it is not a claim that
    `unaryQROMCoh` is being run at a point its `requires` admits. -/
theorem ctxL_leaves_cb_unbound :
    ctxL.lookupVar "cb" = 0 ∧ ctxL.lookupVar "ctlW" = ((4 : Nat) : ℂ) := ⟨rfl, rfl⟩

theorem ctxL_ctlW_at (jy : Nat) (g : ℕ → ℂ) (j : Nat) :
    toN (SExpr.evalF lkDefs 64 ((ctxAtL jy g).withVar "k" ((j : Nat) : ℂ)) (SExpr.var "ctlW"))
      = 4 := by
  have hv : SExpr.evalF lkDefs 64 ((ctxAtL jy g).withVar "k" ((j : Nat) : ℂ)) (SExpr.var "ctlW")
      = ctxL.lookupVar "ctlW" := by
    simp only [SExpr.evalF]; exact ctxK_ctlW ctxL jy g j
  rw [hv]; exact ctxL_ctlW

theorem ctxL_pos_at (jy : Nat) (g : ℕ → ℂ) (j : Nat) :
    toN (SExpr.evalF lkDefs 64 ((ctxAtL jy g).withVar "k" ((j : Nat) : ℂ)) xorEL)
      = toN (SExpr.evalF lkDefs 64 ((ctxAtL jy g).withVar "k" ((j : Nat) : ℂ)) xorECoh) := by
  have h := xorE_agree' lkDefs 64 ((ctxAtL jy g).withVar "k" ((j : Nat) : ℂ)) (by norm_num)
    (by exact ctxL_tOff) (by exact ctxL_base)
  rw [h]

/-! ### the callee's `assumes` state is the caller's, flipped -/

noncomputable def cohInL (jy : Nat) (g : ℕ → ℂ) : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ :=
  Ket.toVec lkDefs 64 (ctxAtL jy g) 6 (sumKet (.var "y") true)

theorem cohInL_eq (jy : Nat) (g : ℕ → ℂ) :
    uc_eval (BaseUCom.X 4 : BaseUCom 6) * inVecL jy g = cohInL jy g := by
  rw [inVecL_eq, lkupPreKet_pin]
  exact toVec_ctl_flip lkDefs 64 6 4 (ctxAtL jy g) (.var "y") (by norm_num) (ctxL_ctlW_at jy g)

theorem cohOutL_eq (jy : Nat) (g : ℕ → ℂ) :
    Ket.toVec lkDefs 64 (ctxAtL jy g) 6 (sumKet xorECoh true) = outVecL jy g := by
  rw [outVecL, lkupKet_pin]
  exact (toVec_sumKet_pos_congr lkDefs 64 6 (ctxAtL jy g) xorEL xorECoh true
    (ctxL_pos_at jy g)).symm

theorem lkCoh_restWires_at_ctxL (jy : Nat) (g : ℕ → ℂ) :
    restWires 6 (Ket.wires lkDefs 64 (ctxAtL jy g) (sumKet xorECoh true)) = [5] := by
  rw [← wires_sumKet_congr lkDefs 64 (ctxAtL jy g) xorEL xorECoh true]
  exact lkup_restWires jy g

/-- ★★★★★★ **THE CALLEE'S RESIDUAL, OFF THE CALLER'S** — no new circuit content: the whole
    program's run (`LookupD1Run.lookupResidual_holds`, against the REAL lowering) IS the callee's
    run on the flipped input. -/
theorem tail_residual (jy : Nat) (hjy : jy < 4) (g : ℕ → ℂ) :
    c_eval lkupTail (cohInL jy g * (cohInL jy g)ᴴ)
      = branchSum 6 (allMasks [5]) ((2 : ℂ)⁻¹ • (outVecL jy g * (outVecL jy g)ᴴ)) := by
  have h1 : c_eval lkupC (inVecL jy g * (inVecL jy g)ᴴ)
      = c_eval lkupTail (cohInL jy g * (cohInL jy g)ᴴ) := by
    rw [lkupC_split, FormalRV.Framework.BaseCom.c_eval_useq,
      cEval_embedU_pure 6 (BaseUCom.X 4) _, cohInL_eq]
  rw [← h1]
  exact lookupResidual_holds jy hjy g

/-- ★★★★★★★ **THE `unaryQROMCoh` ROW AT THE `d = 1` POINT, AGAINST THE CALLEE'S OWN CHANNEL** —
    a CLOSED `Prop`, no hypotheses.  ⚠ see `ctxL_leaves_cb_unbound` for what this does and does not
    say about `unaryQROMCoh`'s `requires`. -/
theorem lkCoh_row_at_ctxL_d1 : specTriple lkCohReq lkDefs 64 ctxL 6 lkupTail := by
  intro jy hjy g
  rw [lkup_ybound] at hjy
  refine satisfiesKetStab_of_branches lkDefs 64 (ctxAtL jy g) 6 (sumKet xorECoh true)
    (allMasks [5]) ((2 : ℂ)⁻¹ • (outVecL jy g * (outVecL jy g)ᴴ)) _ ?_ ?_ ?_
  · rw [lkCoh_restWires_at_ctxL jy g]; exact allMasks_sub [5]
  · exact tail_residual jy hjy g
  · show (allMasks [5]).length • ((2 : ℂ)⁻¹ • (outVecL jy g * (outVecL jy g)ᴴ))
        = Ket.toVec lkDefs 64 (ctxAtL jy g) 6 (sumKet xorECoh true)
          * (Ket.toVec lkDefs 64 (ctxAtL jy g) 6 (sumKet xorECoh true))ᴴ
    rw [allMasks_length, cohOutL_eq]
    show (2 ^ 1 : Nat) • _ = _
    rw [show (2 ^ 1 : Nat) = 2 from rfl]
    exact lkup_branch_core_always_exists _

/-- ★★★★★★ **THE MODEL OF THE WHOLE BUNDLE.**  Every conjunct of `lookup_row_of_coh_row_of_offsets`'
    hypothesis, at one concrete point, with the callee's row PROVED rather than assumed. -/
theorem lookup_row_of_coh_row_hypotheses_are_satisfiable :
    ∃ (de : DefEnv) (fuel dim w : Nat) (c : Ctx) (C : BaseCom dim),
      0 < fuel ∧ w < dim ∧ toN (c.lookupVar "ctlW") = w
        ∧ c.lookupVar "tOff" = 0 ∧ c.lookupVar "base" = 0
        ∧ specTriple lkCohReq de fuel c dim C :=
  ⟨lkDefs, 64, 6, 4, ctxL, lkupTail, by norm_num, by norm_num, ctxL_ctlW, ctxL_tOff, ctxL_base,
    lkCoh_row_at_ctxL_d1⟩

/-- ★★★★★★★ **THE CONTROL — `LookupD1Run.lookup_row_at_d1` REPROVED THROUGH THE GENERIC
    REDUCTION.**  Identical statement, and not one line of its circuit argument is repeated here:
    the only inputs are the callee's row and the three scalars.  ⚠ If the reduction were a
    lookalike this line would not close. -/
theorem lookup_row_at_d1_via_reduction : specTriple lkLookupReq lkDefs 64 ctxL 6 lkupC := by
  rw [lkupC_split]
  exact lookup_row_of_coh_row_of_offsets lkDefs 64 6 4 ctxL lkupTail (by norm_num) (by norm_num)
    ctxL_ctlW ctxL_tOff ctxL_base lkCoh_row_at_ctxL_d1

/-! ### §7b ★ THE CONTROL THAT THE `X(ctlW)` PREFIX IS LOAD-BEARING

⚠ A reduction that carried the `assumes` across a difference that did not exist would be worth
nothing.  The two `assumes` states are DIFFERENT states, and `toVec_ctl_flip` is what relates
them — not an identity. -/

/-- ★★★★★ **THE CTL BIT OF `wrapWL e b` IS `b`, GENERICALLY** — read off `basisOf_wrapWL`. -/
theorem basisOf_wrapWL_ctl_bit (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (b : Bool)
    (f : BasisFn) :
    basisOf de fuel c (wrapWL e b) f (toN (SExpr.evalF de fuel c (SExpr.var "ctlW"))) = b := by
  rw [basisOf_wrapWL]; exact update_eq _ _ _

theorem cohInL_supp_ctl (jy : Nat) (g : ℕ → ℂ) :
    BaseUCom.proj 4 6 true * cohInL jy g = cohInL jy g := by
  rw [cohInL, toVec_sumKet_nf]
  refine proj_true_map 6 4 (by norm_num) _ _ _ (fun j _ => ?_)
  rw [← ctxL_ctlW_at jy g j]
  exact basisOf_wrapWL_ctl_bit lkDefs 64 _ (.var "y") true _

/-- ★★ **THE TWO `assumes` ARE NOT THE SAME STATE** — `lookup`'s has the control at `|0⟩`,
    `unaryQROMCoh`'s at `|1⟩`, and at any non-zero amplitude family they differ.  So the `X(ctlW)`
    the reduction inserts is doing work. -/
theorem ctl_flip_is_observable (g : ℕ → ℂ) (hg : g 0 ≠ 0) : cohInL 0 g ≠ inVecL 0 g := by
  intro hcon
  have hA : BaseUCom.proj 4 6 true * inVecL 0 g = inVecL 0 g := by
    rw [← hcon]; exact cohInL_supp_ctl 0 g
  have hz : inVecL 0 g = 0 := by
    have hsplit : inVecL 0 g
        = BaseUCom.proj 4 6 false * (BaseUCom.proj 4 6 true * inVecL 0 g) := by
      rw [hA, inVecL_supp_ctl 0 g]
    rw [hsplit, ← Matrix.mul_assoc, projFT, Matrix.zero_mul]
  have e := inVecL_jy0_entry g
  rw [hz] at e
  exact hg (by simpa using e.symm)

theorem ctl_flip_is_observable_witness : cohInL 0 (fun _ => 1) ≠ inVecL 0 (fun _ => 1) :=
  ctl_flip_is_observable _ one_ne_zero

/-! ## §8 ⚠⚠ THE NEXT OBSTRUCTION, NAMED AND MEASURED — `unaryQROMCoh` ⟵ `unaryQROMSegCoh`

§5 turns `lookup` into `unaryQROMCoh` GENERICALLY.  `CohD2.lkCoh_row_at_d2_of_lkSeg_row` turns
`unaryQROMCoh` into `unaryQROMSegCoh` — but only AT `ctx2`, `dim = 10`, and the reason it cannot be
lifted the same way is **NOT** the assertions.  Those differ in two places, both of which the §3/§4
machinery already handles in kind:

  * `Writer.ketE (.var "u")` on the one-wire ctl band vs `Writer.ketConst true` — at `u = 1`,
    `writeBits [ctlW] 1 = setAt · ctlW true`, the same assignment;
  * `xorLow(W, y, u * T[…])` vs `xorLow(W, y, T[…])` — at `u = 1`, `evalF_app_congr` again.

⚠⚠⚠ **THE BLOCKER IS THE BINDER PREFIX, AND IT IS A `Ctx` QUESTION, NOT A CIRCUIT ONE.**
`unaryQROMSegCoh` opens `∀ y < 2^W . ∀ u < 2 . ∀α` and `unaryQROMCoh` opens `∀ y < 2^W . ∀α`, so
`underBinders` hands the two bodies contexts that differ by ONE binding — `segCtx_is_cohCtx_withVar`
proves that difference is EXACTLY a `Ctx.withVar "u"`, by `rfl`.  Transporting a `Ket.toVec` /
`Ket.wires` across it needs a congruence

    `c₁.lookupVar = c₂.lookupVar` (and the same `arrs`/`amps`/`regs`/`rbase`)
      ⟹ `SExpr.evalF de f c₁ e = SExpr.evalF de f c₂ e`

which **does not exist in this tree**.  `withVar_self_lookupVar` below shows the hypothesis of that
congruence IS available at the point it is needed (re-binding `u` to the value it already carries
does not change a single lookup), so the missing piece is precisely the induction over `SExpr` —
mutual and fuel-recursive — and nothing beyond it.  ⇒ ONE lemma, not a second circuit proof. -/

/-- the context `underBinders` hands `unaryQROMSegCoh`'s body. -/
noncomputable def segCtxAtG (c : Ctx) (jy ju : Nat) (g : ℕ → ℂ) : Ctx :=
  { ((c.withVar "y" ((jy : Nat) : ℂ)).withVar "u" ((ju : Nat) : ℂ)) with
      amps := ("α", g) :: ((c.withVar "y" ((jy : Nat) : ℂ)).withVar "u" ((ju : Nat) : ℂ)).amps }

/-- ★★★★★ **THE THREE-BINDER CONTEXT IS THE TWO-BINDER ONE PLUS ONE `withVar` — `rfl`.**
    ⚠ `withVar` touches only `vars`, and the `∀α` arm rebuilds `amps` afterwards, so the `u`
    binding really does sit OUTSIDE everything else the two blocks read. -/
theorem segCtx_is_cohCtx_withVar (c : Ctx) (jy ju : Nat) (g : ℕ → ℂ) :
    segCtxAtG c jy ju g = (ctxAtG c jy g).withVar "u" ((ju : Nat) : ℂ) := rfl

theorem segCtxAtG_ctxAt (jy ju : Nat) (g : ℕ → ℂ) :
    ListDriverLane.ctxAt jy ju g = segCtxAtG ListDriverLane.ctx2 jy ju g := rfl

/-- ★★★★★ **RE-BINDING A VARIABLE TO THE VALUE IT ALREADY HAS CHANGES NO LOOKUP.**  This is the
    hypothesis the missing congruence would need, and it is free. -/
theorem withVar_self_lookupVar (c : Ctx) (nm : String) :
    (c.withVar nm (c.lookupVar nm)).lookupVar = c.lookupVar := by
  funext s
  by_cases h : nm = s
  · subst h
    simp [Ctx.withVar, Ctx.lookupVar]
  · have hb : (nm == s) = false := by simpa using h
    simp [Ctx.withVar, Ctx.lookupVar, hb]

#print axioms lkLookupReqHere_is_the_corpus_req
#print axioms lkCohReqHere_is_the_corpus_req
#print axioms lkupPreKet_pin
#print axioms lkupKet_pin
#print axioms lkCohPre_pin
#print axioms lkCohKet_pin
#print axioms lkLookupPre_pin
#print axioms lkLookupKet_pin
#print axioms binders_agree
#print axioms wrapWL_isBasis
#print axioms ctxAtG_ctxL
#print axioms ctxK_cKL
#print axioms basisOf_wrapWL
#print axioms basisOf_wrapWL_pos_congr
#print axioms toVec_sumKet_nf
#print axioms toVec_ctl_flip
#print axioms toVec_sumKet_pos_congr
#print axioms wires_sumKet_congr
#print axioms lookup_row_of_coh_row
#print axioms ctxK_ctlW
#print axioms ctxK_tOff
#print axioms ctxK_base
#print axioms evalF_app_congr
#print axioms xorE_agree
#print axioms xorE_agree'
#print axioms lookup_row_of_coh_row_of_offsets
#print axioms lkupC_split
#print axioms ctxL_ctlW
#print axioms ctxL_leaves_cb_unbound
#print axioms cohInL_eq
#print axioms cohOutL_eq
#print axioms lkCoh_restWires_at_ctxL
#print axioms tail_residual
#print axioms lkCoh_row_at_ctxL_d1
#print axioms lookup_row_of_coh_row_hypotheses_are_satisfiable
#print axioms lookup_row_at_d1_via_reduction
#print axioms basisOf_wrapWL_ctl_bit
#print axioms cohInL_supp_ctl
#print axioms ctl_flip_is_observable
#print axioms ctl_flip_is_observable_witness
#print axioms segCtx_is_cohCtx_withVar
#print axioms segCtxAtG_ctxAt
#print axioms withVar_self_lookupVar

end FormalRV.QParamSpec.CorpusLookup.LookupGeneric
