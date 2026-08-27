/-
  FormalRV.QParamSpec.Corpus.Lookup.SegCohCtxCongr —
  ★★★★★★★ **`unaryQROMCoh` ⟵ `unaryQROMSegCoh`, GENERICALLY — AND THE `lookup` ROW WITH IT.**

  ## WHAT THIS FILE IS

  `unaryQROMSegCoh` opens `∀ y < 2^W . ∀ u < 2 . ∀α .` and `unaryQROMCoh` opens `∀ y < 2^W . ∀α .`,
  so `underBinders` hands the two bodies contexts differing by EXACTLY one `Ctx.withVar "u"`
  (`LookupGeneric.segCtx_is_cohCtx_withVar`, by `rfl`).  Carrying the obligation across that one
  difference is what `QParamCtxCongr` does; **this file is the Lookup lane's USE of it.**

  ★ The congruence family itself (§0–§4f as originally written here) was promoted to
  `FormalRV/QParamSpec/QParamCtxCongr.lean` — it mentions no corpus block and belongs beside
  `QParamMeaning.lean`.  Nothing below fixes `d`, `W`, `dim`, the layout, the table, the `DefEnv`
  or the fuel.

  `lkDefs_u_fresh` discharges the `DefEnv` side condition on `40_Lookup.prog`'s own seven
  `define`s, so `lkCoh_row_at_d2_via_generic : specTriple lkCohReq lkDefs 64 ctx2 10 lkSegC`
  carries NO hypothesis.  `generic_subsumes_CohD2` then inhabits `CohD2`'s own type, twice
  discharged — the control that this really does replace the point lemma.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamCtxCongr
import FormalRV.QParamSpec.Corpus.Lookup.LookupGeneric
import FormalRV.QParamSpec.Corpus.Lookup.SegCohD2Run

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-! ## §5 ★★★★★★★ `unaryQROMCoh` ⟵ `unaryQROMSegCoh`, GENERICALLY

⚠ THE TWO BLOCKS' BINDER PREFIXES DIFFER BY ONE `∀ u < 2`, so `underBinders` hands their bodies
contexts that differ by exactly one `Ctx.withVar "u"` — and §0–§4 is what carries an assertion
across that difference.  Nothing below fixes `d`, `W`, `dim`, the layout, the table, the `DefEnv`
or the fuel. -/

namespace FormalRV.QParamSpec.CorpusLookup.SegToCoh

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusLookup.LookupD1Run
open FormalRV.QParamSpec.CorpusLookup.LookupGeneric
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ### §5a THE SEGMENT BLOCK'S TWO ASSERTIONS, OFF THE PARSE -/

/-- `unaryQROMSegCoh` writes its control wire with a `ketE (.var "u")`, not a `ketConst`. -/
noncomputable def wrapWU (e ue : SExpr) : Writer :=
  Writer.tensor (coreW e) (Writer.ketE ue (Band.one .q (.var "ctlW")))

noncomputable def sumKetU (e ue : SExpr) : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k")) (Ket.w (wrapWU e ue)))

/-- the pos-value expression of `unaryQROMSegCoh`'s `ensures` — the `u *` factor is the only
    difference from `unaryQROMCoh`'s `xorECoh`. -/
noncomputable def xorESeg : SExpr :=
  SExpr.app "xorLow"
    [.var "W", .var "y",
     SExpr.mul (.var "u")
       (SExpr.idx "T" (SExpr.add (SExpr.add (.var "tOff") (.var "base")) (.var "k")))]

theorem lkSegPre_pin : lkSegReq.assumes = some { ket := sumKetU (.var "y") (.var "u") } := rfl
theorem lkSegKet_pin : lkSegReq.ensures = some { ket := sumKetU xorESeg (.var "u") } := rfl

/-- ⚠ **THE BINDER PREFIXES, PINNED** — the difference is exactly one `∀ u < 2`. -/
theorem lkSeg_binders_pin :
    lkSegReq.binders
      = [("y", some ((SExpr.lit 2).pow (.var "W"))), ("u", some (SExpr.lit 2)), ("α", none)] := rfl

theorem lkCoh_binders_pin :
    lkCohReq.binders = [("y", some ((SExpr.lit 2).pow (.var "W"))), ("α", none)] := rfl

theorem wrapWU_isBasis (e ue : SExpr) : isBasisWriter (wrapWU e ue) = true := rfl

/-! ### §5b THE CTL SLOT — a `ketE` at value `v` writes bit `Nat.testBit v 0` -/

theorem basisOf_wrapWU (de : DefEnv) (fuel : Nat) (c : Ctx) (e ue : SExpr) (f : BasisFn) :
    basisOf de fuel c (wrapWU e ue) f
      = update (basisOf de fuel c (coreW e) f)
          (toN (SExpr.evalF de fuel c (SExpr.var "ctlW")))
          (Nat.testBit (toN (SExpr.evalF de fuel c ue)) 0) := by
  show writeBits ((Band.one Space.q (SExpr.var "ctlW")).wires de fuel c)
      (toN (SExpr.evalF de fuel c ue)) (basisOf de fuel c (coreW e) f) = _
  show writeBits [0 + toN (SExpr.evalF de fuel c (SExpr.var "ctlW"))]
      (toN (SExpr.evalF de fuel c ue)) (basisOf de fuel c (coreW e) f) = _
  funext i
  simp only [writeBits, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil,
    setAt, update, Nat.zero_add, beq_iff_eq]

/-- the `coreW` half sees only the `toN` value of its pos expression — the `wrapWL` proof, at the
    core. -/
theorem basisOf_coreW_pos_congr (de : DefEnv) (fuel : Nat) (c : Ctx) (e1 e2 : SExpr) (f : BasisFn)
    (h : toN (SExpr.evalF de fuel c e1) = toN (SExpr.evalF de fuel c e2)) :
    basisOf de fuel c (coreW e1) f = basisOf de fuel c (coreW e2) f := by
  show basisOf de fuel c (Writer.ketConst false _)
      (basisOf de fuel c (Writer.ketE e1 posBandL)
        (basisOf de fuel c (Writer.ketE (SExpr.var "k") _) f)) = _
  show _ = basisOf de fuel c (Writer.ketConst false _)
      (basisOf de fuel c (Writer.ketE e2 posBandL)
        (basisOf de fuel c (Writer.ketE (SExpr.var "k") _) f))
  simp only [basisOf, h]

theorem toVec_sumKetU_nf (de : DefEnv) (fuel dim : Nat) (c : Ctx) (e ue : SExpr) :
    Ket.toVec de fuel c dim (sumKetU e ue)
      = ((List.range (toN (SExpr.evalF de fuel c ((SExpr.lit 2).pow (SExpr.var "d"))))).map
          (fun j =>
            (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) (SExpr.amp "α" (.var "k")) * 1)
              • f_to_vec dim
                  (basisOf de fuel (c.withVar "k" ((j : Nat) : ℂ)) (wrapWU e ue)
                    (fun _ => false)))).sum :=
  toVec_sumBasis de fuel c dim "k" _ "α" _ (wrapWU e ue) (wrapWU_isBasis e ue) _ rfl

/-- ★★★★★★ **THE `u = 1` SLICE, AT THE STATE LEVEL AND GENERICALLY.**  The segment block's ket
    denotes the coherent block's whenever (i) the ctl value's bit 0 is `b` and (ii) the two pos
    expressions agree as indices. -/
theorem toVec_sumKetU_eq_sumKet (de : DefEnv) (fuel dim : Nat) (c : Ctx) (e1 e2 ue : SExpr)
    (b : Bool)
    (hb : ∀ j : Nat,
      Nat.testBit (toN (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) ue)) 0 = b)
    (hpos : ∀ j : Nat, toN (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) e1)
      = toN (SExpr.evalF de fuel (c.withVar "k" ((j : Nat) : ℂ)) e2)) :
    Ket.toVec de fuel c dim (sumKetU e1 ue) = Ket.toVec de fuel c dim (sumKet e2 b) := by
  rw [toVec_sumKetU_nf, toVec_sumKet_nf]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [basisOf_wrapWU, basisOf_wrapWL, hb j, basisOf_coreW_pos_congr de fuel _ e1 e2 _ (hpos j)]

/-- ★★★★★ **…AND THEY NAME THE SAME WIRES, UNCONDITIONALLY** — `Writer.wires` reads BANDS, and the
    two ctl writers carry the SAME band. -/
theorem wires_sumKetU_eq_sumKet (de : DefEnv) (fuel : Nat) (c : Ctx) (e1 e2 ue : SExpr) (b : Bool) :
    Ket.wires de fuel c (sumKetU e1 ue) = Ket.wires de fuel c (sumKet e2 b) := rfl

/-! ### §5c THE FRESHNESS SIDE CONDITIONS — decidable, and decided -/

theorem sumKet_u_fresh (e : SExpr) (b : Bool) (he : FreshOff ["u"] e.varsOf) :
    FreshOff ["u"] (Ket.varsOf (sumKet e b)) := by
  intro s hs hm
  have hsu : s = "u" := by simpa using hs
  subst hsu
  simp only [sumKet, wrapWL, coreW, posBandL, Ket.varsOf, Writer.varsOf, Band.varsOf,
    SExpr.varsOf, List.append_assoc, List.mem_cons, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false, false_or] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | (exact absurd h (by decide))
    | (exact he "u" (by simp) h)

theorem xorECoh_u_fresh : FreshOff ["u"] xorECoh.varsOf := by
  intro s hs hm
  have hsu : s = "u" := by simpa using hs
  subst hsu
  revert hm
  simp [xorECoh, SExpr.varsOf]

theorem var_u_fresh (nm : String) (h : nm ≠ "u") : FreshOff ["u"] (SExpr.var nm).varsOf := by
  intro s hs hm
  have hsu : s = "u" := by simpa using hs
  subst hsu
  simp only [SExpr.varsOf, List.mem_singleton] at hm
  exact h hm.symm

/-! ### §5d ★★★★★★★ THE ROW -/

/-- ★★★★★★★ **`unaryQROMCoh`'s ROW IS `unaryQROMSegCoh`'s AT `u = 1` — AT EVERY POINT.**

⚠ THE TWO SIDE CONDITIONS ARE HONEST, AND NEITHER IS ABOUT THE CIRCUIT:
* `hde` — no `define` body in the environment mentions the segment block's own binder `u`.  It is
  DECIDABLE, and true of `40_Lookup.prog`'s own `lkDefs`.  Without it a `define` could read `u`
  and the coherent block's assertions would not be `u`-blind.
* `hfuel` — `xorLow(…)` is a `define` CALL, and at fuel `0` it evaluates to `0` on both sides,
  which would make the `ensures` agree for the wrong reason. -/
theorem lkCoh_row_of_lkSeg_row_generic
    (de : DefEnv) (fuel dim : Nat) (c : Ctx) (C : BaseCom dim)
    (hde : DefEnvFresh de ["u"]) (hfuel : 0 < fuel)
    (hseg : specTriple lkSegReq de fuel c dim C) :
    specTriple lkCohReq de fuel c dim C := by
  intro jy hjy g
  -- the segment row at `u = 1`
  have h2 : (1 : Nat) < toN (SExpr.evalF de fuel
      (c.withVar "y" ((jy : Nat) : ℂ)) (SExpr.lit 2)) := by
    have he : SExpr.evalF de fuel (c.withVar "y" ((jy : Nat) : ℂ)) (SExpr.lit 2) = ((2 : Nat) : ℂ) := by
      simp only [SExpr.evalF]
    rw [he, toN_cast]
    omega
  have hs := hseg jy hjy 1 h2 g
  -- the two contexts, and the ONE `withVar` between them
  set cohC : Ctx := ctxAtG c jy g with hcohC
  have hseg_ctx : segCtxAtG c jy 1 g = cohC.withVar "u" ((1 : Nat) : ℂ) :=
    segCtx_is_cohCtx_withVar c jy 1 g
  set segC : Ctx := cohC.withVar "u" ((1 : Nat) : ℂ) with hsegC
  -- (1) the segment context reads `u` as `1`, at every `k`
  have hu : ∀ j : Nat, SExpr.evalF de fuel (segC.withVar "k" ((j : Nat) : ℂ)) (SExpr.var "u")
      = ((1 : Nat) : ℂ) := by
    intro j
    simp only [SExpr.evalF, hsegC]
    rw [lookupVar_withVar, if_neg (by decide), lookupVar_withVar, if_pos rfl]
  have hubit : ∀ j : Nat,
      Nat.testBit (toN (SExpr.evalF de fuel (segC.withVar "k" ((j : Nat) : ℂ)) (SExpr.var "u"))) 0
        = true := by
    intro j; rw [hu j, toN_cast]; decide
  -- (2) the two `ensures` pos expressions agree at `u = 1`
  have hpos : ∀ j : Nat, toN (SExpr.evalF de fuel (segC.withVar "k" ((j : Nat) : ℂ)) xorESeg)
      = toN (SExpr.evalF de fuel (segC.withVar "k" ((j : Nat) : ℂ)) xorECoh) := by
    intro j
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hstep : SExpr.evalF de (f + 1) (segC.withVar "k" ((j : Nat) : ℂ)) xorESeg
        = SExpr.evalF de (f + 1) (segC.withVar "k" ((j : Nat) : ℂ)) xorECoh := by
      refine evalF_app_congr de f _ "xorLow" _ _ ?_
      have huf : SExpr.evalF de f (segC.withVar "k" ((j : Nat) : ℂ)) (SExpr.var "u")
          = ((1 : Nat) : ℂ) := by
        simp only [SExpr.evalF, hsegC]
        rw [lookupVar_withVar, if_neg (by decide), lookupVar_withVar, if_pos rfl]
      simp only [xorESeg, xorECoh, List.map_cons, List.map_nil, SExpr.evalF, huf,
        Nat.cast_one, one_mul]
    rw [hstep]
  -- (3) the `u = 1` slice, at `segC`
  have hpreV : Ket.toVec de fuel segC dim (sumKetU (.var "y") (.var "u"))
      = Ket.toVec de fuel segC dim (sumKet (.var "y") true) :=
    toVec_sumKetU_eq_sumKet de fuel dim segC (.var "y") (.var "y") (.var "u") true hubit
      (fun _ => rfl)
  have houtV : Ket.toVec de fuel segC dim (sumKetU xorESeg (.var "u"))
      = Ket.toVec de fuel segC dim (sumKet xorECoh true) :=
    toVec_sumKetU_eq_sumKet de fuel dim segC xorESeg xorECoh (.var "u") true hubit hpos
  have houtW : Ket.wires de fuel segC (sumKetU xorESeg (.var "u"))
      = Ket.wires de fuel segC (sumKet xorECoh true) :=
    wires_sumKetU_eq_sumKet de fuel segC xorESeg xorECoh (.var "u") true
  have hs2 : satisfiesKetStab de fuel segC dim (sumKet xorECoh true)
      (c_eval C (Ket.toVec de fuel segC dim (sumKet (.var "y") true)
        * (Ket.toVec de fuel segC dim (sumKet (.var "y") true))ᴴ)) := by
    have hs' : satisfiesKetStab de fuel segC dim (sumKetU xorESeg (.var "u"))
        (c_eval C (Ket.toVec de fuel segC dim (sumKetU (.var "y") (.var "u"))
          * (Ket.toVec de fuel segC dim (sumKetU (.var "y") (.var "u")))ᴴ)) := by
      rw [← hseg_ctx]; exact hs
    rw [hpreV] at hs'
    show forgetRest dim (restWires dim (Ket.wires de fuel segC (sumKet xorECoh true))) _
        = forgetRest dim (restWires dim (Ket.wires de fuel segC (sumKet xorECoh true))) _
    rw [← houtW, ← houtV]
    exact hs'
  -- (4) …and off the `u` binding, by the context congruence
  have hagree : CtxAgreeOff ["u"] segC cohC := by
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    intro s hs
    rw [hsegC, lookupVar_withVar, if_neg]
    intro hcon
    exact hs (by simp [← hcon])
  have hfy : FreshOff ["u"] (Ket.varsOf (sumKet (.var "y") true)) :=
    sumKet_u_fresh _ true (var_u_fresh "y" (by decide))
  have hfo : FreshOff ["u"] (Ket.varsOf (sumKet xorECoh true)) :=
    sumKet_u_fresh _ true xorECoh_u_fresh
  have hpreC : Ket.toVec de fuel segC dim (sumKet (.var "y") true)
      = Ket.toVec de fuel cohC dim (sumKet (.var "y") true) :=
    ket_toVec_congr de ["u"] hde fuel dim (sumKet (.var "y") true) hfy segC cohC hagree
  rw [hpreC] at hs2
  exact (satisfiesKetStab_congr de ["u"] hde fuel dim (sumKet xorECoh true) hfo segC cohC
    hagree _).mp hs2

end FormalRV.QParamSpec.CorpusLookup.SegToCoh

/-! ## §6 ★★★★★★ ANTI-VACUITY — THE WHOLE HYPOTHESIS BUNDLE HAS A MODEL, AND THE ROW IS CLOSED

⚠⚠ A reduction whose hypotheses no point satisfies is worth nothing.  §6 discharges BOTH side
conditions at the corpus's own environment and then produces a **CLOSED `Prop`**: the segment row
at `d = 2` is PROVED (`SegCohD2Run.unaryQROMSegCoh_row_at_d2`), so `unaryQROMCoh`'s row at that
point follows with no hypothesis and no new circuit content. -/

namespace FormalRV.QParamSpec.CorpusLookup.SegToCoh

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.Framework

/-- ✅ **`40_Lookup.prog`'s OWN `define` TABLE NEVER MENTIONS `u`** — the seven bodies use
    `e k n x b s m ss ps sl off j rows wd` and the array `T`, and nothing else. -/
theorem lkDefs_u_fresh : DefEnvFresh lkDefs ["u"] := by
  intro p hp s hs
  have hsu : s = "u" := by simpa using hs
  subst hsu
  simp only [lkDefs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SExpr.varsOf]

/-- ★★★★★★★ **THE `unaryQROMCoh` ROW AT `d = 2`, CLOSED.**  No hypothesis, no numerics: the
    segment row is a theorem and this file's reduction is the only thing added. -/
theorem lkCoh_row_at_d2_via_generic :
    specTriple lkCohReq lkDefs 64 ctx2 10 SegCohD2.lkSegC :=
  lkCoh_row_of_lkSeg_row_generic lkDefs 64 10 ctx2 SegCohD2.lkSegC
    lkDefs_u_fresh (by norm_num) SegCohD2Run.unaryQROMSegCoh_row_at_d2

/-- ★ **THE CONTROL — THE GENERIC REDUCTION INHABITS `CohD2.lkCoh_row_at_d2_of_lkSeg_row`'s OWN
    TYPE.**  The two `example`s below are the same statement, discharged twice: once by the point
    lemma this file replaces, once by the generic one. -/
theorem generic_subsumes_CohD2 (C : BaseCom 10)
    (h : specTriple lkSegReq lkDefs 64 ctx2 10 C) :
    specTriple lkCohReq lkDefs 64 ctx2 10 C :=
  lkCoh_row_of_lkSeg_row_generic lkDefs 64 10 ctx2 C lkDefs_u_fresh (by norm_num) h

example : ∀ (C : BaseCom 10), specTriple lkSegReq lkDefs 64 ctx2 10 C →
    specTriple lkCohReq lkDefs 64 ctx2 10 C := CohD2.lkCoh_row_at_d2_of_lkSeg_row

example : ∀ (C : BaseCom 10), specTriple lkSegReq lkDefs 64 ctx2 10 C →
    specTriple lkCohReq lkDefs 64 ctx2 10 C := generic_subsumes_CohD2

/-! ### §6a ★★★★★★★ …AND THE WHOLE `lookup` ROW, IN ONE COMPOSITION

`LookupGeneric.lookup_row_of_coh_row_of_offsets` already turns `lookup` into `unaryQROMCoh`
generically (three scalars of the caller's `Ctx` and the `X(ctlW)` prefix).  Chaining it with §5
collapses the corpus's THREE Lookup rows into ONE obligation — `unaryQROMSegCoh`'s. -/

/-- ★★★★★★★ **`lookup` ⟸ `unaryQROMSegCoh`, GENERICALLY** — no numeral for `d`, `W`, `dim`, the
    layout or the table anywhere in the statement. -/
theorem lookup_row_of_lkSeg_row_generic
    (de : DefEnv) (fuel dim w : Nat) (c : Ctx) (C : BaseCom dim)
    (hde : DefEnvFresh de ["u"]) (hfuel : 0 < fuel) (hw : w < dim)
    (hctl : toN (c.lookupVar "ctlW") = w)
    (ht : c.lookupVar "tOff" = 0) (hb : c.lookupVar "base" = 0)
    (hseg : specTriple lkSegReq de fuel c dim C) :
    specTriple lkLookupReq de fuel c dim (Com.useq (Com.embedU (BaseUCom.X w)) C) :=
  LookupGeneric.lookup_row_of_coh_row_of_offsets de fuel dim w c C hfuel hw hctl ht hb
    (lkCoh_row_of_lkSeg_row_generic de fuel dim c C hde hfuel hseg)

/-- ⚠ **THE `u` BINDER IS LOAD-BEARING, NOT DECORATIVE** — the segment block's control wire
    carries bit `0` of `u`'s value, so the `ju = 1` instantiation is doing work.  (Compare
    `LookupGeneric.ctl_flip_is_observable`, which refutes the same thing for the `X(ctlW)`
    prefix.) -/
theorem ctl_bit_reads_u (de : DefEnv) (fuel : Nat) (c : Ctx) (e ue : SExpr) (f : BasisFn) :
    basisOf de fuel c (wrapWU e ue) f (toN (SExpr.evalF de fuel c (SExpr.var "ctlW")))
      = Nat.testBit (toN (SExpr.evalF de fuel c ue)) 0 := by
  rw [basisOf_wrapWU]; exact update_eq _ _ _

end FormalRV.QParamSpec.CorpusLookup.SegToCoh

/-! ## §7 THE AXIOM AUDIT -/

section AxiomAudit
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.CorpusLookup.SegToCoh
#print axioms lkSegPre_pin
#print axioms lkSegKet_pin
#print axioms lkSeg_binders_pin
#print axioms lkCoh_binders_pin
#print axioms basisOf_wrapWU
#print axioms basisOf_coreW_pos_congr
#print axioms toVec_sumKetU_eq_sumKet
#print axioms wires_sumKetU_eq_sumKet
#print axioms lkCoh_row_of_lkSeg_row_generic
#print axioms lkDefs_u_fresh
#print axioms lkCoh_row_at_d2_via_generic
#print axioms generic_subsumes_CohD2
#print axioms lookup_row_of_lkSeg_row_generic
#print axioms ctl_bit_reads_u
end AxiomAudit
