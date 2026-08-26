/-
  FormalRV.QParamSpec.Corpus.Lookup.SegCohCtxCongr —
  ★★★★★★★ **`SExpr.evalF` IS A CONGRUENCE IN ITS `Ctx`, AND THE `unaryQROMCoh` ROW FOLLOWS.**

  ## WHAT WAS MISSING

  `LookupGeneric` §8 localised the last obstruction of the Lookup lane to ONE absent lemma.
  `unaryQROMSegCoh` opens `∀ y < 2^W . ∀ u < 2 . ∀α .` and `unaryQROMCoh` opens
  `∀ y < 2^W . ∀α .`, so `underBinders` hands the two bodies contexts differing by EXACTLY one
  `Ctx.withVar "u"` (`LookupGeneric.segCtx_is_cohCtx_withVar`, by `rfl`).  Transporting a
  `Ket.toVec` / `Ket.wires` / `SProp'.holds` / `specTriple` across that difference needed a
  congruence for `SExpr.evalF` in its `Ctx` — and there was none in the tree.

  ## §0–§4f — THE CONGRUENCE FAMILY (GENERIC; NOTHING BELOW MENTIONS LOOKUP)

  ⚠⚠ `SExpr` is a NESTED inductive (`app (f : String) (args : List SExpr)`), so `induction e`
  REFUSES it: *"the `induction` tactic does not support the type `SExpr` because it is a nested
  inductive type."*  §0 builds the eliminator once (`SExpr.recAll`, `motive_2 := ∀ x ∈ l, motive x`)
  and everything after uses it.

  ⚠⚠ `SExpr.evalF` is compiled by WELL-FOUNDED recursion, so it does not reduce by `rfl`; every
  arm below goes through `simp only [SExpr.evalF]`.  The recursion is on `(fuel, e)`, so §3 is
  an OUTER induction on `fuel` with `evalF_congr_step` supplying the one structural pass — the
  `.app` / `.appFun` arms (the only fuel-consuming ones) are hypotheses of the step and are
  discharged from the fuel IH.

  ★ **THE STATEMENT IS RELATIVE TO A NAME SET `S`, AND `S = []` IS THE HYPOTHESIS-FREE FORM.**
  `evalF_ctx_congr` (the lemma §8 asked for) is `evalF_congr_off` at `S = []`: contexts equal in
  `lookupVar` (as FUNCTIONS), `arrs`, `amps`, `regs`, `rbase` evaluate every expression alike, with
  NO syntactic side condition.  The general `S` form additionally crosses a DISAGREEMENT at the
  names in `S`, at the price of two decidable freshness conditions — one on the expression, one on
  the `DefEnv`.  The `DefEnv` condition is not decoration: `defEnvFresh_is_refutable` exhibits a
  `define` that reads the name, and the congruence must not cross it.

  ⚠ `rbase` IS load-bearing (`Band.wires` reads `c.recBase`) even though `SExpr.evalF` never reads
  it; it is in `CtxAgreeOff` because the band layer needs it.

  §4 lifts the congruence, in order, to `Band.wires`, `Writer.wires` / `Writer.denote` /
  `Writer.proj` / `basisOf`, `Ket.wires` / `Ket.denote` / `Ket.toVec`, `Assertion.toVec` /
  `Assertion.wires`, `satisfiesKetStab`, `satisfiesWriter`, `SProp'.holds`, `underBinders` and
  finally **`specTriple` ITSELF** (`specTriple_congr`) and `SpecBlock.pre` (`specPre_congr`).

  ## §5–§6 — THE USE: `unaryQROMCoh` ⟵ `unaryQROMSegCoh`, GENERICALLY

  `lkCoh_row_of_lkSeg_row_generic` replaces `CohD2.lkCoh_row_at_d2_of_lkSeg_row`, which held only
  at `ctx2`, `dim = 10`.  It is generic in `d`, `W`, `dim`, the layout, the table `T`, the
  amplitude family, the `DefEnv`, the fuel, the caller's `Ctx` and the channel.  The two blocks'
  assertions differ in exactly two places and both are handled here:

    * `Writer.ketE (.var "u")` vs `Writer.ketConst true` on the ONE-wire ctl band — at `u = 1`,
      `writeBits [ctlW] 1` writes `Nat.testBit 1 0 = true`, the same assignment (`basisOf_wrapWU`);
    * `xorLow(W, y, u * T[…])` vs `xorLow(W, y, T[…])` — at `u = 1`, `evalF_app_congr` and
      `one_mul`.  ⚠ ONE unit of fuel is genuinely needed: at fuel `0` a `define` CALL evaluates to
      `0` on BOTH sides and the `ensures` would agree for the wrong reason.

  ⚠⚠ **THE BOUND IS KEPT.**  The `∀ y < 2^W` bound of the conclusion is fed straight into the
  segment row's own first binder; nothing is introduced with `_`.

  ★★★★★★ **§6 IS A CLOSED `Prop`, NOT A MODEL SKETCH.**  `SegCohD2Run.unaryQROMSegCoh_row_at_d2`
  is PROVED, and `lkDefs_u_fresh` discharges the `DefEnv` side condition on `40_Lookup.prog`'s own
  seven `define`s — so `lkCoh_row_at_d2_via_generic : specTriple lkCohReq lkDefs 64 ctx2 10 lkSegC`
  carries NO hypothesis.  `generic_subsumes_CohD2` then inhabits `CohD2`'s own type, twice
  discharged, which is the control that this really does replace the point lemma.

  No `sorry`, no `axiom`, no `native_decide`.

  ⚠ **INTENDED SPLIT WHEN THIS LANDS.**  §0–§4f mention nothing of Lookup and belong beside
  `QParamMeaning.lean` (suggested `FormalRV/QParamSpec/QParamCtxCongr.lean`, importing
  `FormalRV.QParamSpec.QParamMeaning`); §5–§6 stay here.  They are in one file only so that the
  whole thing could be compiled and axiom-audited as a unit.
-/
import FormalRV.QParamSpec.Corpus.Lookup.LookupGeneric
import FormalRV.QParamSpec.Corpus.Lookup.SegCohD2Run

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpec.QParamSpec

/-! ## §0 THE ELIMINATOR -/

@[elab_as_elim]
theorem SExpr.recAll {motive : SExpr → Prop}
    (var : ∀ s, motive (.var s))
    (lit : ∀ n, motive (.lit n))
    (neg : ∀ a, motive a → motive a.neg)
    (add : ∀ a b, motive a → motive b → motive (a.add b))
    (sub : ∀ a b, motive a → motive b → motive (a.sub b))
    (mul : ∀ a b, motive a → motive b → motive (a.mul b))
    (div : ∀ a b, motive a → motive b → motive (a.div b))
    (fdiv : ∀ a b, motive a → motive b → motive (a.fdiv b))
    (mod : ∀ a b, motive a → motive b → motive (a.mod b))
    (pow : ∀ a b, motive a → motive b → motive (a.pow b))
    (shr : ∀ a b, motive a → motive b → motive (a.shr b))
    (max : ∀ a b, motive a → motive b → motive (a.max b))
    (min : ∀ a b, motive a → motive b → motive (a.min b))
    (xor : ∀ a b, motive a → motive b → motive (a.xor b))
    (sum : ∀ v bd bo, motive bd → motive bo → motive (SExpr.sum v bd bo))
    (prod : ∀ v bd bo, motive bd → motive bo → motive (SExpr.prod v bd bo))
    (sqrt : ∀ a, motive a → motive a.sqrt)
    (log2 : ∀ a, motive a → motive a.log2)
    (exp : ∀ a, motive a → motive a.exp)
    (sin : ∀ a, motive a → motive a.sin)
    (cos : ∀ a, motive a → motive a.cos)
    (pi : motive .pi)
    (isqrt : ∀ a, motive a → motive a.isqrt)
    (ilog2 : ∀ a, motive a → motive a.ilog2)
    (floorE : ∀ a, motive a → motive a.floorE)
    (omega : ∀ k n, motive k → motive n → motive (k.omega n))
    (iota : motive .iota)
    (idx : ∀ nm i, motive i → motive (SExpr.idx nm i))
    (amp : ∀ nm i, motive i → motive (SExpr.amp nm i))
    (app : ∀ f as, (∀ x ∈ as, motive x) → motive (SExpr.app f as))
    (appFun : ∀ f as x, (∀ y ∈ as, motive y) → motive x → motive (SExpr.appFun f as x))
    (bandRead : ∀ sp lo hi st, motive lo → motive hi → motive st →
      motive (SExpr.bandRead sp lo hi st))
    (iteCmp : ∀ op l r a b, motive l → motive r → motive a → motive b →
      motive (SExpr.iteCmp op l r a b)) :
    ∀ e, motive e := by
  intro e
  refine SExpr.rec (motive_1 := motive) (motive_2 := fun l => ∀ x ∈ l, motive x)
    var lit neg add sub mul div fdiv mod pow shr max min xor sum prod
    sqrt log2 exp sin cos pi isqrt ilog2 floorE omega iota idx amp app appFun bandRead iteCmp
    ?_ ?_ e
  · intro x hx; simp at hx
  · intro hd tl ihd ihtl x hx
    rcases List.mem_cons.mp hx with h | h
    · exact h ▸ ihd
    · exact ihtl x h

/-! ## §1 THE VARIABLE NAMES AN EXPRESSION MENTIONS — conservative, binder-blind -/

def SExpr.varsOf : SExpr → List String
  | .var s => [s]
  | .lit _ => []
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a | .isqrt a | .ilog2 a | .floorE a =>
      a.varsOf
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b | .pow a b | .shr a b
  | .max a b | .min a b | .xor a b | .omega a b => a.varsOf ++ b.varsOf
  | .sum v bd bo | .prod v bd bo => v :: (bd.varsOf ++ bo.varsOf)
  | .pi | .iota => []
  | .idx _ i | .amp _ i => i.varsOf
  | .app _ as => (as.map SExpr.varsOf).flatten
  | .appFun _ as x => (as.map SExpr.varsOf).flatten ++ x.varsOf
  | .bandRead _ lo hi st => lo.varsOf ++ hi.varsOf ++ st.varsOf
  | .iteCmp _ l r a b => l.varsOf ++ r.varsOf ++ a.varsOf ++ b.varsOf

namespace CtxCongr

/-- `S` is disjoint from the name list `vs`. -/
def FreshOff (S vs : List String) : Prop := ∀ s ∈ S, s ∉ vs

instance FreshOff.decidable (S vs : List String) : Decidable (FreshOff S vs) := by
  unfold FreshOff; infer_instance

theorem FreshOff.nil (vs : List String) : FreshOff [] vs := by intro s hs; simp at hs

theorem FreshOff.appL {S A B : List String} (h : FreshOff S (A ++ B)) : FreshOff S A := by
  intro s hs hm; exact h s hs (List.mem_append_left _ hm)

theorem FreshOff.appR {S A B : List String} (h : FreshOff S (A ++ B)) : FreshOff S B := by
  intro s hs hm; exact h s hs (List.mem_append_right _ hm)

theorem FreshOff.consR {S : List String} {a : String} {vs : List String}
    (h : FreshOff S (a :: vs)) : FreshOff S vs := by
  intro s hs hm; exact h s hs (List.mem_cons_of_mem _ hm)

theorem FreshOff.ofMap {S : List String} {as : List SExpr} {a : SExpr}
    (h : FreshOff S ((as.map SExpr.varsOf).flatten)) (ha : a ∈ as) : FreshOff S a.varsOf := by
  intro s hs hm
  refine h s hs ?_
  simp only [List.mem_flatten, List.mem_map]
  exact ⟨a.varsOf, ⟨a, ha, rfl⟩, hm⟩

/-! ## §2 CONTEXT AGREEMENT -/

structure CtxAgreeOff (S : List String) (c1 c2 : Ctx) : Prop where
  vars  : ∀ s, s ∉ S → c1.lookupVar s = c2.lookupVar s
  arrs  : c1.arrs = c2.arrs
  amps  : c1.amps = c2.amps
  regs  : c1.regs = c2.regs
  rbase : c1.rbase = c2.rbase

theorem CtxAgreeOff.lookupArr {S : List String} {c1 c2 : Ctx} (h : CtxAgreeOff S c1 c2) :
    c1.lookupArr = c2.lookupArr := by
  funext s; simp only [Ctx.lookupArr, h.arrs]

theorem CtxAgreeOff.lookupAmp {S : List String} {c1 c2 : Ctx} (h : CtxAgreeOff S c1 c2) :
    c1.lookupAmp = c2.lookupAmp := by
  funext s; simp only [Ctx.lookupAmp, h.amps]

theorem lookupVar_withVar (c : Ctx) (nm : String) (v : ℂ) (s : String) :
    (c.withVar nm v).lookupVar s = if nm = s then v else c.lookupVar s := by
  by_cases h : nm = s
  · subst h; simp [Ctx.withVar, Ctx.lookupVar]
  · have hb : (nm == s) = false := by simpa using h
    simp [Ctx.withVar, Ctx.lookupVar, hb, h]

theorem CtxAgreeOff.withVar {S : List String} {c1 c2 : Ctx} (h : CtxAgreeOff S c1 c2)
    (nm : String) (v : ℂ) : CtxAgreeOff S (c1.withVar nm v) (c2.withVar nm v) where
  vars := by
    intro s hs
    rw [lookupVar_withVar, lookupVar_withVar]
    by_cases hn : nm = s
    · simp [hn]
    · simp [hn, h.vars s hs]
  arrs := h.arrs
  amps := h.amps
  regs := h.regs
  rbase := h.rbase

theorem CtxAgreeOff.withAmp {S : List String} {c1 c2 : Ctx} (h : CtxAgreeOff S c1 c2)
    (a : String) (g : ℕ → ℂ) :
    CtxAgreeOff S { c1 with amps := (a, g) :: c1.amps } { c2 with amps := (a, g) :: c2.amps } where
  vars := h.vars
  arrs := h.arrs
  amps := by simp only [h.amps]
  regs := h.regs
  rbase := h.rbase

theorem lookupVar_prepend_congr (c1 c2 : Ctx) (pre : List (String × ℂ)) (s : String)
    (h : c1.lookupVar s = c2.lookupVar s) :
    ({ c1 with vars := pre ++ c1.vars } : Ctx).lookupVar s
      = ({ c2 with vars := pre ++ c2.vars } : Ctx).lookupVar s := by
  induction pre with
  | nil => simpa [Ctx.lookupVar] using h
  | cons p t ih =>
      cases hp : (p.1 == s) with
      | true => simp [Ctx.lookupVar, hp]
      | false => simpa [Ctx.lookupVar, hp] using ih

theorem CtxAgreeOff.prependVars {S : List String} {c1 c2 : Ctx} (h : CtxAgreeOff S c1 c2)
    (pre : List (String × ℂ)) :
    CtxAgreeOff S { c1 with vars := pre ++ c1.vars } { c2 with vars := pre ++ c2.vars } where
  vars := fun s hs => lookupVar_prepend_congr c1 c2 pre s (h.vars s hs)
  arrs := h.arrs
  amps := h.amps
  regs := h.regs
  rbase := h.rbase

/-! ## §3 THE INDUCTION — one fuel level, with the two fuel-consuming arms supplied -/

theorem evalF_congr_step (de : DefEnv) (S : List String) (fuel : Nat)
    (happ : ∀ (nm : String) (as : List SExpr), FreshOff S (SExpr.app nm as).varsOf →
      ∀ c1 c2 : Ctx, CtxAgreeOff S c1 c2 →
        SExpr.evalF de fuel c1 (.app nm as) = SExpr.evalF de fuel c2 (.app nm as))
    (happF : ∀ (nm : String) (as : List SExpr) (x : SExpr),
      FreshOff S (SExpr.appFun nm as x).varsOf →
      ∀ c1 c2 : Ctx, CtxAgreeOff S c1 c2 →
        SExpr.evalF de fuel c1 (.appFun nm as x) = SExpr.evalF de fuel c2 (.appFun nm as x)) :
    ∀ e : SExpr, FreshOff S e.varsOf → ∀ c1 c2 : Ctx, CtxAgreeOff S c1 c2 →
      SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e := by
  intro e
  induction e using SExpr.recAll with
  | var s =>
      intro hf c1 c2 h
      simp only [SExpr.evalF]
      exact h.vars s (fun hm => hf s hm (by simp [SExpr.varsOf]))
  | lit n => intro _ _ _ _; simp only [SExpr.evalF]
  | pi => intro _ _ _ _; simp only [SExpr.evalF]
  | iota => intro _ _ _ _; simp only [SExpr.evalF]
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
  | isqrt a ih | ilog2 a ih | floorE a ih =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      simp only [SExpr.evalF, ih hf c1 c2 h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      simp only [SExpr.evalF, iha hf.appL c1 c2 h, ihb hf.appR c1 c2 h]
  | idx nm i ih =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      simp only [SExpr.evalF, ih hf c1 c2 h, h.lookupArr]
  | amp nm i ih =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      simp only [SExpr.evalF, ih hf c1 c2 h, h.lookupAmp]
  | bandRead sp lo hi st ihlo ihhi ihst =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      simp only [SExpr.evalF, ihlo hf.appL.appL c1 c2 h, ihhi hf.appL.appR c1 c2 h,
        ihst hf.appR c1 c2 h, h.regs, h.rbase]
  | iteCmp op l r a b ihl ihr iha ihb =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      simp only [SExpr.evalF, ihl hf.appL.appL.appL c1 c2 h, ihr hf.appL.appL.appR c1 c2 h,
        iha hf.appL.appR c1 c2 h, ihb hf.appR c1 c2 h]
  | sum v bd bo ihbd ihbo =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      have hf' := hf.consR
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z => ihbo hf'.appR _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf'.appL c1 c2 h, hbo]
  | prod v bd bo ihbd ihbo =>
      intro hf c1 c2 h
      simp only [SExpr.varsOf] at hf
      have hf' := hf.consR
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z => ihbo hf'.appR _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf'.appL c1 c2 h, hbo]
  | app f as _ => exact happ f as
  | appFun f as x _ _ => exact happF f as x

/-- every `define` body in `de` avoids `S`. -/
def DefEnvFresh (de : DefEnv) (S : List String) : Prop :=
  ∀ p ∈ de, FreshOff S (SExpr.varsOf p.2.body)

instance DefEnvFresh.decidable (de : DefEnv) (S : List String) : Decidable (DefEnvFresh de S) := by
  unfold DefEnvFresh; infer_instance

theorem evalF_congr_off (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) :
    ∀ (fuel : Nat) (e : SExpr), FreshOff S e.varsOf →
      ∀ c1 c2 : Ctx, CtxAgreeOff S c1 c2 →
        SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e := by
  intro fuel
  induction fuel with
  | zero =>
      refine evalF_congr_step de S 0 ?_ ?_
      · intro nm as _ c1 c2 _; simp only [SExpr.evalF]
      · intro nm as x _ c1 c2 _; simp only [SExpr.evalF]
  | succ f ihf =>
      refine evalF_congr_step de S (f + 1) ?_ ?_
      · intro nm as hf c1 c2 h
        simp only [SExpr.varsOf] at hf
        have hvals : as.map (fun a => SExpr.evalF de f c1 a)
            = as.map (fun a => SExpr.evalF de f c2 a) :=
          List.map_congr_left (fun a ha => ihf a (FreshOff.ofMap hf ha) c1 c2 h)
        simp only [SExpr.evalF]
        cases hfind : List.find? (fun p => p.1 == nm) de with
        | none => rfl
        | some pd =>
            obtain ⟨nm', d⟩ := pd
            exact ihf d.body (hde _ (List.mem_of_find?_eq_some hfind)) _ _
              (by rw [hvals]; exact h.prependVars _)
      · intro nm as x hf c1 c2 h
        simp only [SExpr.varsOf] at hf
        have hvals : as.map (fun a => SExpr.evalF de f c1 a)
            = as.map (fun a => SExpr.evalF de f c2 a) :=
          List.map_congr_left (fun a ha => ihf a (FreshOff.ofMap hf.appL ha) c1 c2 h)
        have hx : SExpr.evalF de f c1 x = SExpr.evalF de f c2 x := ihf x hf.appR c1 c2 h
        simp only [SExpr.evalF]
        cases hfind : List.find? (fun p => p.1 == nm) de with
        | none => rfl
        | some pd =>
            obtain ⟨nm', d⟩ := pd
            exact ihf d.body (hde _ (List.mem_of_find?_eq_some hfind)) _ _
              (by rw [hvals, hx]; exact h.prependVars _)

/-! ## §3b THE FULL-AGREEMENT SPECIALISATION — `S = []`, no syntactic side condition -/

/-- the two contexts agree on EVERY name. -/
abbrev CtxAgree (c1 c2 : Ctx) : Prop := CtxAgreeOff [] c1 c2

theorem CtxAgree.mk' {c1 c2 : Ctx} (hv : c1.lookupVar = c2.lookupVar) (ha : c1.arrs = c2.arrs)
    (hm : c1.amps = c2.amps) (hr : c1.regs = c2.regs) (hb : c1.rbase = c2.rbase) :
    CtxAgree c1 c2 :=
  ⟨fun s _ => congrFun hv s, ha, hm, hr, hb⟩

/-- ★★★★★★ **THE LEMMA — `SExpr.evalF` IS A CONGRUENCE IN ITS `Ctx`.**  Hypothesis-free in the
    syntax: no freshness, no free-variable analysis, at EVERY `de`, `fuel` and `e`. -/
theorem evalF_ctx_congr (de : DefEnv) (fuel : Nat) (c1 c2 : Ctx)
    (hv : c1.lookupVar = c2.lookupVar) (ha : c1.arrs = c2.arrs) (hm : c1.amps = c2.amps)
    (hr : c1.regs = c2.regs) (hb : c1.rbase = c2.rbase) (e : SExpr) :
    SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e :=
  evalF_congr_off de [] (fun p _ => FreshOff.nil _) fuel e (FreshOff.nil _) c1 c2
    (CtxAgree.mk' hv ha hm hr hb)

end CtxCongr

/-! ## §4 THE NAMES A BAND / WRITER / KET / BLOCK MENTIONS -/

def Band.varsOf : Band → List String
  | .range _ lo hi      => lo.varsOf ++ hi.varsOf
  | .strided _ lo hi s  => lo.varsOf ++ hi.varsOf ++ s.varsOf
  | .one _ e            => e.varsOf

def Writer.varsOf : Writer → List String
  | .ketE e b     => e.varsOf ++ b.varsOf
  | .ketConst _ b => b.varsOf
  | .ketPlus b    => b.varsOf
  | .ketMinus b   => b.varsOf
  | .tensor l r   => l.varsOf ++ r.varsOf

def Ket.varsOf : Ket → List String
  | .w x             => x.varsOf
  | .smul e k        => e.varsOf ++ k.varsOf
  | .sum v bd k      => v :: (bd.varsOf ++ k.varsOf)
  | .tensorIx v bd k => v :: (bd.varsOf ++ k.varsOf)
  | .add l r         => l.varsOf ++ r.varsOf
  | .ampAt _ i       => i.varsOf

def Assertion.varsOf (a : Assertion) : List String := a.ket.varsOf

def SProp'.varsOf : SProp' → List String
  | .tt | .ff => []
  | .cmp _ l r => l.varsOf ++ r.varsOf
  | .not p => p.varsOf
  | .and l r | .or l r | .imp l r | .iff l r => l.varsOf ++ r.varsOf
  | .allLt v bd bo | .exLt v bd bo => v :: (bd.varsOf ++ bo.varsOf)
  | .allAmp a bo => a :: bo.varsOf

def bindersVarsOf : List (String × Option SExpr) → List String
  | []                 => []
  | (v, some bd) :: bs => v :: (bd.varsOf ++ bindersVarsOf bs)
  | (a, none) :: bs    => a :: bindersVarsOf bs

def SpecBlock.varsOf (b : SpecBlock) : List String :=
  bindersVarsOf b.binders
    ++ ((b.assumes.map Assertion.varsOf).getD [] ++ (b.ensures.map Assertion.varsOf).getD [])

namespace CtxCongr

open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open Matrix

theorem asWriter_spec {a : Assertion} {w : Writer}
    (hw : Assertion.asWriter a = some w) : a.ket = Ket.w w := by
  unfold Assertion.asWriter at hw
  split at hw
  · rename_i x heq
    injection hw with hx
    rw [heq, hx]
  · exact absurd hw (by simp)


/-! ### §4a BANDS AND WRITERS -/

theorem band_wires_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (b : Band) (hb : FreshOff S b.varsOf) (c1 c2 : Ctx)
    (h : CtxAgreeOff S c1 c2) : b.wires de fuel c1 = b.wires de fuel c2 := by
  cases b with
  | range sp lo hi =>
      simp only [Band.varsOf] at hb
      simp only [Band.wires, Ctx.recBase, h.rbase,
        evalF_congr_off de S hde fuel lo hb.appL c1 c2 h,
        evalF_congr_off de S hde fuel hi hb.appR c1 c2 h]
  | strided sp lo hi st =>
      simp only [Band.varsOf] at hb
      simp only [Band.wires, Ctx.recBase, h.rbase,
        evalF_congr_off de S hde fuel lo hb.appL.appL c1 c2 h,
        evalF_congr_off de S hde fuel hi hb.appL.appR c1 c2 h,
        evalF_congr_off de S hde fuel st hb.appR c1 c2 h]
  | one sp e =>
      simp only [Band.varsOf] at hb
      simp only [Band.wires, Ctx.recBase, h.rbase,
        evalF_congr_off de S hde fuel e hb c1 c2 h]

theorem writer_wires_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) : ∀ (w : Writer), FreshOff S w.varsOf → ∀ c1 c2 : Ctx,
    CtxAgreeOff S c1 c2 → Writer.wires de fuel c1 w = Writer.wires de fuel c2 w := by
  intro w
  induction w with
  | ketE e b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.wires, band_wires_congr de S hde fuel b hw.appR c1 c2 h]
  | ketConst bit b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.wires, band_wires_congr de S hde fuel b hw c1 c2 h]
  | ketPlus b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.wires, band_wires_congr de S hde fuel b hw c1 c2 h]
  | ketMinus b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.wires, band_wires_congr de S hde fuel b hw c1 c2 h]
  | tensor l r ihl ihr =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.wires, ihl hw.appL c1 c2 h, ihr hw.appR c1 c2 h]

theorem writer_denote_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) : ∀ (w : Writer), FreshOff S w.varsOf → ∀ c1 c2 : Ctx,
    CtxAgreeOff S c1 c2 → ∀ f : BasisFn,
      Writer.denote de fuel c1 w f = Writer.denote de fuel c2 w f := by
  intro w
  induction w with
  | ketE e b =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.denote, band_wires_congr de S hde fuel b hw.appR c1 c2 h,
        evalF_congr_off de S hde fuel e hw.appL c1 c2 h]
  | ketConst bit b =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.denote, band_wires_congr de S hde fuel b hw c1 c2 h]
  | ketPlus b =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.denote, band_wires_congr de S hde fuel b hw c1 c2 h]
  | ketMinus b =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.denote, band_wires_congr de S hde fuel b hw c1 c2 h]
  | tensor l r ihl ihr =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.denote, ihl hw.appL c1 c2 h, ihr hw.appR c1 c2 h]

theorem basisOf_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) : ∀ (w : Writer), FreshOff S w.varsOf → ∀ c1 c2 : Ctx,
    CtxAgreeOff S c1 c2 → ∀ f : BasisFn, basisOf de fuel c1 w f = basisOf de fuel c2 w f := by
  intro w
  induction w with
  | ketE e b =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [basisOf, band_wires_congr de S hde fuel b hw.appR c1 c2 h,
        evalF_congr_off de S hde fuel e hw.appL c1 c2 h]
  | ketConst bit b =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [basisOf, band_wires_congr de S hde fuel b hw c1 c2 h]
  | ketPlus b => intro hw c1 c2 h f; simp only [basisOf]
  | ketMinus b => intro hw c1 c2 h f; simp only [basisOf]
  | tensor l r ihl ihr =>
      intro hw c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [basisOf, ihl hw.appL c1 c2 h, ihr hw.appR c1 c2 h]

theorem writer_proj_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (dim : Nat) : ∀ (w : Writer), FreshOff S w.varsOf → ∀ c1 c2 : Ctx,
    CtxAgreeOff S c1 c2 → Writer.proj de fuel c1 dim w = Writer.proj de fuel c2 dim w := by
  intro w
  induction w with
  | ketE e b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.proj, band_wires_congr de S hde fuel b hw.appR c1 c2 h,
        evalF_congr_off de S hde fuel e hw.appL c1 c2 h]
  | ketConst bit b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.proj, band_wires_congr de S hde fuel b hw c1 c2 h]
  | ketPlus b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.proj, band_wires_congr de S hde fuel b hw c1 c2 h]
  | ketMinus b =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.proj, band_wires_congr de S hde fuel b hw c1 c2 h]
  | tensor l r ihl ihr =>
      intro hw c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.proj, ihl hw.appL c1 c2 h, ihr hw.appR c1 c2 h]

/-! ### §4b KETS -/

theorem ket_wires_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) : ∀ (k : Ket), FreshOff S k.varsOf → ∀ c1 c2 : Ctx,
    CtxAgreeOff S c1 c2 → Ket.wires de fuel c1 k = Ket.wires de fuel c2 k := by
  intro k
  induction k with
  | w x =>
      intro hk c1 c2 h
      simp only [Ket.varsOf] at hk
      simp only [Ket.wires, writer_wires_congr de S hde fuel x hk c1 c2 h]
  | smul e kk ih =>
      intro hk c1 c2 h
      simp only [Ket.varsOf] at hk
      simp only [Ket.wires, ih hk.appR c1 c2 h]
  | add l r ihl ihr =>
      intro hk c1 c2 h
      simp only [Ket.varsOf] at hk
      simp only [Ket.wires, ihl hk.appL c1 c2 h, ihr hk.appR c1 c2 h]
  | ampAt nm i => intro hk c1 c2 h; simp only [Ket.wires]
  | sum v bd kk ih =>
      intro hk c1 c2 h
      simp only [Ket.varsOf] at hk
      have hk' := hk.consR
      have hbo : ∀ z : ℂ, Ket.wires de fuel (c1.withVar v z) kk
          = Ket.wires de fuel (c2.withVar v z) kk := fun z => ih hk'.appR _ _ (h.withVar v z)
      simp only [Ket.wires, evalF_congr_off de S hde fuel bd hk'.appL c1 c2 h, hbo]
  | tensorIx v bd kk ih =>
      intro hk c1 c2 h
      simp only [Ket.varsOf] at hk
      have hk' := hk.consR
      have hbo : ∀ z : ℂ, Ket.wires de fuel (c1.withVar v z) kk
          = Ket.wires de fuel (c2.withVar v z) kk := fun z => ih hk'.appR _ _ (h.withVar v z)
      simp only [Ket.wires, evalF_congr_off de S hde fuel bd hk'.appL c1 c2 h, hbo]

theorem ket_denote_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) : ∀ (k : Ket), FreshOff S k.varsOf → ∀ c1 c2 : Ctx,
    CtxAgreeOff S c1 c2 → ∀ f : BasisFn,
      Ket.denote de fuel c1 k f = Ket.denote de fuel c2 k f := by
  intro k
  induction k with
  | w x =>
      intro hk c1 c2 h f
      simp only [Ket.varsOf] at hk
      simp only [Ket.denote, writer_denote_congr de S hde fuel x hk c1 c2 h]
  | smul e kk ih =>
      intro hk c1 c2 h f
      simp only [Ket.varsOf] at hk
      simp only [Ket.denote, ih hk.appR c1 c2 h, evalF_congr_off de S hde fuel e hk.appL c1 c2 h]
  | add l r ihl ihr =>
      intro hk c1 c2 h f
      simp only [Ket.varsOf] at hk
      simp only [Ket.denote, ihl hk.appL c1 c2 h, ihr hk.appR c1 c2 h]
  | ampAt nm i =>
      intro hk c1 c2 h f
      simp only [Ket.varsOf] at hk
      simp only [Ket.denote, evalF_congr_off de S hde fuel i hk c1 c2 h, h.lookupAmp]
  | sum v bd kk ih =>
      intro hk c1 c2 h f
      simp only [Ket.varsOf] at hk
      have hk' := hk.consR
      have hbo : ∀ (z : ℂ) (g : BasisFn), Ket.denote de fuel (c1.withVar v z) kk g
          = Ket.denote de fuel (c2.withVar v z) kk g :=
        fun z g => ih hk'.appR _ _ (h.withVar v z) g
      simp only [Ket.denote, evalF_congr_off de S hde fuel bd hk'.appL c1 c2 h, hbo]
  | tensorIx v bd kk ih =>
      intro hk c1 c2 h f
      simp only [Ket.varsOf] at hk
      have hk' := hk.consR
      have hbo : ∀ (z : ℂ) (g : BasisFn), Ket.denote de fuel (c1.withVar v z) kk g
          = Ket.denote de fuel (c2.withVar v z) kk g :=
        fun z g => ih hk'.appR _ _ (h.withVar v z) g
      simp only [Ket.denote, evalF_congr_off de S hde fuel bd hk'.appL c1 c2 h, hbo]

theorem ket_toVec_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (dim : Nat) (k : Ket) (hk : FreshOff S k.varsOf) (c1 c2 : Ctx)
    (h : CtxAgreeOff S c1 c2) : Ket.toVec de fuel c1 dim k = Ket.toVec de fuel c2 dim k := by
  simp only [Ket.toVec, ket_denote_congr de S hde fuel k hk c1 c2 h]

theorem assertion_toVec_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (dim : Nat) (a : Assertion) (ha : FreshOff S (Assertion.varsOf a))
    (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) :
    Assertion.toVec de fuel c1 dim a = Assertion.toVec de fuel c2 dim a :=
  ket_toVec_congr de S hde fuel dim a.ket ha c1 c2 h

theorem assertion_wires_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (a : Assertion) (ha : FreshOff S (Assertion.varsOf a))
    (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) :
    Assertion.wires de fuel c1 a = Assertion.wires de fuel c2 a :=
  ket_wires_congr de S hde fuel a.ket ha c1 c2 h

/-! ### §4c THE TWO `specTriple` ARMS -/

theorem satisfiesKetStab_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (dim : Nat) (k : Ket) (hk : FreshOff S k.varsOf) (c1 c2 : Ctx)
    (h : CtxAgreeOff S c1 c2) (ρ : DensityMat dim) :
    satisfiesKetStab de fuel c1 dim k ρ ↔ satisfiesKetStab de fuel c2 dim k ρ := by
  simp only [satisfiesKetStab, ket_wires_congr de S hde fuel k hk c1 c2 h,
    ket_toVec_congr de S hde fuel dim k hk c1 c2 h]

theorem satisfiesWriter_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (dim : Nat) (w : Writer) (hw : FreshOff S w.varsOf) (c1 c2 : Ctx)
    (h : CtxAgreeOff S c1 c2) (ρ : DensityMat dim) :
    satisfiesWriter de fuel c1 dim w ρ ↔ satisfiesWriter de fuel c2 dim w ρ := by
  simp only [satisfiesWriter, writer_proj_congr de S hde fuel dim w hw c1 c2 h]

/-! ### §4d `SProp'.holds` AND `underBinders` -/

theorem holds_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) : ∀ (p : SProp'), FreshOff S (SProp'.varsOf p) → ∀ c1 c2 : Ctx,
    CtxAgreeOff S c1 c2 → (SProp'.holds de fuel c1 p ↔ SProp'.holds de fuel c2 p) := by
  intro p
  induction p with
  | tt => intro _ _ _ _; exact Iff.rfl
  | ff => intro _ _ _ _; exact Iff.rfl
  | cmp op l r =>
      intro hp c1 c2 h
      simp only [SProp'.varsOf] at hp
      simp only [SProp'.holds, evalF_congr_off de S hde fuel l hp.appL c1 c2 h,
        evalF_congr_off de S hde fuel r hp.appR c1 c2 h]
  | not q ih =>
      intro hp c1 c2 h
      simp only [SProp'.varsOf] at hp
      simp only [SProp'.holds, ih hp c1 c2 h]
  | and l r ihl ihr | or l r ihl ihr | imp l r ihl ihr | iff l r ihl ihr =>
      intro hp c1 c2 h
      simp only [SProp'.varsOf] at hp
      simp only [SProp'.holds, ihl hp.appL c1 c2 h, ihr hp.appR c1 c2 h]
  | allLt v bd bo ih =>
      intro hp c1 c2 h
      simp only [SProp'.varsOf] at hp
      have hp' := hp.consR
      have hbo : ∀ z : ℂ, (SProp'.holds de fuel (c1.withVar v z) bo
          ↔ SProp'.holds de fuel (c2.withVar v z) bo) := fun z => ih hp'.appR _ _ (h.withVar v z)
      simp only [SProp'.holds, evalF_congr_off de S hde fuel bd hp'.appL c1 c2 h, hbo]
  | exLt v bd bo ih =>
      intro hp c1 c2 h
      simp only [SProp'.varsOf] at hp
      have hp' := hp.consR
      have hbo : ∀ z : ℂ, (SProp'.holds de fuel (c1.withVar v z) bo
          ↔ SProp'.holds de fuel (c2.withVar v z) bo) := fun z => ih hp'.appR _ _ (h.withVar v z)
      simp only [SProp'.holds, evalF_congr_off de S hde fuel bd hp'.appL c1 c2 h, hbo]
  | allAmp a bo ih =>
      intro hp c1 c2 h
      simp only [SProp'.varsOf] at hp
      have hbo : ∀ g : ℕ → ℂ, (SProp'.holds de fuel { c1 with amps := (a, g) :: c1.amps } bo
          ↔ SProp'.holds de fuel { c2 with amps := (a, g) :: c2.amps } bo) :=
        fun g => ih hp.consR _ _ (h.withAmp a g)
      simp only [SProp'.holds, hbo]

theorem underBinders_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) : ∀ (bs : List (String × Option SExpr)), FreshOff S (bindersVarsOf bs) →
    ∀ (k1 k2 : Ctx → Prop), (∀ d1 d2 : Ctx, CtxAgreeOff S d1 d2 → (k1 d1 ↔ k2 d2)) →
      ∀ c1 c2 : Ctx, CtxAgreeOff S c1 c2 →
        (underBinders de fuel bs c1 k1 ↔ underBinders de fuel bs c2 k2) := by
  intro bs
  induction bs with
  | nil => intro _ k1 k2 hk c1 c2 h; exact hk c1 c2 h
  | cons p t ih =>
      obtain ⟨v, ob⟩ := p
      cases ob with
      | some bd =>
          intro hb k1 k2 hk c1 c2 h
          simp only [bindersVarsOf] at hb
          have hb' := hb.consR
          simp only [underBinders, evalF_congr_off de S hde fuel bd hb'.appL c1 c2 h]
          exact forall_congr' (fun j => imp_congr Iff.rfl
            (ih hb'.appR k1 k2 hk _ _ (h.withVar v ((j : Nat) : ℂ))))
      | none =>
          intro hb k1 k2 hk c1 c2 h
          simp only [bindersVarsOf] at hb
          simp only [underBinders]
          exact forall_congr' (fun g => ih hb.consR k1 k2 hk _ _ (h.withAmp v g))

/-! ### §4e ★★★★★★ THE WHOLE OBLIGATION TRANSPORTS -/

theorem specTriple_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat) (b : SpecBlock) (hb : FreshOff S (SpecBlock.varsOf b)) (dim : Nat)
    (C : BaseCom dim) (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) :
    (specTriple b de fuel c1 dim C ↔ specTriple b de fuel c2 dim C) := by
  simp only [SpecBlock.varsOf] at hb
  have hass := hb.appR.appL
  have hens := hb.appR.appR
  unfold specTriple
  refine underBinders_congr de S hde fuel b.binders hb.appL _ _ ?_ c1 c2 h
  intro d1 d2 hd
  cases hpre : b.assumes with
  | none => simp only [hpre]
  | some pre =>
      cases hpost : b.ensures with
      | none => simp only [hpre, hpost]
      | some post =>
          have hpreV : FreshOff S (Assertion.varsOf pre) := by simpa [hpre] using hass
          have hpostV : FreshOff S (Assertion.varsOf post) := by simpa [hpost] using hens
          have hketV : FreshOff S (Ket.varsOf post.ket) := hpostV
          simp only [hpre, hpost,
            assertion_toVec_congr de S hde fuel dim pre hpreV d1 d2 hd]
          cases hw : Assertion.asWriter post with
          | some w =>
              have hkw : post.ket = Ket.w w := asWriter_spec hw
              have hwv : FreshOff S (Writer.varsOf w) := by
                rw [hkw] at hketV; simpa [Ket.varsOf] using hketV
              simp only [hw]
              exact satisfiesWriter_congr de S hde fuel dim w hwv d1 d2 hd _
          | none =>
              simp only [hw]
              exact satisfiesKetStab_congr de S hde fuel dim post.ket hketV d1 d2 hd _

/-! ### §4f ★ THE NO-OP RE-BINDING COROLLARY, AND THE `requires` COLUMN -/

theorem lookupVar_withVar_self (c : Ctx) (nm : String) :
    (c.withVar nm (c.lookupVar nm)).lookupVar = c.lookupVar := by
  funext s
  rw [lookupVar_withVar]
  by_cases h : nm = s
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem CtxAgree.withVar_self (c : Ctx) (nm : String) :
    CtxAgree (c.withVar nm (c.lookupVar nm)) c :=
  CtxAgree.mk' (lookupVar_withVar_self c nm) rfl rfl rfl rfl

/-- ★★★★★ **RE-BINDING A NAME TO THE VALUE IT ALREADY CARRIES MOVES NO OBLIGATION** — no
    freshness, no `DefEnv` condition, any block. -/
theorem specTriple_withVar_self (de : DefEnv) (fuel : Nat) (b : SpecBlock) (dim : Nat)
    (C : BaseCom dim) (c : Ctx) (nm : String) :
    specTriple b de fuel (c.withVar nm (c.lookupVar nm)) dim C ↔ specTriple b de fuel c dim C :=
  specTriple_congr de [] (fun _ _ => FreshOff.nil _) fuel b (FreshOff.nil _) dim C _ c
    (CtxAgree.withVar_self c nm)

/-- the `requires` column transports too. -/
theorem specPre_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat)
    (b : SpecBlock) (hbs : FreshOff S (bindersVarsOf b.binders))
    (hr : FreshOff S (SProp'.varsOf b.requires)) (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) :
    (SpecBlock.pre b de fuel c1 ↔ SpecBlock.pre b de fuel c2) :=
  underBinders_congr de S hde fuel b.binders hbs _ _
    (fun d1 d2 hd => holds_congr de S hde fuel b.requires hr d1 d2 hd) c1 c2 h

/-- ⚠ **THE `DefEnv` SIDE CONDITION IS NOT VACUOUS** — a `define` whose body reads the name
    refutes it, which is exactly the case the congruence must not be allowed to cross. -/
theorem defEnvFresh_is_refutable :
    ¬ DefEnvFresh [("g", { params := [], second := [], body := SExpr.var "u" })] ["u"] := by
  intro h
  have hg := h ("g", { params := [], second := [], body := SExpr.var "u" })
    (List.mem_singleton.mpr rfl) "u" (List.mem_singleton.mpr rfl)
  exact hg (by simp [SExpr.varsOf])

end CtxCongr

end FormalRV.QParamSpec.QParamSpec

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
#print axioms SExpr.recAll
#print axioms evalF_congr_step
#print axioms evalF_congr_off
#print axioms evalF_ctx_congr
#print axioms band_wires_congr
#print axioms writer_wires_congr
#print axioms writer_denote_congr
#print axioms basisOf_congr
#print axioms writer_proj_congr
#print axioms ket_wires_congr
#print axioms ket_denote_congr
#print axioms ket_toVec_congr
#print axioms assertion_toVec_congr
#print axioms assertion_wires_congr
#print axioms satisfiesKetStab_congr
#print axioms satisfiesWriter_congr
#print axioms holds_congr
#print axioms underBinders_congr
#print axioms specTriple_congr
#print axioms specTriple_withVar_self
#print axioms specPre_congr
#print axioms defEnvFresh_is_refutable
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
