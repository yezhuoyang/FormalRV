/-
  FormalRV.QParamSpec.RenameCongr — TWO PAPERS NAME THE SAME WIRE DIFFERENTLY.

  ★★★★★★ WHY THIS EXISTS.  `DefEnvCongr` closed "two artifacts, two `DefEnv`s, one proof".  It does
  NOT close "two artifacts, one gadget, two SPELLINGS of a parameter", and that is the shape the
  GE2021 ⇄ Lookup transport actually has: `Lookup.prog` calls the control wire `ctlW`, and
  `GE2021.prog` calls it `ctrl`.  The two `assumes`/`ensures` are otherwise IDENTICAL —
  character for character — but they are different `SExpr` ASTs, so no CONTEXT congruence can
  relate them.

  ⚠ THE PARAMETER CANNOT SIMPLY BE RENAMED IN THE ARTIFACT.
  `Resource/Loops.lean:unaryQROMSegCoh_defines` pins that gadget's `params` and `body` VERBATIM, so
  editing `ctrl` to `ctlW` breaks the resource lane's proof.  The rename has to happen in the
  PROOF, which is what this file provides.

  ★ THE SHAPE OF THE STATEMENT.  `e.rename a b` rewrites every occurrence of the name `a` — binders
  INCLUDED, so it is an α-rename and not a capture — to `b`.  Then

      evalF de fuel c₁ (e.rename a b)  =  evalF de fuel c₂ e

  whenever `c₁` reads `b` where `c₂` reads `a` and the two agree on everything else.  The side
  condition is `b ∉ e.varsOf`: `b` must not ALREADY occur, or the rename would merge two distinct
  names into one.

  ⚠⚠ THE `.app` ARM IS WHERE THE HAZARD LIVES, AND IT IS REAL.  `evalF`'s call arm evaluates the
  body in `{c with vars := params.zip argVals ++ c.vars}` — it EXTENDS the caller's context rather
  than replacing it, so a `define` body mentioning a free `a` would read the CALLER's binding and
  the two sides would differ.  The hypothesis that excludes it is `DefEnvFresh de [a, b]`, which
  already exists in `QParamCtxCongr` and is `decide`-able; with it the body is handled by the
  existing `evalF_congr_off` and needs no induction of its own.

  ★ REUSE, NOT A NEW WHEEL: `CtxAgreeOff`, `CtxAgreeOff.withVar`, `CtxAgreeOff.prependVars`,
  `DefEnvFresh`, `FreshOff` and `evalF_congr_off` are all `QParamCtxCongr`'s.  This file adds the
  rename itself; the lift through `Band`/`Writer`/`Ket`/`Assertion` mirrors `DefEnvCongr` §4.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Congr.DefEnvCongr

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec

namespace RenameCongr

open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.DefCongr
-- ⚠ `Assertion.toVec` and `Ket.toVec` live in `…QParamSpec.Meaning`, not in `…QParamSpec`.
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open Matrix

/-! ## §1 THE RENAME -/

/-- `e` with every occurrence of the name `a` — **binders included** — rewritten to `b`.

⚠ Renaming the binder too is what makes this an α-rename: `Σ a < n . a` becomes `Σ b < n . b`,
which denotes the same function, rather than `Σ a < n . b`, which does not. -/
def SExpr.rename (a b : String) : SExpr → SExpr
  | .var s          => .var (if s = a then b else s)
  | .lit n          => .lit n
  | .neg x          => .neg (SExpr.rename a b x)
  | .add x y        => .add (SExpr.rename a b x) (SExpr.rename a b y)
  | .sub x y        => .sub (SExpr.rename a b x) (SExpr.rename a b y)
  | .mul x y        => .mul (SExpr.rename a b x) (SExpr.rename a b y)
  | .div x y        => .div (SExpr.rename a b x) (SExpr.rename a b y)
  | .fdiv x y       => .fdiv (SExpr.rename a b x) (SExpr.rename a b y)
  | .mod x y        => .mod (SExpr.rename a b x) (SExpr.rename a b y)
  | .pow x y        => .pow (SExpr.rename a b x) (SExpr.rename a b y)
  | .shr x y        => .shr (SExpr.rename a b x) (SExpr.rename a b y)
  | .max x y        => .max (SExpr.rename a b x) (SExpr.rename a b y)
  | .min x y        => .min (SExpr.rename a b x) (SExpr.rename a b y)
  | .xor x y        => .xor (SExpr.rename a b x) (SExpr.rename a b y)
  | .sum v bd bo    =>
      .sum (if v = a then b else v) (SExpr.rename a b bd) (SExpr.rename a b bo)
  | .prod v bd bo   =>
      .prod (if v = a then b else v) (SExpr.rename a b bd) (SExpr.rename a b bo)
  | .sqrt x         => .sqrt (SExpr.rename a b x)
  | .log2 x         => .log2 (SExpr.rename a b x)
  | .exp x          => .exp (SExpr.rename a b x)
  | .sin x          => .sin (SExpr.rename a b x)
  | .cos x          => .cos (SExpr.rename a b x)
  | .pi             => .pi
  | .isqrt x        => .isqrt (SExpr.rename a b x)
  | .ilog2 x        => .ilog2 (SExpr.rename a b x)
  | .floorE x       => .floorE (SExpr.rename a b x)
  | .omega k n      => .omega (SExpr.rename a b k) (SExpr.rename a b n)
  | .iota           => .iota
  | .idx nm i       => .idx nm (SExpr.rename a b i)
  | .amp nm i       => .amp nm (SExpr.rename a b i)
  | .app f as       => .app f (as.map (fun x => SExpr.rename a b x))
  | .appFun f as x  =>
      .appFun f (as.map (fun y => SExpr.rename a b y)) (SExpr.rename a b x)
  | .bandRead sp lo hi st =>
      .bandRead sp (SExpr.rename a b lo) (SExpr.rename a b hi) (SExpr.rename a b st)
  | .iteCmp op l r x y =>
      .iteCmp op (SExpr.rename a b l) (SExpr.rename a b r)
        (SExpr.rename a b x) (SExpr.rename a b y)

/-- ★ the two contexts differ in ONE name: `c₁` reads `b` where `c₂` reads `a`, and they agree
    everywhere else.  This is `CtxAgreeOff [a, b]` PLUS the one crossing equation. -/
structure Renamed (a b : String) (c1 c2 : Ctx) : Prop where
  /-- the crossing equation — the whole point. -/
  hit : c1.lookupVar b = c2.lookupVar a
  /-- and nothing else moves. -/
  off : CtxAgreeOff [a, b] c1 c2

/-- ⚠⚠ **THE INVARIANT SURVIVES A BINDER — BUT ONLY IF THE BINDER IS NOT `b`.**  Without `hvb` this
    is FALSE, and that is the capture case, not a technicality: at `v = b` the left side binds `b`
    to the loop value while the right side still reads `c₂`'s `a`, so `hit` breaks outright.  The
    `.sum` arm below has `b ∉ varsOf (Σ v < bd . bo)` and `varsOf` LISTS the binder, so it can
    supply exactly this.

    ★ Both remaining cases matter: the loop variable may itself be the renamed name (then the two
    sides bind DIFFERENT strings to the same value) or not. -/
theorem Renamed.bind {a b : String} {c1 c2 : Ctx} (h : Renamed a b c1 c2) (v : String)
    (hvb : v ≠ b) (j : ℂ) :
    Renamed a b (c1.withVar (if v = a then b else v) j) (c2.withVar v j) where
  hit := by
    by_cases hv : v = a
    · rw [if_pos hv, lookupVar_withVar, lookupVar_withVar]
      simp [hv]
    · rw [if_neg hv, lookupVar_withVar, lookupVar_withVar, if_neg hv, if_neg hvb]
      exact h.hit
  off := by
    refine ⟨fun s hs => ?_, h.off.arrs, h.off.amps, h.off.regs, h.off.rbase⟩
    have hsa : s ≠ a := fun hc => hs (by simp [hc])
    have hsb : s ≠ b := fun hc => hs (by simp [hc])
    rw [lookupVar_withVar, lookupVar_withVar]
    by_cases hv : v = a
    · simp only [hv, if_pos rfl]
      rw [if_neg (fun hc => hsb hc.symm), if_neg (fun hc => hsa hc.symm)]
      exact h.off.vars s hs
    · simp only [if_neg hv]
      by_cases hvs : v = s
      · simp [hvs]
      · simp only [if_neg hvs]
        exact h.off.vars s hs

/-! ## §2 THE CONGRUENCE ON `SExpr` -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **A RENAMED EXPRESSION IN A RENAMED CONTEXT DENOTES THE SAME VALUE.**

⚠ The induction is on the EXPRESSION with `fuel` and both contexts universally quantified inside —
not on fuel.  The `.app` arm never needs an induction hypothesis for the callee's BODY (the body is
not renamed, and `DefEnvFresh` says it cannot see either name, so `evalF_congr_off` closes it); it
needs one for the ARGUMENTS, which are evaluated one fuel DOWN.  A fuel induction would not give
that, and a structural induction with the fuel fixed would not either. -/
theorem evalF_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b]) :
    ∀ (e : SExpr), b ∉ SExpr.varsOf e →
      ∀ (fuel : Nat) (c1 c2 : Ctx), Renamed a b c1 c2 →
        SExpr.evalF de fuel c1 (SExpr.rename a b e) = SExpr.evalF de fuel c2 e := by
  intro e
  induction e using SExpr.recAll with
  | var s =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf, List.mem_singleton] at hb
      cases fuel <;>
        · simp only [SExpr.rename, SExpr.evalF]
          by_cases hs : s = a
          · simp only [hs, if_pos rfl]
            exact h.hit
          · simp only [if_neg hs]
            refine h.off.vars s ?_
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or]
            exact ⟨hs, fun hc => hb hc.symm⟩
  | lit n => intro _ fuel _ _ _; cases fuel <;> simp only [SExpr.rename, SExpr.evalF]
  | pi => intro _ fuel _ _ _; cases fuel <;> simp only [SExpr.rename, SExpr.evalF]
  | iota => intro _ fuel _ _ _; cases fuel <;> simp only [SExpr.rename, SExpr.evalF]
  | neg x ih | sqrt x ih | log2 x ih | exp x ih | sin x ih | cos x ih | isqrt x ih
  | ilog2 x ih | floorE x ih =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf] at hb
      cases fuel <;> simp only [SExpr.rename, SExpr.evalF, ih hb _ c1 c2 h]
  | idx nm x ih | amp nm x ih =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf] at hb
      cases fuel <;>
        simp only [SExpr.rename, SExpr.evalF, ih hb _ c1 c2 h, h.off.lookupArr, h.off.lookupAmp]
  | add x y ihx ihy | sub x y ihx ihy | mul x y ihx ihy | div x y ihx ihy | fdiv x y ihx ihy
  | mod x y ihx ihy | pow x y ihx ihy | shr x y ihx ihy | max x y ihx ihy | min x y ihx ihy
  | xor x y ihx ihy | omega x y ihx ihy =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf, List.mem_append, not_or] at hb
      cases fuel <;>
        simp only [SExpr.rename, SExpr.evalF, ihx hb.1 _ c1 c2 h, ihy hb.2 _ c1 c2 h]
  | bandRead sp lo hi st ihlo ihhi ihst =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf, List.mem_append, not_or] at hb
      cases fuel <;>
        simp only [SExpr.rename, SExpr.evalF, ihlo hb.1.1 _ c1 c2 h, ihhi hb.1.2 _ c1 c2 h,
          ihst hb.2 _ c1 c2 h, h.off.rbase, h.off.regs]
  | iteCmp op l r x y ihl ihr ihx ihy =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf, List.mem_append, not_or] at hb
      cases fuel <;>
        simp only [SExpr.rename, SExpr.evalF, ihl hb.1.1.1 _ c1 c2 h, ihr hb.1.1.2 _ c1 c2 h,
          ihx hb.1.2 _ c1 c2 h, ihy hb.2 _ c1 c2 h]
  | sum v bd bo ihbd ihbo | prod v bd bo ihbd ihbo =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf, List.mem_cons, List.mem_append, not_or] at hb
      -- ⚠ the body's IH must be a `∀ fuel`-lemma with NO metavariable, or `simp` cannot fire it
      -- under the `foldl`'s binder.
      have hbo : ∀ (fl : Nat) (j : ℂ),
          SExpr.evalF de fl (c1.withVar (if v = a then b else v) j) (SExpr.rename a b bo)
            = SExpr.evalF de fl (c2.withVar v j) bo :=
        fun fl j => ihbo hb.2.2 fl _ _ (h.bind v (fun hc => hb.1 hc.symm) j)
      cases fuel <;>
        simp only [SExpr.rename, SExpr.evalF, ihbd hb.2.1 _ c1 c2 h, hbo]
  | app nm as ihs =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf] at hb
      cases fuel with
      | zero => simp only [SExpr.rename, SExpr.evalF]
      | succ f =>
          have hargs : ∀ x ∈ as, b ∉ SExpr.varsOf x := by
            intro x hx hc
            refine hb ?_
            simp only [List.mem_flatten, List.mem_map]
            exact ⟨SExpr.varsOf x, ⟨x, hx, rfl⟩, hc⟩
          have hvals : (as.map (fun x => SExpr.rename a b x)).map
                (fun x => SExpr.evalF de f c1 x)
              = as.map (fun x => SExpr.evalF de f c2 x) := by
            rw [List.map_map]
            exact List.map_congr_left (fun x hx => ihs x hx (hargs x hx) f c1 c2 h)
          rw [SExpr.rename, evalF_app_unfold de f c1 nm (as.map (fun x => SExpr.rename a b x)),
            evalF_app_unfold de f c2 nm as, hvals]
          cases hfd : de.find? (fun p => p.1 == nm) with
          | none => rfl
          | some d =>
              -- ⚠ the BODY is not renamed; `DefEnvFresh` is what says it cannot see either name.
              exact evalF_congr_off de [a, b] hde f d.2.body
                (hde d (List.mem_of_find?_eq_some hfd)) _ _ (h.off.prependVars _)
  | appFun nm as x ihs ihx =>
      intro hb fuel c1 c2 h
      simp only [SExpr.varsOf, List.mem_append, not_or] at hb
      cases fuel with
      | zero => simp only [SExpr.rename, SExpr.evalF]
      | succ f =>
          have hargs : ∀ y ∈ as, b ∉ SExpr.varsOf y := by
            intro y hy hc
            refine hb.1 ?_
            simp only [List.mem_flatten, List.mem_map]
            exact ⟨SExpr.varsOf y, ⟨y, hy, rfl⟩, hc⟩
          have hvals : (as.map (fun y => SExpr.rename a b y)).map
                (fun y => SExpr.evalF de f c1 y)
              = as.map (fun y => SExpr.evalF de f c2 y) := by
            rw [List.map_map]
            exact List.map_congr_left (fun y hy => ihs y hy (hargs y hy) f c1 c2 h)
          rw [SExpr.rename,
            evalF_appFun_unfold de f c1 nm (as.map (fun y => SExpr.rename a b y))
              (SExpr.rename a b x),
            evalF_appFun_unfold de f c2 nm as x, hvals, ihx hb.2 f c1 c2 h]
          cases hfd : de.find? (fun p => p.1 == nm) with
          | none => rfl
          | some d =>
              exact evalF_congr_off de [a, b] hde f d.2.body
                (hde d (List.mem_of_find?_eq_some hfd)) _ _ (h.off.prependVars _)

/-! ## §3 ★★★★★★ THE LIFT — `Band` → `Writer` → `Ket` → `Assertion`

Mirrors `DefEnvCongr` §4 exactly, and for the same reason: a `specTriple` obligation never mentions
`SExpr.evalF`, it mentions `Assertion.toVec`.

⚠ THE `err` FIELD IS NOT RENAMED, DELIBERATELY.  `Assertion.varsOf` and `Assertion.toVec` both read
`.ket` ONLY — the `within ||.|| <= e` bound is a separate obligation with its own column — so
renaming it here would be renaming something this theorem does not talk about. -/

def Band.rename (a b : String) : Band → Band
  | .range sp lo hi     => .range sp (SExpr.rename a b lo) (SExpr.rename a b hi)
  | .strided sp lo hi s =>
      .strided sp (SExpr.rename a b lo) (SExpr.rename a b hi) (SExpr.rename a b s)
  | .one sp e           => .one sp (SExpr.rename a b e)
  | .mapped sp v n p    => .mapped sp (if v = a then b else v)
      (SExpr.rename a b n) (SExpr.rename a b p)

def Writer.rename (a b : String) : Writer → Writer
  | .ketE e bd       => .ketE (SExpr.rename a b e) (Band.rename a b bd)
  | .ketConst bit bd => .ketConst bit (Band.rename a b bd)
  | .ketPlus bd      => .ketPlus (Band.rename a b bd)
  | .ketMinus bd     => .ketMinus (Band.rename a b bd)
  | .tensor l r      => .tensor (Writer.rename a b l) (Writer.rename a b r)

def Ket.rename (a b : String) : Ket → Ket
  | .w x             => .w (Writer.rename a b x)
  | .smul e k        => .smul (SExpr.rename a b e) (Ket.rename a b k)
  | .sum v bd k      =>
      .sum (if v = a then b else v) (SExpr.rename a b bd) (Ket.rename a b k)
  | .tensorIx v bd k =>
      .tensorIx (if v = a then b else v) (SExpr.rename a b bd) (Ket.rename a b k)
  | .add l r         => .add (Ket.rename a b l) (Ket.rename a b r)
  | .ampAt nm i      => .ampAt nm (SExpr.rename a b i)

def Assertion.rename (a b : String) (as : Assertion) : Assertion :=
  { as with ket := Ket.rename a b as.ket }

/-- ★★★★ **A RENAMED BAND NAMES THE SAME WIRES.** -/
theorem band_wires_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b]) :
    ∀ (bd : Band), b ∉ Band.varsOf bd → ∀ (fuel : Nat) (c1 c2 : Ctx), Renamed a b c1 c2 →
      Band.wires de fuel c1 (Band.rename a b bd) = Band.wires de fuel c2 bd := by
  have E := evalF_rename de a b hde
  intro bd hbd fuel c1 c2 h
  cases bd with
  | range sp lo hi =>
      simp only [Band.varsOf, List.mem_append, not_or] at hbd
      simp only [Band.rename, Band.wires, Ctx.recBase, h.off.rbase,
        E lo hbd.1 fuel c1 c2 h, E hi hbd.2 fuel c1 c2 h]
  | strided sp lo hi st =>
      simp only [Band.varsOf, List.mem_append, not_or] at hbd
      simp only [Band.rename, Band.wires, Ctx.recBase, h.off.rbase,
        E lo hbd.1.1 fuel c1 c2 h, E hi hbd.1.2 fuel c1 c2 h, E st hbd.2 fuel c1 c2 h]
  | one sp e =>
      simp only [Band.varsOf] at hbd
      simp only [Band.rename, Band.wires, Ctx.recBase, h.off.rbase, E e hbd fuel c1 c2 h]
  | mapped sp v n p =>
      simp only [Band.varsOf, List.mem_cons, List.mem_append, not_or] at hbd
      have hp : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar (if v = a then b else v) z) (SExpr.rename a b p) =
            SExpr.evalF de fuel (c2.withVar v z) p :=
        fun z ↦ E p hbd.2.2 fuel _ _ (h.bind v (fun hc ↦ hbd.1 hc.symm) z)
      simp only [Band.rename, Band.wires, Ctx.recBase, h.off.rbase,
        E n hbd.2.1 fuel c1 c2 h, hp]

/-- ★★★★ **AND SO DOES A RENAMED WRITER.** -/
theorem writer_wires_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b]) :
    ∀ (w : Writer), b ∉ Writer.varsOf w → ∀ (fuel : Nat) (c1 c2 : Ctx), Renamed a b c1 c2 →
      Writer.wires de fuel c1 (Writer.rename a b w) = Writer.wires de fuel c2 w := by
  have B := band_wires_rename de a b hde
  intro w
  induction w with
  | ketE e bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf, List.mem_append, not_or] at hw
      exact B bd hw.2 fuel c1 c2 h
  | ketConst bit bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf] at hw
      exact B bd hw fuel c1 c2 h
  | ketPlus bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf] at hw
      exact B bd hw fuel c1 c2 h
  | ketMinus bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf] at hw
      exact B bd hw fuel c1 c2 h
  | tensor l r ihl ihr =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf, List.mem_append, not_or] at hw
      simp only [Writer.rename, Writer.wires, ihl hw.1 fuel c1 c2 h, ihr hw.2 fuel c1 c2 h]

/-- ★★★★★ **A RENAMED WRITER DENOTES THE SAME SUPERPOSITION.** -/
theorem writer_denote_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b]) :
    ∀ (w : Writer), b ∉ Writer.varsOf w → ∀ (fuel : Nat) (c1 c2 : Ctx), Renamed a b c1 c2 →
      ∀ f : BasisFn,
        Writer.denote de fuel c1 (Writer.rename a b w) f = Writer.denote de fuel c2 w f := by
  have B := band_wires_rename de a b hde
  have E := evalF_rename de a b hde
  intro w
  induction w with
  | ketE e bd =>
      intro hw fuel c1 c2 h f
      simp only [Writer.varsOf, List.mem_append, not_or] at hw
      simp only [Writer.rename, Writer.denote, B bd hw.2 fuel c1 c2 h, E e hw.1 fuel c1 c2 h]
  | ketConst bit bd =>
      intro hw fuel c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.rename, Writer.denote, B bd hw fuel c1 c2 h]
  | ketPlus bd =>
      intro hw fuel c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.rename, Writer.denote, B bd hw fuel c1 c2 h]
  | ketMinus bd =>
      intro hw fuel c1 c2 h f
      simp only [Writer.varsOf] at hw
      simp only [Writer.rename, Writer.denote, B bd hw fuel c1 c2 h]
  | tensor l r ihl ihr =>
      intro hw fuel c1 c2 h f
      simp only [Writer.varsOf, List.mem_append, not_or] at hw
      have hl : ∀ g : BasisFn,
          Writer.denote de fuel c1 (Writer.rename a b l) g = Writer.denote de fuel c2 l g :=
        fun g => ihl hw.1 fuel c1 c2 h g
      have hr : ∀ g : BasisFn,
          Writer.denote de fuel c1 (Writer.rename a b r) g = Writer.denote de fuel c2 r g :=
        fun g => ihr hw.2 fuel c1 c2 h g
      simp only [Writer.rename, Writer.denote, hl, hr]

/-- ★★★★★★ **AND SO DOES A RENAMED KET.**  ⚠ the `Σ`/`⊗` arms rebind, so they need
    `Renamed.bind` — and its `v ≠ b` side condition comes from `Ket.varsOf`, which LISTS the
    binder. -/
theorem ket_denote_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b]) :
    ∀ (k : Ket), b ∉ Ket.varsOf k → ∀ (fuel : Nat) (c1 c2 : Ctx), Renamed a b c1 c2 →
      ∀ f : BasisFn,
        Ket.denote de fuel c1 (Ket.rename a b k) f = Ket.denote de fuel c2 k f := by
  have W := writer_denote_rename de a b hde
  have E := evalF_rename de a b hde
  intro k
  induction k with
  | w x =>
      intro hk fuel c1 c2 h f
      simp only [Ket.varsOf] at hk
      simp only [Ket.rename, Ket.denote, W x hk fuel c1 c2 h f]
  | smul e k ihk =>
      intro hk fuel c1 c2 h f
      simp only [Ket.varsOf, List.mem_append, not_or] at hk
      simp only [Ket.rename, Ket.denote, E e hk.1 fuel c1 c2 h, ihk hk.2 fuel c1 c2 h f]
  | sum v bd k ihk =>
      intro hk fuel c1 c2 h f
      simp only [Ket.varsOf, List.mem_cons, List.mem_append, not_or] at hk
      have hbody : ∀ (j : ℂ) (g : BasisFn),
          Ket.denote de fuel (c1.withVar (if v = a then b else v) j) (Ket.rename a b k) g
            = Ket.denote de fuel (c2.withVar v j) k g :=
        fun j g => ihk hk.2.2 fuel _ _ (h.bind v (fun hc => hk.1 hc.symm) j) g
      simp only [Ket.rename, Ket.denote, E bd hk.2.1 fuel c1 c2 h, hbody]
  | tensorIx v bd k ihk =>
      intro hk fuel c1 c2 h f
      simp only [Ket.varsOf, List.mem_cons, List.mem_append, not_or] at hk
      have hbody : ∀ (j : ℂ) (g : BasisFn),
          Ket.denote de fuel (c1.withVar (if v = a then b else v) j) (Ket.rename a b k) g
            = Ket.denote de fuel (c2.withVar v j) k g :=
        fun j g => ihk hk.2.2 fuel _ _ (h.bind v (fun hc => hk.1 hc.symm) j) g
      simp only [Ket.rename, Ket.denote, E bd hk.2.1 fuel c1 c2 h, hbody]
  | add l r ihl ihr =>
      intro hk fuel c1 c2 h f
      simp only [Ket.varsOf, List.mem_append, not_or] at hk
      simp only [Ket.rename, Ket.denote, ihl hk.1 fuel c1 c2 h f, ihr hk.2 fuel c1 c2 h f]
  | ampAt nm i =>
      intro hk fuel c1 c2 h f
      simp only [Ket.varsOf] at hk
      simp only [Ket.rename, Ket.denote, E i hk fuel c1 c2 h, h.off.lookupAmp]

/-- ★★★★★★ **THE ONE A ROW ACTUALLY QUOTES.**  Two artifacts whose `assumes`/`ensures` differ only
    in the SPELLING of one binder state the same thing about the same wires. -/
theorem assertion_toVec_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b])
    (as : Assertion) (has : b ∉ Assertion.varsOf as) (fuel : Nat) (c1 c2 : Ctx)
    (h : Renamed a b c1 c2) (dim : Nat) :
    Assertion.toVec de fuel c1 dim (Assertion.rename a b as)
      = Assertion.toVec de fuel c2 dim as := by
  simp only [Assertion.toVec, Assertion.rename, Ket.toVec,
    ket_denote_rename de a b hde as.ket has fuel c1 c2 h (fun _ => false)]

/-! ## §4 ⚠ ANTI-VACUITY — the rename MOVES a value, and the freshness side condition is LOAD-BEARING

⚠⚠ **A RENAME THEOREM IS EASY TO STATE VACUOUSLY.**  If both sides evaluated to `0` — an unbound
name reads `0`, silently — every arm of §2 and §3 would hold and none of them would mean anything.
So the witnesses below pin the VALUE, and pin it at the two names this file exists for.

★ The two contexts are the real situation: `Lookup.prog` binds the control wire as `ctlW`,
`GE2021.prog` binds the same wire as `ctrl`. -/

/-- Lookup's spelling. -/
def cLK : Ctx := { (default : Ctx) with vars := [("ctlW", (7 : ℂ))] }

/-- GE2021's spelling, same wire. -/
def cGE : Ctx := { (default : Ctx) with vars := [("ctrl", (7 : ℂ))] }

theorem cLK_cGE_renamed : Renamed "ctrl" "ctlW" cLK cGE where
  hit := rfl
  off := by
    refine ⟨fun s hs => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    have h1 : ("ctlW" == s) = false := beq_eq_false_iff_ne.mpr (Ne.symm hs.2)
    have h2 : ("ctrl" == s) = false := beq_eq_false_iff_ne.mpr (Ne.symm hs.1)
    simp [Ctx.lookupVar, cLK, cGE, h1, h2]

/-- ★ the two lookups, computed once.  ⚠ `SExpr.evalF` is mutual and noncomputable, so `rfl` has
    to come AFTER `simp only [SExpr.evalF]` — it cannot open the `match` itself. -/
theorem cLK_ctlW : cLK.lookupVar "ctlW" = (7 : ℂ) := rfl

theorem cGE_ctrl : cGE.lookupVar "ctrl" = (7 : ℂ) := rfl

/-- ★ the one string comparison every `List.find?` below turns on; `simp` will not do it alone. -/
theorem ctlW_ne_ctrl : (("ctlW" : String) == "ctrl") = false := rfl

/-- ★★★ **THE RENAME MOVES A REAL VALUE.**  `ctrl` renamed to `ctlW` reads `7` out of Lookup's
    context, which is what GE2021's `ctrl` reads out of its own — and `7`, not `0`, which is what
    an unbound name would silently give. -/
theorem evalF_rename_is_satisfiable :
    SExpr.evalF [] 4 cLK (SExpr.rename "ctrl" "ctlW" (.var "ctrl"))
        = SExpr.evalF [] 4 cGE (.var "ctrl")
    ∧ SExpr.evalF [] 4 cGE (.var "ctrl") = (7 : ℂ) := by
  refine ⟨evalF_rename [] "ctrl" "ctlW" (by decide) (.var "ctrl")
    (by simp [SExpr.varsOf]) 4 cLK cGE cLK_cGE_renamed, ?_⟩
  simp only [SExpr.evalF]
  exact cGE_ctrl

/-- ⚠⚠⚠ **AND `b ∉ e.varsOf` IS NOT BOOKKEEPING — DROP IT AND THE THEOREM IS FALSE.**

`Σ ctlW < 2 . ctrl` renamed `ctrl ↦ ctlW` becomes `Σ ctlW < 2 . ctlW`, whose body is now CAPTURED
by the binder: it sums the loop index, `0 + 1 = 1`.  The original sums the control VALUE twice and
is `14`.  This is exactly the case `Renamed.bind`'s `v ≠ b` hypothesis excludes. -/
theorem evalF_rename_needs_freshness :
    SExpr.evalF [] 4 cLK (SExpr.rename "ctrl" "ctlW" (.sum "ctlW" (.lit 2) (.var "ctrl")))
      ≠ SExpr.evalF [] 4 cGE (.sum "ctlW" (.lit 2) (.var "ctrl")) := by
  have hl : SExpr.evalF [] 4 cLK (SExpr.rename "ctrl" "ctlW" (.sum "ctlW" (.lit 2) (.var "ctrl")))
      = (1 : ℂ) := by
    norm_num [SExpr.rename, SExpr.evalF, cLK, Ctx.lookupVar, Ctx.withVar, toN, toI,
      show ((2 : Int)).toNat = 2 from rfl, show List.range 2 = [0, 1] from rfl]
  have hr : SExpr.evalF [] 4 cGE (.sum "ctlW" (.lit 2) (.var "ctrl")) = (14 : ℂ) := by
    norm_num [SExpr.evalF, cGE, Ctx.lookupVar, Ctx.withVar, toN, toI, ctlW_ne_ctrl,
      show ((2 : Int)).toNat = 2 from rfl, show List.range 2 = [0, 1] from rfl]
  rw [hl, hr]
  norm_num

/-- ⚠⚠ **AND THE `Renamed` HYPOTHESIS IS LOAD-BEARING TOO** — against a context that binds `ctlW`
    to something else, the renamed expression reads that something else. -/
theorem evalF_rename_needs_the_crossing :
    SExpr.evalF [] 4 { (default : Ctx) with vars := [("ctlW", (9 : ℂ))] }
        (SExpr.rename "ctrl" "ctlW" (.var "ctrl"))
      ≠ SExpr.evalF [] 4 cGE (.var "ctrl") := by
  have hl : SExpr.evalF [] 4 { (default : Ctx) with vars := [("ctlW", (9 : ℂ))] }
      (SExpr.rename "ctrl" "ctlW" (.var "ctrl")) = (9 : ℂ) := by
    simp only [SExpr.rename, SExpr.evalF]
    rfl
  have hr : SExpr.evalF [] 4 cGE (.var "ctrl") = (7 : ℂ) := by
    simp only [SExpr.evalF]
    exact cGE_ctrl
  rw [hl, hr]
  norm_num

/-! ## §6 ★★★★★★ THE WHOLE OBLIGATION TRANSPORTS — `specTriple` under a rename

Structurally identical to `QParamCtxCongr` §4d–§4e, which is the point: a rename is a THIRD way two
artifacts can state the same thing, alongside a different context and a different `DefEnv`, and it
plugs into the same three places (`underBinders`, `satisfiesWriter`, `satisfiesKetStab`).

⚠ THE `requires` COLUMN IS NOT HERE, AND THAT IS NOT AN OMISSION: `specTriple` reads `binders`,
`assumes` and `ensures` ONLY.  `requires` is `SpecBlock.pre`, a separate obligation. -/

def bindersRename (a b : String) :
    List (String × Option SExpr) → List (String × Option SExpr)
  | []                 => []
  | (v, some bd) :: bs =>
      ((if v = a then b else v), some (SExpr.rename a b bd)) :: bindersRename a b bs
  -- ⚠⚠ THE `∀α` BINDER IS **NOT** RENAMED, AND THAT IS THE CORRECT CHOICE, NOT THE EASY ONE.
  -- Amplitude and array names live in a DIFFERENT namespace from variables (`Ctx.amps` /
  -- `Ctx.arrs`, looked up by `.amp`/`.idx`, which `SExpr.rename` leaves untouched by design).
  -- Renaming the binder here while the body's `α(…)` references stay put would silently unbind
  -- every one of them — and an unbound amplitude reads `0`.
  | (v, none) :: bs    => (v, none) :: bindersRename a b bs

def SpecBlock.rename (a b : String) (bl : SpecBlock) : SpecBlock :=
  { bl with
    binders := bindersRename a b bl.binders,
    assumes := bl.assumes.map (Assertion.rename a b),
    ensures := bl.ensures.map (Assertion.rename a b) }

/-- ★★★★ **A RENAMED KET NAMES THE SAME WIRES.** -/
theorem ket_wires_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b]) :
    ∀ (k : Ket), b ∉ Ket.varsOf k → ∀ (fuel : Nat) (c1 c2 : Ctx), Renamed a b c1 c2 →
      Ket.wires de fuel c1 (Ket.rename a b k) = Ket.wires de fuel c2 k := by
  have W := writer_wires_rename de a b hde
  have E := evalF_rename de a b hde
  intro k
  induction k with
  | w x =>
      intro hk fuel c1 c2 h
      simp only [Ket.varsOf] at hk
      simp only [Ket.rename, Ket.wires, W x hk fuel c1 c2 h]
  | smul e k ihk =>
      intro hk fuel c1 c2 h
      simp only [Ket.varsOf, List.mem_append, not_or] at hk
      simp only [Ket.rename, Ket.wires, ihk hk.2 fuel c1 c2 h]
  | sum v bd k ihk =>
      intro hk fuel c1 c2 h
      simp only [Ket.varsOf, List.mem_cons, List.mem_append, not_or] at hk
      have hbody : ∀ j : ℂ,
          Ket.wires de fuel (c1.withVar (if v = a then b else v) j) (Ket.rename a b k)
            = Ket.wires de fuel (c2.withVar v j) k :=
        fun j => ihk hk.2.2 fuel _ _ (h.bind v (fun hc => hk.1 hc.symm) j)
      simp only [Ket.rename, Ket.wires, E bd hk.2.1 fuel c1 c2 h, hbody]
  | tensorIx v bd k ihk =>
      intro hk fuel c1 c2 h
      simp only [Ket.varsOf, List.mem_cons, List.mem_append, not_or] at hk
      have hbody : ∀ j : ℂ,
          Ket.wires de fuel (c1.withVar (if v = a then b else v) j) (Ket.rename a b k)
            = Ket.wires de fuel (c2.withVar v j) k :=
        fun j => ihk hk.2.2 fuel _ _ (h.bind v (fun hc => hk.1 hc.symm) j)
      simp only [Ket.rename, Ket.wires, E bd hk.2.1 fuel c1 c2 h, hbody]
  | add l r ihl ihr =>
      intro hk fuel c1 c2 h
      simp only [Ket.varsOf, List.mem_append, not_or] at hk
      simp only [Ket.rename, Ket.wires, ihl hk.1 fuel c1 c2 h, ihr hk.2 fuel c1 c2 h]
  | ampAt nm i =>
      intro _ fuel _ _ _
      simp only [Ket.rename, Ket.wires]

/-- ★★★★ **AND A RENAMED WRITER IS THE SAME PROJECTOR.** -/
theorem writer_proj_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b])
    (dim : Nat) :
    ∀ (w : Writer), b ∉ Writer.varsOf w → ∀ (fuel : Nat) (c1 c2 : Ctx), Renamed a b c1 c2 →
      Writer.proj de fuel c1 dim (Writer.rename a b w) = Writer.proj de fuel c2 dim w := by
  have B := band_wires_rename de a b hde
  have E := evalF_rename de a b hde
  intro w
  induction w with
  | ketE e bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf, List.mem_append, not_or] at hw
      simp only [Writer.rename, Writer.proj, B bd hw.2 fuel c1 c2 h, E e hw.1 fuel c1 c2 h]
  | ketConst bit bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.rename, Writer.proj, B bd hw fuel c1 c2 h]
  | ketPlus bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.rename, Writer.proj, B bd hw fuel c1 c2 h]
  | ketMinus bd =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf] at hw
      simp only [Writer.rename, Writer.proj, B bd hw fuel c1 c2 h]
  | tensor l r ihl ihr =>
      intro hw fuel c1 c2 h
      simp only [Writer.varsOf, List.mem_append, not_or] at hw
      simp only [Writer.rename, Writer.proj, ihl hw.1 fuel c1 c2 h, ihr hw.2 fuel c1 c2 h]

theorem ket_toVec_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b])
    (dim : Nat) (k : Ket) (hk : b ∉ Ket.varsOf k) (fuel : Nat) (c1 c2 : Ctx)
    (h : Renamed a b c1 c2) :
    Ket.toVec de fuel c1 dim (Ket.rename a b k) = Ket.toVec de fuel c2 dim k := by
  simp only [Ket.toVec, ket_denote_rename de a b hde k hk fuel c1 c2 h (fun _ => false)]

theorem satisfiesWriter_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b])
    (dim : Nat) (w : Writer) (hw : b ∉ Writer.varsOf w) (fuel : Nat) (c1 c2 : Ctx)
    (h : Renamed a b c1 c2) (ρ : DensityMat dim) :
    satisfiesWriter de fuel c1 dim (Writer.rename a b w) ρ ↔ satisfiesWriter de fuel c2 dim w ρ := by
  simp only [satisfiesWriter, writer_proj_rename de a b hde dim w hw fuel c1 c2 h]

theorem satisfiesKetStab_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b])
    (dim : Nat) (k : Ket) (hk : b ∉ Ket.varsOf k) (fuel : Nat) (c1 c2 : Ctx)
    (h : Renamed a b c1 c2) (ρ : DensityMat dim) :
    satisfiesKetStab de fuel c1 dim (Ket.rename a b k) ρ
      ↔ satisfiesKetStab de fuel c2 dim k ρ := by
  simp only [satisfiesKetStab, ket_wires_rename de a b hde k hk fuel c1 c2 h,
    ket_toVec_rename de a b hde dim k hk fuel c1 c2 h]

/-- ⚠ the binder prefix renames too, and each binder REBINDS — so this walks the list carrying
    `Renamed` forward exactly as `Renamed.bind` allows. -/
theorem underBinders_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b])
    (fuel : Nat) :
    ∀ (bs : List (String × Option SExpr)), b ∉ bindersVarsOf bs →
      ∀ (k1 k2 : Ctx → Prop),
        (∀ d1 d2 : Ctx, Renamed a b d1 d2 → (k1 d1 ↔ k2 d2)) →
        ∀ c1 c2 : Ctx, Renamed a b c1 c2 →
          (underBinders de fuel (bindersRename a b bs) c1 k1
            ↔ underBinders de fuel bs c2 k2) := by
  have E := evalF_rename de a b hde
  intro bs
  induction bs with
  | nil => intro _ k1 k2 hk c1 c2 h; exact hk c1 c2 h
  | cons p t ih =>
      obtain ⟨v, ob⟩ := p
      cases ob with
      | some bd =>
          intro hb k1 k2 hk c1 c2 h
          simp only [bindersVarsOf, List.mem_cons, List.mem_append, not_or] at hb
          simp only [bindersRename, underBinders, E bd hb.2.1 fuel c1 c2 h]
          exact forall_congr' (fun j => imp_congr Iff.rfl
            (ih hb.2.2 k1 k2 hk _ _ (h.bind v (fun hc => hb.1 hc.symm) ((j : Nat) : ℂ))))
      | none =>
          intro hb k1 k2 hk c1 c2 h
          simp only [bindersVarsOf, List.mem_cons, not_or] at hb
          simp only [bindersRename, underBinders]
          exact forall_congr' (fun g => ih hb.2 k1 k2 hk _ _ ⟨h.hit, h.off.withAmp v g⟩)

/-- ★ `asWriter` commutes with the rename, because `Ket.rename` keeps a bare writer bare. -/
theorem asWriter_rename (a b : String) (as : Assertion) :
    Assertion.asWriter (Assertion.rename a b as)
      = (Assertion.asWriter as).map (Writer.rename a b) := by
  cases hk : as.ket with
  | w x => simp only [Assertion.asWriter, Assertion.rename, hk, Ket.rename, Option.map_some]
  | smul e k => simp only [Assertion.asWriter, Assertion.rename, hk, Ket.rename, Option.map_none]
  | sum v bd k => simp only [Assertion.asWriter, Assertion.rename, hk, Ket.rename, Option.map_none]
  | tensorIx v bd k =>
      simp only [Assertion.asWriter, Assertion.rename, hk, Ket.rename, Option.map_none]
  | add l r => simp only [Assertion.asWriter, Assertion.rename, hk, Ket.rename, Option.map_none]
  | ampAt nm i => simp only [Assertion.asWriter, Assertion.rename, hk, Ket.rename, Option.map_none]

/-- ★★★★★★★ **THE ROW TRANSPORTS.**  Two artifacts declaring the same gadget with one parameter
    spelled differently impose the SAME obligation on the SAME circuit. -/
theorem specTriple_rename (de : DefEnv) (a b : String) (hde : DefEnvFresh de [a, b])
    (fuel : Nat) (bl : SpecBlock) (hbl : b ∉ SpecBlock.varsOf bl) (dim : Nat)
    (C : BaseCom dim) (c1 c2 : Ctx) (h : Renamed a b c1 c2) :
    (specTriple (SpecBlock.rename a b bl) de fuel c1 dim C ↔ specTriple bl de fuel c2 dim C) := by
  simp only [SpecBlock.varsOf, List.mem_append, not_or] at hbl
  unfold specTriple
  refine underBinders_rename de a b hde fuel bl.binders hbl.1 _ _ ?_ c1 c2 h
  intro d1 d2 hd
  cases hpre : bl.assumes with
  | none => simp only [SpecBlock.rename, hpre, Option.map_none]
  | some pre =>
      cases hpost : bl.ensures with
      | none => simp only [SpecBlock.rename, hpre, hpost, Option.map_none, Option.map_some]
      | some post =>
          have hpreV : b ∉ Assertion.varsOf pre := by
            intro hc; exact hbl.2.1 (by simpa [hpre] using hc)
          have hpostV : b ∉ Assertion.varsOf post := by
            intro hc; exact hbl.2.2 (by simpa [hpost] using hc)
          have hketV : b ∉ Ket.varsOf post.ket := hpostV
          simp only [SpecBlock.rename, hpre, hpost, Option.map_some,
            assertion_toVec_rename de a b hde pre hpreV fuel d1 d2 hd dim,
            asWriter_rename a b post]
          cases hw : Assertion.asWriter post with
          | some w =>
              have hkw : post.ket = Ket.w w := asWriter_spec hw
              have hwv : b ∉ Writer.varsOf w := by
                rw [hkw] at hketV; simpa [Ket.varsOf] using hketV
              simp only [hw, Option.map_some]
              exact satisfiesWriter_rename de a b hde dim w hwv fuel d1 d2 hd _
          | none =>
              simp only [hw, Option.map_none]
              exact satisfiesKetStab_rename de a b hde dim post.ket hketV fuel d1 d2 hd _

end RenameCongr

end FormalRV.QParamSpec.QParamSpec


/-! ## §5 AXIOM AUDIT -/

section AxiomAudit
open FormalRV.QParamSpec.QParamSpec.RenameCongr

#print axioms evalF_rename
#print axioms band_wires_rename
#print axioms writer_wires_rename
#print axioms writer_denote_rename
#print axioms ket_denote_rename
#print axioms assertion_toVec_rename
#print axioms Renamed.bind
#print axioms evalF_rename_is_satisfiable
#print axioms evalF_rename_needs_freshness
#print axioms evalF_rename_needs_the_crossing

#print axioms ket_wires_rename
#print axioms writer_proj_rename
#print axioms satisfiesWriter_rename
#print axioms satisfiesKetStab_rename
#print axioms underBinders_rename
#print axioms asWriter_rename
#print axioms specTriple_rename

end AxiomAudit

-- reparse-2026-08-29
