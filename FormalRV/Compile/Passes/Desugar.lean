import FormalRV.QParamPPM.Instrument
import FormalRV.QParam.EmbedIsAMap
import FormalRV.Compile.Preparation.CanonicalPreparation

/-!
# L3 — desugaring `.qppm` to its core, as inference rules

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §3.1.  OCaml twin: `compiler/lib/qppm_to_qec/lower_desugar.ml`.

```
meas q c                 ⟶  measP [Z q[q]] → c[c]                          [D-Meas]
forH x∈[a,b) s           ⟶  for x∈[a,b) s                                 [D-ForH]
call g(ē) @ shift(e)     ⟶  embed e (call g(ē) @ id)      #i ∉ fv(e)      [D-Place]
```

and one congruence per remaining constructor.  The pass is given twice — as the inductive
judgement `Desugars` (what a proof inducts over) and as the function `desugar` (what runs) —
and `desugars_iff` proves they agree.  `eval_sound` is the contract: for every leaf algebra
that reads `meas` as the singleton `Z` measurement, every gadget environment, fuel, context and
state, `Instrument.eval` of the desugared program equals that of the source.  The canonical
density algebras satisfy that law (`canonical_measLaw`, `preparation_measLaw`).

The OCaml AST has one constructor this one lacks, the record-parity step; the OCaml pass
leaves it unchanged, so the rulebook is unaffected.  A literal `if` is deliberately NOT folded
here (see the OCaml twin).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Desugar

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument

/-! ## §1. The rules -/

/-- The singleton `Z` measurement that `meas q c` abbreviates. -/
def measCore (q c : GExpr) : QParamPPMAST :=
  .measP [{ qubit := q, kind := .z, reg := .q }] { idx := c, reg := .c }

/-- `some e` exactly when the call placement is `shift(e)`, i.e. `i ↦ e + i`. -/
def shiftOffset? : MapExpr → Option GExpr
  | .gen (.add e (.var v)) => if v = idxVar then some e else none
  | _ => none

theorem shiftOffset?_eq_some {m : MapExpr} {e : GExpr} :
    shiftOffset? m = some e ↔ m = MapExpr.shift e := by
  constructor
  · intro h
    match m, h with
    | .gen (.add e' (.var v)), h =>
        simp only [shiftOffset?] at h
        split at h
        · cases h; subst_vars; rfl
        · cases h
  · rintro rfl; simp [shiftOffset?, MapExpr.shift]

/-- The rules of L3: three rewriting rules and one congruence per remaining constructor. -/
inductive Desugars : QParamPPMAST → QParamPPMAST → Prop where
  /-- D-Meas -/
  | meas (q c : GExpr) : Desugars (.meas q c) (measCore q c)
  /-- D-ForH: head-first and ordinary ascending loops execute the same trips. -/
  | forRangeH {v : String} {lo hi : GExpr} {b b' : QParamPPMAST} :
      Desugars b b' → Desugars (.forRangeH v lo hi b) (.forRange v lo hi b')
  /-- D-Place: a placed call is the identity call under an `embed`, provided the offset does
      not mention the map's own binder `#i` (unforgeable in source text). -/
  | place {nm : String} {args : List GExpr} {e : GExpr} :
      idxVar ∉ e.freeVars [] →
      Desugars (.call nm args (MapExpr.shift e)) (.embed e (.call nm args MapExpr.idM))
  | call {nm : String} {args : List GExpr} {m : MapExpr} :
      shiftOffset? m = none → Desugars (.call nm args m) (.call nm args m)
  | nop : Desugars .nop .nop
  | app {a a' b b' : QParamPPMAST} : Desugars a a' → Desugars b b' → Desugars (.app a b) (.app a' b')
  | forRange {v : String} {lo hi : GExpr} {b b' : QParamPPMAST} :
      Desugars b b' → Desugars (.forRange v lo hi b) (.forRange v lo hi b')
  | forRangeDown {v : String} {hi : GExpr} {b b' : QParamPPMAST} :
      Desugars b b' → Desugars (.forRangeDown v hi b) (.forRangeDown v hi b')
  | ite {p : GPred} {a a' b b' : QParamPPMAST} :
      Desugars a a' → Desugars b b' → Desugars (.ite p a b) (.ite p a' b')
  | cond {s : CSite} {b b' : QParamPPMAST} : Desugars b b' → Desugars (.cond s b) (.cond s b')
  | embed {o : GExpr} {b b' : QParamPPMAST} : Desugars b b' → Desugars (.embed o b) (.embed o b')
  | gate (g : FormalRV.Descent.GateS) : Desugars (.gate g) (.gate g)
  | rot (r : RotSym) : Desugars (.rot r) (.rot r)
  | measP (ps : List PFactorS) (d : CSite) : Desugars (.measP ps d) (.measP ps d)
  | frameP (ps : List PFactorS) : Desugars (.frameP ps) (.frameP ps)
  | frameC (r : RotSym) : Desugars (.frameC r) (.frameC r)
  | prepMagic (sp : MagicSpecies) (d : GExpr) : Desugars (.prepMagic sp d) (.prepMagic sp d)
  | ppmRot (ng : Bool) (ps : List PFactorS) (exp magic al ah cl ch : GExpr) :
      Desugars (.ppmRot ng ps exp magic al ah cl ch) (.ppmRot ng ps exp magic al ah cl ch)
  | parityC (v : String) (n : GExpr) (s : CSite) (q : GPred) (d : CSite) :
      Desugars (.parityC v n s q d) (.parityC v n s q d)
  | prepAutoCcz (a : GExpr) : Desugars (.prepAutoCcz a) (.prepAutoCcz a)
  /-- A negated guard is kept whole: its body is not desugared.  `evalBody` runs the body
      (stage 3), so the congruence `Desugars b b' → Desugars (.condNot s b) (.condNot s b')` is
      now provable; it is not yet a rule (`CCZ_SELECTION_PASS.md` §8.6). -/
  | condNot (s : CSite) (b : QParamPPMAST) : Desugars (.condNot s b) (.condNot s b)

/-! ## §2. The function, and agreement with the rules -/

/-- L3 as it runs.  Total; the only side condition of the rules (`#i`-freshness of a placement
offset) is checked separately by `freshPlacements`. -/
def desugar : QParamPPMAST → QParamPPMAST
  | .meas q c => measCore q c
  | .forRangeH v lo hi b => .forRange v lo hi (desugar b)
  | .call nm args m =>
      match shiftOffset? m with
      | some e => .embed e (.call nm args MapExpr.idM)
      | none => .call nm args m
  | .app a b => .app (desugar a) (desugar b)
  | .forRange v lo hi b => .forRange v lo hi (desugar b)
  | .forRangeDown v hi b => .forRangeDown v hi (desugar b)
  | .ite p a b => .ite p (desugar a) (desugar b)
  | .cond s b => .cond s (desugar b)
  | .embed o b => .embed o (desugar b)
  | p => p

/-- Every placement offset avoids the map binder `#i`. -/
def freshPlacements : QParamPPMAST → Bool
  | .call _ _ m =>
      match shiftOffset? m with
      | some e => !((e.freeVars []).contains idxVar)
      | none => true
  | .forRangeH _ _ _ b | .forRange _ _ _ b | .forRangeDown _ _ b | .cond _ b | .embed _ b =>
      freshPlacements b
  | .app a b | .ite _ a b => freshPlacements a && freshPlacements b
  | _ => true

/-- The function computes a derivation whenever the side condition holds. -/
theorem desugars_desugar : ∀ p : QParamPPMAST, freshPlacements p = true → Desugars p (desugar p)
  | .meas q c, _ => .meas q c
  | .forRangeH v lo hi b, h => .forRangeH (desugars_desugar b (by simpa [freshPlacements] using! h))
  | .call nm args m, h => by
      unfold desugar
      cases hs : shiftOffset? m with
      | none => exact .call hs
      | some e =>
          rw [shiftOffset?_eq_some.mp hs]
          simp only [freshPlacements, hs, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at h
          exact .place h
  | .app a b, h => by
      simp only [freshPlacements, Bool.and_eq_true] at h
      exact .app (desugars_desugar a h.1) (desugars_desugar b h.2)
  | .forRange v lo hi b, h => .forRange (desugars_desugar b (by simpa [freshPlacements] using! h))
  | .forRangeDown v hi b, h =>
      .forRangeDown (desugars_desugar b (by simpa [freshPlacements] using! h))
  | .ite p a b, h => by
      simp only [freshPlacements, Bool.and_eq_true] at h
      exact .ite (desugars_desugar a h.1) (desugars_desugar b h.2)
  | .cond s b, h => .cond (desugars_desugar b (by simpa [freshPlacements] using! h))
  | .embed o b, h => .embed (desugars_desugar b (by simpa [freshPlacements] using! h))
  | .nop, _ => .nop
  | .gate g, _ => .gate g
  | .rot r, _ => .rot r
  | .measP ps d, _ => .measP ps d
  | .frameP ps, _ => .frameP ps
  | .frameC r, _ => .frameC r
  | .prepMagic sp d, _ => .prepMagic sp d
  | .ppmRot ng ps exp magic al ah cl ch, _ => .ppmRot ng ps exp magic al ah cl ch
  | .parityC v n s q d, _ => .parityC v n s q d
  | .prepAutoCcz a, _ => .prepAutoCcz a
  | .condNot s b, _ => .condNot s b

/-- The rules are deterministic, and they are exactly the function's graph. -/
theorem desugars_function {p q : QParamPPMAST} (h : Desugars p q) :
    freshPlacements p = true ∧ q = desugar p := by
  induction h with
  | meas q c => exact ⟨rfl, rfl⟩
  | forRangeH _ ih => exact ⟨by simpa [freshPlacements] using! ih.1, by simp [desugar, ih.2]⟩
  | @place nm args e hfresh =>
      have hs : shiftOffset? (MapExpr.shift e) = some e := shiftOffset?_eq_some.mpr rfl
      refine ⟨?_, by simp only [desugar, hs]⟩
      simp only [freshPlacements, hs, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      exact hfresh
  | @call nm args m hs => exact ⟨by simp [freshPlacements, hs], by simp [desugar, hs]⟩
  | nop => exact ⟨rfl, rfl⟩
  | app _ _ iha ihb =>
      exact ⟨by simp [freshPlacements, iha.1, ihb.1], by simp [desugar, iha.2, ihb.2]⟩
  | forRange _ ih => exact ⟨by simpa [freshPlacements] using! ih.1, by simp [desugar, ih.2]⟩
  | forRangeDown _ ih => exact ⟨by simpa [freshPlacements] using! ih.1, by simp [desugar, ih.2]⟩
  | ite _ _ iha ihb =>
      exact ⟨by simp [freshPlacements, iha.1, ihb.1], by simp [desugar, iha.2, ihb.2]⟩
  | cond _ ih => exact ⟨by simpa [freshPlacements] using! ih.1, by simp [desugar, ih.2]⟩
  | embed _ ih => exact ⟨by simpa [freshPlacements] using! ih.1, by simp [desugar, ih.2]⟩
  | gate g => exact ⟨rfl, rfl⟩
  | rot r => exact ⟨rfl, rfl⟩
  | measP ps d => exact ⟨rfl, rfl⟩
  | frameP ps => exact ⟨rfl, rfl⟩
  | frameC r => exact ⟨rfl, rfl⟩
  | prepMagic sp d => exact ⟨rfl, rfl⟩
  | ppmRot ng ps exp magic al ah cl ch => exact ⟨rfl, rfl⟩
  | parityC v n s q d => exact ⟨rfl, rfl⟩
  | prepAutoCcz a => exact ⟨rfl, rfl⟩
  | condNot s b => exact ⟨rfl, rfl⟩

theorem desugars_iff {p q : QParamPPMAST} :
    Desugars p q ↔ freshPlacements p = true ∧ q = desugar p :=
  ⟨desugars_function, fun ⟨h, e⟩ ↦ e ▸ desugars_desugar p h⟩

/-- The checker a validator runs on an (input, output) pair. -/
def check (p q : QParamPPMAST) : Bool := freshPlacements p && decide (q = desugar p)

theorem check_sound {p q : QParamPPMAST} (h : check p q = true) : Desugars p q := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact desugars_iff.mpr h

/-! ## §3. Soundness -/

/-- The one law D-Meas needs of a leaf algebra: `meas q c` IS the singleton `Z` measurement
into record `c[c]`. -/
def MeasLaw {α : Type*} (leaf : LeafAlgebra α) : Prop :=
  ∀ ctx q c, leaf ctx (.meas q c) = leaf ctx (measCore q c)

/-- D-Place at the level of contexts: calling through `shift(e)` enters the callee with the
same bindings and placement as calling through `id` under `embed e`. -/
theorem called_shift (ctx : Context) (g : PPMGadget) (args : List GExpr) (e : GExpr)
    (hfresh : idxVar ∉ e.freeVars []) :
    ctx.called g args (MapExpr.shift e) = (ctx.embedded e).called g args MapExpr.idM := by
  simp only [Context.called, Context.embedded, mapAt, MapExpr.shift, MapExpr.idM,
    Context.index]
  congr 1
  funext i
  simp only [Option.bind_some]
  congr 1
  show e.eval ((idxVar, i) :: ctx.env) ctx.aenv + _ = _
  rw [FormalRV.QParam.EmbedMap.eval_cons_notFree e idxVar i ctx.env ctx.aenv hfresh]

/-- The structural half: given call algebras that agree, and a source-side call algebra that
respects D-Place, every derivation preserves `evalBody`. -/
theorem evalBody_sound {α : Type*} (leaf : LeafAlgebra α) (hleaf : MeasLaw leaf)
    (ca cb : CallAlgebra α)
    (hcall : ∀ ctx nm args m, cb ctx nm args m = ca ctx nm args m)
    (hplace : ∀ ctx nm args e, idxVar ∉ e.freeVars [] →
      ca ctx nm args (MapExpr.shift e) = ca (ctx.embedded e) nm args MapExpr.idM)
    {p q : QParamPPMAST} (h : Desugars p q) :
    ∀ ctx, evalBody leaf cb ctx q = evalBody leaf ca ctx p := by
  induction h with
  | meas q c => intro ctx; funext s; exact (congrFun (hleaf ctx q c) s).symm
  | forRangeH _ ih => intro ctx; simp only [evalBody, ih]
  | @place nm args e hfresh =>
      intro ctx; funext s
      simp only [evalBody, hcall, hplace ctx nm args e hfresh]
  | call _ => intro ctx; funext s; simp only [evalBody, hcall]
  | nop => intro ctx; rfl
  | app _ _ iha ihb => intro ctx; simp only [evalBody, iha, ihb]
  | forRange _ ih => intro ctx; simp only [evalBody, ih]
  | forRangeDown _ ih => intro ctx; simp only [evalBody, ih]
  | ite _ _ iha ihb => intro ctx; simp only [evalBody, iha, ihb]
  | cond _ ih => intro ctx; simp only [evalBody, ih]
  | embed _ ih => intro ctx; simp only [evalBody, ih]
  | gate g => intro ctx; rfl
  | rot r => intro ctx; rfl
  | measP ps d => intro ctx; rfl
  | frameP ps => intro ctx; rfl
  | frameC r => intro ctx; rfl
  | prepMagic sp d => intro ctx; rfl
  | ppmRot ng ps exp magic al ah cl ch => intro ctx; rfl
  | parityC v n s q d => intro ctx; rfl
  | prepAutoCcz a => intro ctx; rfl
  | condNot s b =>
      intro ctx
      have same : cb = ca := by funext c nm args m; exact hcall c nm args m
      rw [same]

/-- Gadget environments related by desugaring every body, keeping names and formals. -/
def GadgetsDesugar (gs gs' : PPMGadgetEnv) : Prop :=
  List.Forall₂ (fun g g' ↦ g'.name = g.name ∧ g'.params = g.params ∧ Desugars g.body g'.body)
    gs gs'

theorem find_related {gs gs' : PPMGadgetEnv} (hg : GadgetsDesugar gs gs') (nm : String) :
    (gs.find? (fun g ↦ g.name == nm) = none ∧ gs'.find? (fun g ↦ g.name == nm) = none) ∨
    ∃ g g', gs.find? (fun g ↦ g.name == nm) = some g ∧
      gs'.find? (fun g ↦ g.name == nm) = some g' ∧
      g'.name = g.name ∧ g'.params = g.params ∧ Desugars g.body g'.body := by
  induction hg with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons g g' rest rest' hr _ ih =>
      obtain ⟨hn, hp, hb⟩ := hr
      by_cases hm : g.name = nm
      · right
        refine ⟨g, g', ?_, ?_, hn, hp, hb⟩
        · simp [List.find?, hm]
        · simp [List.find?, hn, hm]
      · have h1 : (g.name == nm) = false := by simpa using! hm
        have h2 : (g'.name == nm) = false := by simpa [hn] using! hm
        simp only [List.find?, h1, h2]
        exact ih

/-- **L3 is sound.**  At every call budget, desugaring the program and every gadget body leaves
the branching instrument semantics unchanged, including every error. -/
theorem eval_sound {α : Type*} (leaf : LeafAlgebra α) (hleaf : MeasLaw leaf)
    {gs gs' : PPMGadgetEnv} (hg : GadgetsDesugar gs gs') (fuel : Nat) :
    ∀ (ctx : Context) {p q : QParamPPMAST}, Desugars p q →
      eval leaf gs' fuel ctx q = eval leaf gs fuel ctx p := by
  induction fuel with
  | zero =>
      intro ctx p q h
      exact evalBody_sound leaf hleaf _ _ (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) h ctx
  | succ fuel ih =>
      intro ctx p q h
      apply evalBody_sound leaf hleaf _ _ ?_ ?_ h ctx
      · intro caller nm args m
        funext s
        rcases find_related hg nm with ⟨h1, h2⟩ | ⟨g, g', h1, h2, _, hp, hb⟩
        · simp only [h1, h2]
        · simp only [h1, h2, hp]
          split
          · have hc : caller.called g' args m = caller.called g args m := by
              simp only [Context.called, hp]
            rw [hc, ih _ hb]
          · rfl
      · intro caller nm args e hfresh
        funext s
        cases hf : gs.find? (fun g ↦ g.name == nm) with
        | none => rfl
        | some g =>
            simp only [called_shift caller g args e hfresh]

/-! ## §4. The canonical algebras satisfy the law -/

theorem canonical_measLaw (dataCapacity logicalWidth : Nat) :
    MeasLaw (CanonicalSourceExecution.sourceLeaf dataCapacity logicalWidth) := by
  intro ctx q c
  rfl

theorem preparation_measLaw (dataCapacity logicalWidth : Nat) :
    MeasLaw (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth) := by
  intro ctx q c
  rfl

end FormalRV.Compile.Passes.Desugar
