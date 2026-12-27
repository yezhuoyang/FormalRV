import FormalRV.Descent.CoherentPPM

/-!
# Derivations of the actual pending-run compiler

`PendingDerivation` records precisely a successful `Circ.toPPMPending` computation. Its
constructors retain the structural children, the actual pending states, and both passes of
each loop compilation. The equivalence theorem permits induction over real compiler output
without assuming that output's quantum semantics. This is a graph of the existing compiler,
not a second compiler or a new language interpretation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang

/-- A checked derivation of one actual pending-run compilation. Calls remain calls: resolving
their definitions belongs to the existing inliner and must be certified separately. -/
inductive PendingDerivation : PendingRun → Circ → QParamPPMAST → PendingRun → Prop where
  | skip (p : PendingRun) : PendingDerivation p .skip .nop p
  | x (p : PendingRun) (q : GExpr) :
      PendingDerivation p (.X q) .nop (p.push (.X q) (gateRotsSym (.X q)))
  | cx (p : PendingRun) (a b : GExpr) :
      PendingDerivation p (.CX a b) .nop (p.push (.CX a b) (gateRotsSym (.CX a b)))
  | ccx (p : PendingRun) (a b c : GExpr) :
      PendingDerivation p (.CCX a b c) .nop (p.push (.CCX a b c) (gateRotsSym (.CCX a b c)))
  | h (p : PendingRun) (q : GExpr) :
      PendingDerivation p (.H q) .nop (p.push (.H q) (hRotsSym q))
  | rz (p : PendingRun) (q k : GExpr) :
      PendingDerivation p (.Rz q k) .nop (p.push (.Rz q k) [rzRotSym q k])
  | ctrlRz (p : PendingRun) (a b k : GExpr) :
      PendingDerivation p (.ctrl a (.Rz b k)) .nop
        (p.push (.ctrl a (.Rz b k)) (cpRungSym k a b))
  | seq {p p₁ p₂ : PendingRun} {a b : Circ} {ta tb : QParamPPMAST}
      (left : PendingDerivation p a ta p₁) (right : PendingDerivation p₁ b tb p₂) :
      PendingDerivation p (.seq a b) (ta.appS tb) p₂
  | measure (p : PendingRun) (q c : GExpr) :
      PendingDerivation p (.measure q c) (p.flush.appS (.meas q c)) (.emptyAt p.flushAt.2)
  | call (p : PendingRun) (name : String) (args : List GExpr) (place : MapExpr) :
      PendingDerivation p (.call name args place) (p.flush.appS (.call name args place))
        (.emptyAt p.flushAt.2)
  | cif {p p' : PendingRun} {c : GExpr} {body : Circ} {t : QParamPPMAST}
      (child : PendingDerivation (.emptyAt p.flushAt.2) body t p') :
      PendingDerivation p (.cif c body) (p.flush.appS (.cond c (t.appS p'.flush)))
        (.emptyAt p'.flushAt.2)
  | embed {p p' : PendingRun} {off : GExpr} {body : Circ} {t : QParamPPMAST}
      (child : PendingDerivation (.emptyAt p.flushAt.2) body t p') :
      PendingDerivation p (.embed off body) (p.flush.appS (.embed off (t.appS p'.flush)))
        (.emptyAt p'.flushAt.2)
  | forRange {p p₀ p' : PendingRun} {v : String} {lo hi : GExpr} {body : Circ}
      {t₀ t : QParamPPMAST} {pitch : GExpr}
      (countPass : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v lo p.flushAt.2 pitch = true)
      (bodyPass : PendingDerivation
        (.emptyAt (.add p.flushAt.2 (.mul (loopOrdinal v lo) pitch))) body t p') :
      PendingDerivation p (.forRange v lo hi body)
        (p.flush.appS (.forRange v lo hi (t.appS p'.flush)))
        (.emptyAt (.add p.flushAt.2 (.mul (.sub hi lo) pitch)))
  | forRangeH {p p₀ p' : PendingRun} {v : String} {lo hi : GExpr} {body : Circ}
      {t₀ t : QParamPPMAST} {pitch : GExpr}
      (countPass : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v lo p.flushAt.2 pitch = true)
      (bodyPass : PendingDerivation
        (.emptyAt (.add p.flushAt.2 (.mul (loopOrdinal v lo) pitch))) body t p') :
      PendingDerivation p (.forRangeH v lo hi body)
        (p.flush.appS (.forRangeH v lo hi (t.appS p'.flush)))
        (.emptyAt (.add p.flushAt.2 (.mul (.sub hi lo) pitch)))
  | forRangeDown {p p₀ p' : PendingRun} {v : String} {hi : GExpr} {body : Circ}
      {t₀ t : QParamPPMAST} {pitch : GExpr}
      (countPass : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v (.lit 0) p.flushAt.2 pitch = true)
      (bodyPass : PendingDerivation
        (.emptyAt (.add p.flushAt.2 (.mul (.var v) pitch))) body t p') :
      PendingDerivation p (.forRangeDown v hi body)
        (p.flush.appS (.forRangeDown v hi (t.appS p'.flush)))
        (.emptyAt (.add p.flushAt.2 (.mul hi pitch)))
  | ite {p px py : PendingRun} {guard : GPred} {a b : Circ} {ta tb : QParamPPMAST}
      (left : PendingDerivation (.emptyAt p.flushAt.2) a ta px)
      (right : PendingDerivation (.emptyAt p.flushAt.2) b tb py) :
      PendingDerivation p (.ite guard a b)
        (p.flush.appS (.ite guard (ta.appS px.flush) (tb.appS py.flush)))
        (.emptyAt (.add px.flushAt.2 (.sub py.flushAt.2 p.flushAt.2)))

/-- Every derivation agrees with the actual compiler's returned syntax and pending state. -/
theorem PendingDerivation.sound {p p' : PendingRun} {c : Circ} {t : QParamPPMAST}
    (h : PendingDerivation p c t p') : Circ.toPPMPending p c = some (t, p') := by
  induction h <;> simp_all only [Circ.toPPMPending, PendingRun.flush, Option.map_some, ite_true]

/-- Every successful compilation has a derivation with its exact structural children. In loop
cases the first pass is retained even though only its resource count enters the second pass. -/
theorem PendingDerivation.complete : ∀ (c : Circ) (p : PendingRun) (t : QParamPPMAST)
    (p' : PendingRun), Circ.toPPMPending p c = some (t, p') → PendingDerivation p c t p' := by
  intro c
  induction c with
  | skip => intro p t p' hc; cases hc; exact .skip p
  | X q => intro p t p' hc; cases hc; exact .x p q
  | CX a b => intro p t p' hc; cases hc; exact .cx p a b
  | CCX a b c => intro p t p' hc; cases hc; exact .ccx p a b c
  | H q => intro p t p' hc; cases hc; exact .h p q
  | Rz q k => intro p t p' hc; cases hc; exact .rz p q k
  | measure q r => intro p t p' hc; cases hc; exact .measure p q r
  | call name args place => intro p t p' hc; cases hc; exact .call p name args place
  | prim name args => intro p t p' hc; simp only [Circ.toPPMPending, reduceCtorEq] at hc
  | cifPar v n k q b _ => intro p t p' hc; simp only [Circ.toPPMPending, reduceCtorEq] at hc
  | ctrl a body ih =>
      intro p t p' hc
      cases body <;> simp only [Circ.toPPMPending, reduceCtorEq] at hc
      cases hc
      exact .ctrlRz p _ _ _
  | seq a b iha ihb =>
      intro p t p' hc
      simp only [Circ.toPPMPending] at hc
      rcases ha : Circ.toPPMPending p a with _ | ⟨ta, pa⟩
      · simp only [ha, reduceCtorEq] at hc
      · rcases hb : Circ.toPPMPending pa b with _ | ⟨tb, pb⟩
        · simp only [ha, hb, reduceCtorEq] at hc
        · simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact .seq (iha p ta pa ha) (ihb pa tb pb hb)
  | cif record body ih =>
      intro p t p' hc
      simp only [Circ.toPPMPending, Option.map_eq_some_iff] at hc
      obtain ⟨⟨tb, pb⟩, hb, heq⟩ := hc
      cases heq
      exact .cif (ih _ _ _ hb)
  | embed off body ih =>
      intro p t p' hc
      simp only [Circ.toPPMPending, Option.map_eq_some_iff] at hc
      obtain ⟨⟨tb, pb⟩, hb, heq⟩ := hc
      cases heq
      exact .embed (ih _ _ _ hb)
  | forRange v lo hi body ih =>
      intro p t p' hc
      simp only [Circ.toPPMPending] at hc
      rcases h₀ : Circ.toPPMPending (.emptyAt (.lit 0)) body with _ | ⟨t₀, p₀⟩
      · simp only [h₀, reduceCtorEq] at hc
      · rcases hf : loopFootprint v hi p₀.flushAt.2 with _ | pitch
        · simp only [h₀, hf, reduceCtorEq] at hc
        · by_cases layout : loopLayoutOK v lo p.flushAt.2 pitch = true
          · simp only [h₀, hf, layout, ite_eq_left, Option.map_eq_some_iff] at hc
            obtain ⟨⟨tb, pb⟩, hb, heq⟩ := hc
            cases heq
            exact .forRange (ih _ _ _ h₀) hf layout (ih _ _ _ hb)
          · simp only [h₀, hf, layout, ite_false, reduceCtorEq] at hc
  | forRangeH v lo hi body ih =>
      intro p t p' hc
      simp only [Circ.toPPMPending] at hc
      rcases h₀ : Circ.toPPMPending (.emptyAt (.lit 0)) body with _ | ⟨t₀, p₀⟩
      · simp only [h₀, reduceCtorEq] at hc
      · rcases hf : loopFootprint v hi p₀.flushAt.2 with _ | pitch
        · simp only [h₀, hf, reduceCtorEq] at hc
        · by_cases layout : loopLayoutOK v lo p.flushAt.2 pitch = true
          · simp only [h₀, hf, layout, ite_eq_left, Option.map_eq_some_iff] at hc
            obtain ⟨⟨tb, pb⟩, hb, heq⟩ := hc
            cases heq
            exact .forRangeH (ih _ _ _ h₀) hf layout (ih _ _ _ hb)
          · simp only [h₀, hf, layout, ite_false, reduceCtorEq] at hc
  | forRangeDown v hi body ih =>
      intro p t p' hc
      simp only [Circ.toPPMPending] at hc
      rcases h₀ : Circ.toPPMPending (.emptyAt (.lit 0)) body with _ | ⟨t₀, p₀⟩
      · simp only [h₀, reduceCtorEq] at hc
      · rcases hf : loopFootprint v hi p₀.flushAt.2 with _ | pitch
        · simp only [h₀, hf, reduceCtorEq] at hc
        · by_cases layout : loopLayoutOK v (.lit 0) p.flushAt.2 pitch = true
          · simp only [h₀, hf, layout, ite_eq_left, Option.map_eq_some_iff] at hc
            obtain ⟨⟨tb, pb⟩, hb, heq⟩ := hc
            cases heq
            exact .forRangeDown (ih _ _ _ h₀) hf layout (ih _ _ _ hb)
          · simp only [h₀, hf, layout, ite_false, reduceCtorEq] at hc
  | ite guard a b iha ihb =>
      intro p t p' hc
      simp only [Circ.toPPMPending] at hc
      rcases ha : Circ.toPPMPending (.emptyAt p.flushAt.2) a with _ | ⟨ta, pa⟩
      · simp only [ha, reduceCtorEq] at hc
      · rcases hb : Circ.toPPMPending (.emptyAt p.flushAt.2) b with _ | ⟨tb, pb⟩
        · simp only [ha, hb, reduceCtorEq] at hc
        · simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact .ite (iha _ _ _ ha) (ihb _ _ _ hb)

/-- The derivation graph is equivalent to successful execution of the actual compiler. -/
theorem toPPMPending_iff_derivation (p : PendingRun) (c : Circ)
    (t : QParamPPMAST) (p' : PendingRun) :
    Circ.toPPMPending p c = some (t, p') ↔ PendingDerivation p c t p' :=
  ⟨PendingDerivation.complete c p t p', PendingDerivation.sound⟩

/-- Top-level output is exactly a derivation from the empty run followed by its final flush. -/
theorem toQParamPPMAST_iff_derivation (c : Circ) (p : QParamPPMAST) :
    Circ.toQParamPPMAST c = some p ↔
      ∃ t pending, PendingDerivation .empty c t pending ∧ p = t.appS pending.flush := by
  simp only [Circ.toQParamPPMAST, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨t, pending⟩, hc, heq⟩
    exact ⟨t, pending, PendingDerivation.complete c .empty t pending hc, heq.symm⟩
  · rintro ⟨t, pending, hc, rfl⟩
    exact ⟨(t, pending), hc.sound, rfl⟩

#print axioms PendingDerivation.sound
#print axioms PendingDerivation.complete
#print axioms toPPMPending_iff_derivation
#print axioms toQParamPPMAST_iff_derivation

end FormalRV.QParamPPM
