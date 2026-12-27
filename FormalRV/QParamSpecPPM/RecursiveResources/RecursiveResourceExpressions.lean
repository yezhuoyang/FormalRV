import FormalRV.QParamSpecPPM.RecursiveResources.ResourceFunctionComposition

/-!
# Guarded resource equations for recursive gadgets

Recursive resource equations must keep the guards that stop recursive calls. This module extends the
resource emitter accordingly: `recursiveUnits` finds the recursive gadgets, `guardsRecursion` decides
whether a conditional guards a cycle, `guardExpr` and `Counts.guarded` build guarded counts, and
`deriveRecursive` derives the equations. Other branches keep the conservative reservation convention.
`deriveRecursive_empty`, `guardExpr_value` and `Counts.Value.guarded_nonzero` are the value lemmas. This
does not change the static scoper or certify allocation or quantum semantics.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceExpressions

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GPred GExpr)
open FormalRV.QParamSpec.QParamSpec ResourceUsage

/-- Only the predicate's reads must agree. Unrelated values may be real approximation
budgets or complex specification data, as in the existing local index certificates. -/
def GuardInputs (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (ae : FormalRV.Shor.Program.GateLang.ArrEnv) (context : Ctx) : GPred → Prop
  | .isZero e | .nonzero e => IndexInputs env ae context e
  | .testBit c n => IndexInputs env ae context (.mod (.div c (.pow (.lit 2) n)) (.lit 2))

/-- Members of cycles in the finite, first-order gadget call graph. -/
def recursiveUnits (gs : List PPMGadget) : List String := gs.filterMap fun g ↦ Id.run do
  let mut reached := g.body.calleesOf.eraseDups
  for _ in List.range gs.length do
    reached := (reached ++ gs.flatMap (fun h ↦
      if reached.contains h.name then h.body.calleesOf else [])).eraseDups
  return if reached.contains g.name then some g.name else none

/-- A guard containing a call into a cycle must survive resource derivation. -/
def guardsRecursion (cycles : List String) (a b : QParamPPMAST) : Bool :=
  (a.calleesOf ++ b.calleesOf).any cycles.contains

/-- The existing specification language already expresses all parameter predicates. -/
def guardExpr (g : GPred) (yes no : SExpr) : Except String SExpr := do
  match g with
  | .isZero e => return .iteCmp .eq (← index e) (.lit 0) yes no
  | .nonzero e => return .iteCmp .eq (← index e) (.lit 0) no yes
  | .testBit c n =>
      return .iteCmp .eq (← index (.mod (.div c (.pow (.lit 2) n)) (.lit 2)))
        (.lit 1) yes no

def Counts.guarded (g : GPred) (yes no : Counts) : Except String Counts := do
  return ⟨← guardExpr g yes.meas no.meas, ← guardExpr g yes.frame no.frame,
    ← guardExpr g yes.magicT no.magicT, ← guardExpr g yes.synthEps no.synthEps⟩

/-- Keep recursive calls and loops symbolic, retaining only the guards needed for
recursive termination. Measured conditionals still reserve their entire body. -/
def deriveRecursive (cycles : List String) (functions : List Functions)
    (pending : Option SynthesisNames) : QParamPPMAST → Except String Counts
  | .app a b => do
      let ca ← deriveRecursive cycles functions pending a
      let cb ← deriveRecursive cycles functions pending b
      pure (ca.add cb)
  | .ite g a b => do
      let ca ← deriveRecursive cycles functions pending a
      let cb ← deriveRecursive cycles functions pending b
      if guardsRecursion cycles a b then ca.guarded g cb else pure (ca.add cb)
  | .cond _ b | .embed _ b => deriveRecursive cycles functions pending b
  | .condNot _ b => deriveRecursive cycles functions pending b
  | .forRange v lo hi b | .forRangeH v lo hi b => do
      let lo ← index lo
      let hi ← index hi
      pure ((← deriveRecursive cycles functions pending b).interval v lo hi)
  | .forRangeDown v hi b => do
      let hi ← index hi
      pure ((← deriveRecursive cycles functions pending b).interval v (.lit 0) hi)
  | p => derive functions pending p

/-- With no recursion the previous emitter and all its reservation proofs are unchanged. -/
theorem deriveRecursive_empty (functions : List Functions) (pending : Option SynthesisNames)
    (p : QParamPPMAST) : deriveRecursive [] functions pending p = derive functions pending p := by
  induction p <;> simp_all [deriveRecursive, derive, guardsRecursion]

/-- A nonzero-guarded expression evaluates only the selected resource equation. -/
theorem guardExpr_nonzero_value (s yes no : SExpr)
    (de : DefEnv) (fuel : Nat) (context : Ctx) (n : Nat)
    (value : SExpr.evalF de fuel context s = (n : ℂ)) :
    SExpr.evalF de fuel context (.iteCmp .eq s (.lit 0) no yes) =
      SExpr.evalF de fuel context (if n = 0 then no else yes) := by
  simp only [SExpr.evalF, value, Nat.cast_zero, cmpHolds]
  by_cases hn : n = 0
  · subst n; simp
  · have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp [hn, hc]

/-- Local encapsulation of the recursive/base-case split, at the same evaluator fuel. -/
theorem Counts.Value.guarded_nonzero (e : GExpr) (s : SExpr) (emitted : index e = .ok s)
    (yes no out : Counts) (generated : yes.guarded (.nonzero e) no = .ok out)
    (de : DefEnv) (fuel : Nat) (context : Ctx) (n : Nat)
    (value : SExpr.evalF de fuel context s = (n : ℂ)) (cost : Cost)
    (branch : (if n = 0 then no else yes).Value de fuel context cost) :
    out.Value de fuel context cost := by
  simp only [Counts.guarded, guardExpr, emitted, bind, Except.bind, pure, Except.pure] at generated
  cases generated
  unfold Counts.Value at *
  simp only [guardExpr_nonzero_value s _ _ de fuel context n value]
  by_cases hn : n = 0 <;> simpa [hn] using! branch

/-- Guard preservation applies to arbitrary expression values, including nonzero real
approximation budgets. No zero-error premise is used by this compiler rule. -/
theorem guardExpr_value (g : GPred) (yes no out : SExpr)
    (generated : guardExpr g yes no = .ok out) (de : DefEnv) (fuel : Nat)
    (env : FormalRV.Shor.Program.GateLang.VarEnv) (ae : FormalRV.Shor.Program.GateLang.ArrEnv)
    (context : Ctx) (inputs : GuardInputs env ae context g) :
    SExpr.evalF de fuel context out =
      if g.eval env ae then SExpr.evalF de fuel context yes else SExpr.evalF de fuel context no := by
  cases g with
  | isZero e | nonzero e =>
      cases he : index e with
      | error err => simp [guardExpr, he, bind, Except.bind] at generated
      | ok se =>
        simp [guardExpr, he, bind, Except.bind, pure, Except.pure] at generated
        subst out
        have hv := index_value_local e se he de fuel env ae context inputs
        simp only [SExpr.evalF, hv, Nat.cast_zero, GPred.eval, cmpHolds]
        by_cases hz : e.eval env ae = 0
        · simp [hz]
        · have hc : (e.eval env ae : ℂ) ≠ 0 := by exact_mod_cast hz
          simp [hz, hc]
  | testBit c n =>
      cases he : index (.mod (.div c (.pow (.lit 2) n)) (.lit 2)) with
      | error err => simp [guardExpr, he, bind, Except.bind] at generated
      | ok se =>
        simp [guardExpr, he, bind, Except.bind, pure, Except.pure] at generated
        subst out
        have hv := index_value_local (.mod (.div c (.pow (.lit 2) n)) (.lit 2)) se he
          de fuel env ae context inputs
        simp only [SExpr.evalF, hv, Nat.cast_one, GPred.eval, cmpHolds,
          Nat.testBit_eq_decide_div_mod_eq]
        have hb : GExpr.eval env ae (.mod (.div c (.pow (.lit 2) n)) (.lit 2)) =
            c.eval env ae / 2^(n.eval env ae) % 2 := rfl
        rw [hb]
        norm_cast

#verify_clean deriveRecursive_empty
#verify_clean guardExpr_nonzero_value
#verify_clean Counts.Value.guarded_nonzero
#verify_clean guardExpr_value

end FormalRV.QParamSpecPPM.ResourceExpressions
