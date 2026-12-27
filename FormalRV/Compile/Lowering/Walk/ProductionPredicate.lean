import FormalRV.Compile.Lowering.Walk.PredicateLowering

/-!
# Lean model of the production predicate shapes

This module models the predicate shapes used by the OCaml `gexpr.ml`: equality is the product of complementary
strict comparisons, and a bit test is its zero/one remainder. `raw` builds the index expression and `lower`
folds it; `raw_sound`, `sound` and `scope_sound` show that folding preserves exact semantics. This is a Lean
model of those rules, not a proof about execution of the OCaml implementation.
-/

namespace FormalRV.Compile.ProductionPredicate

open FormalRV.Shor.Program.GateLang (GExpr GPred VarEnv ArrEnv)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.File (ltI notI)

def raw : GPred → Option IdxExpr
  | .isZero source => do
      let index ← SourceIndex.lower source
      return .mul (notI (ltI index (.lit 0))) (notI (ltI (.lit 0) index))
  | .nonzero source => do return ltI (.lit 0) (← SourceIndex.lower source)
  | .testBit source position => do
      return .mod (.div (← SourceIndex.lower source)
        (.pow (.lit 2) (← SourceIndex.lower position))) (.lit 2)

def lower (predicate : GPred) : Option IdxExpr := (raw predicate).map ArtifactSurface.foldIndex

theorem raw_sound (predicate : GPred) (target : IdxExpr) (vars : VarEnv) (arrays : ArrEnv)
    (accepted : raw predicate = some target) :
    target.eval (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0)
      arrays = if predicate.eval vars arrays then 1 else 0 := by
  cases predicate with
  | isZero source =>
      cases he : SourceIndex.lower source with
      | none => simp [raw, he] at accepted
      | some index =>
          simp [raw, he] at accepted
          subst target
          simp only [notI, ltI, nexpr_eval, ← SourceIndex.sound source index vars arrays he,
            GPred.eval, Nat.zero_sub, Nat.sub_zero, Nat.sub_self, Nat.one_mul]
          by_cases zero : source.eval vars arrays = 0
          · simp [zero]
          · simp only [beq_eq_false_iff_ne.mpr zero, Bool.false_eq_true, ite_false]
            omega
  | nonzero source =>
      cases he : SourceIndex.lower source with
      | none => simp [raw, he] at accepted
      | some index =>
          simp [raw, he] at accepted
          subst target
          simp only [PredicateLowering.positive_bracket,
            ← SourceIndex.sound source index vars arrays he, GPred.eval]
          by_cases zero : source.eval vars arrays = 0 <;> simp [zero]
  | testBit source position =>
      cases he : SourceIndex.lower source with
      | none => simp [raw, he] at accepted
      | some index =>
          cases hp : SourceIndex.lower position with
          | none => simp [raw, he, hp] at accepted
          | some bit =>
              simp [raw, he, hp] at accepted
              subst target
              simp only [nexpr_eval, ← SourceIndex.sound source index vars arrays he,
                ← SourceIndex.sound position bit vars arrays hp, GPred.eval,
                Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
              split <;> have bound := Nat.mod_lt
                (source.eval vars arrays / 2 ^ position.eval vars arrays) (by decide : 0 < 2)
              all_goals omega

theorem sound (predicate : GPred) (target : IdxExpr) (vars : VarEnv) (arrays : ArrEnv)
    (accepted : lower predicate = some target) :
    target.eval (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0)
      arrays = if predicate.eval vars arrays then 1 else 0 := by
  obtain ⟨index, lowered, rfl⟩ := Option.map_eq_some_iff.mp accepted
  rw [ArtifactSurface.foldIndex_correct]
  exact raw_sound predicate index vars arrays lowered

theorem scope_sound (scope : FactorCompilation.Scope env ctx cursor base exports)
    (accepted : lower predicate = some target) :
    env.eval target = if predicate.eval ctx.env ctx.aenv then 1 else 0 := by
  have law := sound predicate target ctx.env ctx.aenv accepted
  simpa only [TranslationValidation.Environment.eval, scope.scalars, scope.arrays] using! law

#verify_clean raw_sound
#verify_clean sound
#verify_clean scope_sound

end FormalRV.Compile.ProductionPredicate
