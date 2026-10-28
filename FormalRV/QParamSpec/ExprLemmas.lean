import FormalRV.QParamSpec.QParam.QParamAst
import FormalRV.Verifier.ProofGate

/-!
# Shared `Ctx` and `BasisFn` lemmas for the spec language

This module proves, once, the small lemmas about the spec language's variable context and basis states
that every proof column reading a parsed `assumes` or `ensures` needs: reading a variable past an
unrelated binding (`lookupVar_withVar_ne`), a natural number cast through `ℂ` coming back unchanged
(`toN_natCast`), and a sweep of `setAt _ false` setting no bit (`foldl_setAt_false` and its forms). The
controls show that the hypotheses are needed.

`foldl_setAt_false` is the strongest of the three shapes callers used: it assumes the zero only at the
point it concludes about, so the pointwise-`∀` form `foldl_setAt_false_forall` and, by `funext`, the
function-equality form `foldl_setAt_false_eq` are derived from it and keep their callers' statements.
Every statement mentions only `Ctx`, `toN`, `BasisFn` and `setAt` (no gate, circuit or spec), so the
module sits below its consumers in `Audit/`, `Examples/` and `QParamSpec/Basis/`.
-/

namespace FormalRV.QParamSpec.QParamSpec

open Complex

/-! ## §1. `Ctx` — reading a variable past an unrelated binding -/

/-- **A `withVar` UNDER A DIFFERENT NAME IS INVISIBLE TO `lookupVar`.**  The `BEq` form, which is
what `simp` leaves behind after `List.find?_cons`. -/
theorem lookupVar_withVar_ne (c : Ctx) (v s : String) (z : ℂ) (h : (v == s) = false) :
    (c.withVar v z).lookupVar s = c.lookupVar s := by
  simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, h]

/-- The propositional-inequality form, for callers holding `v ≠ s` rather than `(v == s) = false`. -/
theorem lookupVar_withVar_ne' (c : Ctx) (v s : String) (z : ℂ) (h : v ≠ s) :
    (c.withVar v z).lookupVar s = c.lookupVar s :=
  lookupVar_withVar_ne c v s z (by simpa using h)

/-! ## §2. `toN` — a natural that went through `ℂ` comes back unchanged -/

/-- **`toN` INVERTS THE CAST `ℕ → ℂ`.**  Every resource column that compares a parsed numeral
against a `Nat` bound needs this. -/
theorem toN_natCast (m : Nat) : toN ((m : ℕ) : ℂ) = m := by simp [toN, toI]

/-! ## §3. `BasisFn` — a sweep of `setAt _ false` cannot set a bit -/

/-- **THE STRONGEST SHAPE: the zero is assumed only AT THE POINT CONCLUDED ABOUT.**  Folding
`setAt · · false` over any list of wires keeps wire `w` false whenever it started false — the other
wires in the list are irrelevant, which is what lets the `∀`-hypothesis callers instantiate it. -/
theorem foldl_setAt_false : ∀ (L : List Nat) (h : BasisFn) (w : Nat), h w = false →
    L.foldl (fun g v => setAt g v false) h w = false := by
  intro L
  induction L with
  | nil => intro h w hh; exact hh
  | cons x xs ih =>
      intro h w hh
      rw [List.foldl_cons]
      refine ih (setAt h x false) w ?_
      simp only [setAt]
      split <;> simp [hh]

/-- The POINTWISE-`∀` shape (`Examples/DJ/Parsed`'s), derived. -/
theorem foldl_setAt_false_forall : ∀ (ws : List Nat) (f : BasisFn), (∀ k, f k = false) →
    ∀ k, (ws.foldl (fun g w => setAt g w false) f) k = false :=
  fun ws f hf k => foldl_setAt_false ws f k (hf k)

/-- The FUNCTION-EQUALITY shape (`QParamSpec/Basis/Rail`'s), derived by `funext`. -/
theorem foldl_setAt_false_eq : ∀ (ws : List Nat) (g : BasisFn), (∀ j, g j = false) →
    ws.foldl (fun h w => setAt h w false) g = g := by
  intro ws g hg
  funext j
  rw [foldl_setAt_false ws g j (hg j), hg j]

/-! ## ANTI-VACUITY — the hypotheses are load-bearing. -/

/-- WITHOUT the zero at `w` the conclusion is FALSE: a fold that never touches `w` returns what
was there, and what was there can be `true`. -/
theorem foldl_setAt_false_needs_the_hypothesis :
    [1, 2].foldl (fun g v => setAt g v false) (fun _ => true) 0 = true := by decide

/-- AND `lookupVar_withVar_ne` genuinely needs `v ≠ s`: at `v = s` the binding SHADOWS. -/
theorem lookupVar_withVar_shadows (c : Ctx) (s : String) (z : ℂ) :
    (c.withVar s z).lookupVar s = z := by
  simp [Ctx.withVar, Ctx.lookupVar, List.find?_cons]

/-! ## The CI gates the four deleted copies used to carry, now carried once. -/

#verify_clean FormalRV.QParamSpec.QParamSpec.lookupVar_withVar_ne
#verify_clean FormalRV.QParamSpec.QParamSpec.toN_natCast
#verify_clean FormalRV.QParamSpec.QParamSpec.foldl_setAt_false
#verify_clean FormalRV.QParamSpec.QParamSpec.foldl_setAt_false_forall
#verify_clean FormalRV.QParamSpec.QParamSpec.foldl_setAt_false_eq

/-- the three parameter lookups in the callee's context — `rfl`, because `simp` cannot
    reduce a `String` `==` (Bool-valued, not a Decidable prop). -/
theorem majctx_u (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "u" = x := rfl

theorem majctx_v (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "v" = y := rfl

theorem majctx_w (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "w" = z := rfl

end FormalRV.QParamSpec.QParamSpec
