import FormalRV.QParamSpecPPM.ErrorDefinitions
import FormalRV.QParamSpec.DefEnvCongr

/-! Accepted error definitions cannot obtain a smaller numerical budget by exhausting the
existing evaluator's call fuel. This proves stability of `SExpr.evalF` itself, at arbitrary runtime
contexts, using the checked resolution tree. No replacement numeric evaluator is introduced. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpecPPM.ErrorDefinitions

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.DefCongr

/-- Once the checked expression has sufficient call fuel, any additional fuel leaves its value
unchanged. The runtime context is arbitrary, which lets the induction follow actual evaluated
argument bindings and actual sum/product iteration values without inventing a second evaluator. -/
theorem evalF_stable (de : DefEnv) : ∀ (fuel : Nat) (e : SExpr)
    (bound : List String) (c : Ctx), check de fuel bound c e = true →
    ∀ (extra : Nat) (actual : Ctx),
      SExpr.evalF de (fuel + extra) actual e = SExpr.evalF de fuel actual e := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ihfuel =>
      intro e
      induction e using SExpr.recAll with
      | var name | lit n | pi | iota =>
          intro bound c h extra actual
          simp only [SExpr.evalF]
      | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
      | isqrt a ih | ilog2 a ih | floorE a ih =>
          intro bound c h extra actual
          have ha : check de fuel bound c a = true := by
            cases fuel <;> simpa only [check, walk, ErrorInputs.check] using h
          simp only [SExpr.evalF, ih bound c ha extra actual]
      | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
      | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
      | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
          intro bound c h extra actual
          have hab : check de fuel bound c a = true ∧ check de fuel bound c b = true := by
            cases fuel <;> simpa only [check, walk, ErrorInputs.check, Bool.and_eq_true] using h
          simp only [SExpr.evalF, iha bound c hab.1 extra actual,
            ihb bound c hab.2 extra actual]
      | idx name i ih | amp name i ih =>
          intro bound c h extra actual
          have hi : check de fuel bound c i = true := by
            cases fuel <;>
              simp only [check, walk, ErrorInputs.check, Bool.and_eq_true] at h ⊢ <;>
              exact h.2
          simp only [SExpr.evalF, ih bound c hi extra actual]
      | bandRead space lo hi step ihlo ihhi ihstep =>
          intro bound c h extra actual
          have hs : (check de fuel bound c lo = true ∧ check de fuel bound c hi = true) ∧
              check de fuel bound c step = true := by
            cases fuel <;> simpa only [check, walk, ErrorInputs.check, Bool.and_eq_true] using h
          simp only [SExpr.evalF, ihlo bound c hs.1.1 extra actual,
            ihhi bound c hs.1.2 extra actual, ihstep bound c hs.2 extra actual]
      | iteCmp op l r a b ihl ihr iha ihb =>
          intro bound c h extra actual
          have hs : ((check de fuel bound c l = true ∧ check de fuel bound c r = true) ∧
              check de fuel bound c a = true) ∧ check de fuel bound c b = true := by
            cases fuel <;> simpa only [check, walk, ErrorInputs.check, Bool.and_eq_true] using h
          simp only [SExpr.evalF, ihl bound c hs.1.1.1 extra actual,
            ihr bound c hs.1.1.2 extra actual, iha bound c hs.1.2 extra actual,
            ihb bound c hs.2 extra actual]
      | sum name limit body ihlimit ihbody | prod name limit body ihlimit ihbody =>
          intro bound c h extra actual
          have hs : check de fuel bound c limit = true ∧
              check de fuel (name :: bound) c body = true := by
            cases fuel <;> simpa only [check, walk, ErrorInputs.check, Bool.and_eq_true] using h
          simp only [SExpr.evalF, ihlimit bound c hs.1 extra actual,
            fun z => ihbody (name :: bound) c hs.2 extra (actual.withVar name z)]
      | app name args _ =>
          intro bound c h extra actual
          obtain ⟨remaining, entry, hfuel, hfind, _, _, _, hargs, hbody, _⟩ :=
            app_resolution de fuel bound c name args h
          subst fuel
          have hlt : remaining < remaining + 1 := Nat.lt_succ_self _
          have hvals : args.map (SExpr.evalF de (remaining + extra) actual) =
              args.map (SExpr.evalF de remaining actual) := by
            apply List.map_congr_left
            intro a ha
            exact ihfuel remaining hlt a bound c (hargs a ha) extra actual
          rw [Nat.succ_add, evalF_app_unfold, evalF_app_unfold, hfind]
          simp only [hvals]
          exact ihfuel remaining hlt entry.2.body entry.2.params (definitionContext c)
            hbody extra _
      | appFun name args x _ _ =>
          intro bound c h extra actual
          obtain ⟨remaining, entry, hfuel, hfind, _, _, _, hargs, hx, hbody, _⟩ :=
            appFun_resolution de fuel bound c name args x h
          subst fuel
          have hlt : remaining < remaining + 1 := Nat.lt_succ_self _
          have hvals : args.map (SExpr.evalF de (remaining + extra) actual) =
              args.map (SExpr.evalF de remaining actual) := by
            apply List.map_congr_left
            intro a ha
            exact ihfuel remaining hlt a bound c (hargs a ha) extra actual
          have hxval := ihfuel remaining hlt x bound c hx extra actual
          rw [Nat.succ_add, evalF_appFun_unfold, evalF_appFun_unfold, hfind]
          simp only [hvals, hxval]
          exact ihfuel remaining hlt entry.2.body (entry.2.second ++ entry.2.params)
            (definitionContext c) hbody extra _

theorem Resolved.evalF_stable {de : DefEnv} {fuel : Nat} {c : Ctx} {e : SExpr}
    (h : Resolved de fuel c e) (extra : Nat) :
    SExpr.evalF de (fuel + extra) c e = SExpr.evalF de fuel c e :=
  ErrorDefinitions.evalF_stable de fuel e [] c h extra c

/-- The validated arity supplies every formal name in the actual context constructed by
`evalF`; the evaluator's truncating `zip` cannot silently leave a formal unbound. -/
theorem parameter_names (de : DefEnv) (fuel : Nat) (c : Ctx) (d : Defn)
    (args : List SExpr) (harity : d.params.length = args.length) :
    (d.params.zip (args.map (SExpr.evalF de fuel c))).map Prod.fst = d.params := by
  apply List.map_fst_zip
  simpa only [List.length_map] using Nat.le_of_eq harity

/-- Accepted fuel may be increased without changing the actual budget value. -/
theorem Resolved.evalF_stable_of_le {de : DefEnv} {fuel : Nat} {c : Ctx} {e : SExpr}
    (h : Resolved de fuel c e) (larger : Nat) (hle : fuel ≤ larger) :
    SExpr.evalF de larger c e = SExpr.evalF de fuel c e := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact h.evalF_stable extra

#verify_clean evalF_stable
#verify_clean Resolved.evalF_stable
#verify_clean parameter_names
#verify_clean Resolved.evalF_stable_of_le

end FormalRV.QParamSpecPPM.ErrorDefinitions
