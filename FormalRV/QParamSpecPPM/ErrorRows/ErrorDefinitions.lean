import FormalRV.QParamSpecPPM.Semantics.ApproximateSpec
import FormalRV.QParamSpec.QParam.QParamCtxCongr
import FormalRV.Verifier.ProofGate

/-!
# Checked definition calls in approximation bounds

This module checks definition calls in explicitly written approximation bounds; `SExpr.evalF` stays the
only numerical interpreter. It defines the checker `check` (over `walk` and `definitionContext`), the
predicate `Resolved`, and the row-level `inputsResolved` and `wellFormed`, and proves
`app_resolution`, `appFun_resolution` and `wellFormed_of_old`. It leaves the function-free
`ErrorInputs` and `ApproximateSpec.errorWellFormed` contracts unchanged.

## What a call check covers

Every call checks the first declaration selected by the actual evaluator, exact arity, distinct formal
names, and both its arguments and body at the evaluator's decremented fuel. Scalar inputs of a helper
must be formal parameters; a caller's sum binder cannot become an undeclared input of the helper. Arrays
and amplitude families keep their explicitly supplied ambient bindings and are checked inside
definitions too. Both branches of an expression conditional are checked, so recursive definitions with a
reachable syntactic cycle are conservatively refused at every finite fuel. This is a name and fuel check,
not an arithmetic-domain check or a proof of a numerical bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.ErrorDefinitions

open FormalRV.QParamSpec.QParamSpec
open ApproximateSpec

/-- The existing expression syntax, with only the two call cases parameterized. -/
def walk
    (app : List String → Ctx → String → List SExpr → Bool)
    (appFun : List String → Ctx → String → List SExpr → SExpr → Bool)
    (bound : List String) (c : Ctx) : SExpr → Bool
  | .var name => bound.contains name || (c.vars.map Prod.fst).contains name
  | .lit _ | .pi | .iota => true
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a
  | .isqrt a | .ilog2 a | .floorE a => walk app appFun bound c a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b
  | .pow a b | .shr a b | .max a b | .min a b | .xor a b | .omega a b =>
      walk app appFun bound c a && walk app appFun bound c b
  | .sum name limit body | .prod name limit body =>
      walk app appFun bound c limit && walk app appFun (name :: bound) c body
  | .idx name i => (c.arrs.map Prod.fst).contains name && walk app appFun bound c i
  | .amp name i => (c.amps.map Prod.fst).contains name && walk app appFun bound c i
  | .app name args => app bound c name args
  | .appFun name args x => appFun bound c name args x
  | .bandRead _ lo hi stride =>
      walk app appFun bound c lo && walk app appFun bound c hi &&
        walk app appFun bound c stride
  | .iteCmp _ l r a b =>
      walk app appFun bound c l && walk app appFun bound c r &&
        walk app appFun bound c a && walk app appFun bound c b

/-- Remove implicit scalar captures at a definition boundary. Family bindings and register
interpretation are the actual explicitly supplied context, unchanged. -/
def definitionContext (c : Ctx) : Ctx := { c with vars := [] }

/-- A total checker whose recursion depth is precisely the function-call fuel consumed by
`SExpr.evalF`. Function-free expressions need no call fuel. -/
def check (de : DefEnv) : Nat → List String → Ctx → SExpr → Bool
  | 0 => ErrorInputs.check
  | fuel + 1 => walk
      (fun bound c name args =>
        match de.find? (fun p => p.1 == name) with
        | none => false
        | some (_, d) =>
            decide (d.params.length = args.length) && decide (d.second = []) &&
              decide d.params.Nodup && args.all (check de fuel bound c) &&
              check de fuel d.params (definitionContext c) d.body)
      (fun bound c name args x =>
        match de.find? (fun p => p.1 == name) with
        | none => false
        | some (_, d) =>
            decide (d.params.length = args.length) && decide (d.second.length = 1) &&
              decide (d.second ++ d.params).Nodup && args.all (check de fuel bound c) &&
              check de fuel bound c x &&
              check de fuel (d.second ++ d.params) (definitionContext c) d.body)

/-- Every call and every scalar/family input in the parsed error expression is resolved with
enough actual evaluator fuel; no implicit scalar input is introduced by a definition call. -/
def Resolved (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) : Prop :=
  check de fuel [] c e = true

instance (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) :
    Decidable (Resolved de fuel c e) :=
  inferInstanceAs (Decidable (check de fuel [] c e = true))

@[simp] theorem check_add (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (a b : SExpr) : check de fuel bound c (.add a b) =
      (check de fuel bound c a && check de fuel bound c b) := by cases fuel <;> rfl

@[simp] theorem check_mul (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (a b : SExpr) : check de fuel bound c (.mul a b) =
      (check de fuel bound c a && check de fuel bound c b) := by cases fuel <;> rfl

@[simp] theorem check_div (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (a b : SExpr) : check de fuel bound c (.div a b) =
      (check de fuel bound c a && check de fuel bound c b) := by cases fuel <;> rfl

@[simp] theorem check_var (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (name : String) : check de fuel bound c (.var name) =
      (bound.contains name || (c.vars.map Prod.fst).contains name) := by cases fuel <;> rfl

@[simp] theorem check_lit (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (n : Nat) : check de fuel bound c (.lit n) = true := by cases fuel <;> rfl

@[simp] theorem check_idx (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (name : String) (i : SExpr) : check de fuel bound c (.idx name i) =
      ((c.arrs.map Prod.fst).contains name && check de fuel bound c i) := by
  cases fuel <;> rfl

@[simp] theorem check_amp (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (name : String) (i : SExpr) : check de fuel bound c (.amp name i) =
      ((c.amps.map Prod.fst).contains name && check de fuel bound c i) := by
  cases fuel <;> rfl

@[simp] theorem check_sum (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (name : String) (limit body : SExpr) : check de fuel bound c (.sum name limit body) =
      (check de fuel bound c limit && check de fuel (name :: bound) c body) := by
  cases fuel <;> rfl

@[simp] theorem check_prod (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (name : String) (limit body : SExpr) : check de fuel bound c (.prod name limit body) =
      (check de fuel bound c limit && check de fuel (name :: bound) c body) := by
  cases fuel <;> rfl

@[simp] theorem resolved_add (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) :
    Resolved de fuel c (.add a b) ↔ Resolved de fuel c a ∧ Resolved de fuel c b := by
  simp [Resolved]

@[simp] theorem resolved_mul (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) :
    Resolved de fuel c (.mul a b) ↔ Resolved de fuel c a ∧ Resolved de fuel c b := by
  simp [Resolved]

@[simp] theorem resolved_div (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) :
    Resolved de fuel c (.div a b) ↔ Resolved de fuel c a ∧ Resolved de fuel c b := by
  simp [Resolved]

theorem Resolved.add {de : DefEnv} {fuel : Nat} {c : Ctx} {a b : SExpr}
    (ha : Resolved de fuel c a) (hb : Resolved de fuel c b) :
    Resolved de fuel c (.add a b) := (resolved_add de fuel c a b).2 ⟨ha, hb⟩

theorem Resolved.mul {de : DefEnv} {fuel : Nat} {c : Ctx} {a b : SExpr}
    (ha : Resolved de fuel c a) (hb : Resolved de fuel c b) :
    Resolved de fuel c (.mul a b) := (resolved_mul de fuel c a b).2 ⟨ha, hb⟩

private theorem walk_of_supplied
    (app : List String → Ctx → String → List SExpr → Bool)
    (appFun : List String → Ctx → String → List SExpr → SExpr → Bool)
    (bound : List String) (c : Ctx) (e : SExpr)
    (h : ErrorInputs.check bound c e = true) : walk app appFun bound c e = true := by
  induction e using SExpr.recAll generalizing bound <;>
    simp_all [ErrorInputs.check, walk]

/-- Every existing function-free input certificate remains valid at every call-fuel budget. -/
theorem of_supplied {c : Ctx} {e : SExpr} (h : ErrorInputs.Supplied c e)
    (de : DefEnv) (fuel : Nat) : Resolved de fuel c e := by
  cases fuel with
  | zero => exact h
  | succ fuel => exact walk_of_supplied _ _ [] c e h

/-- Exact ordinary-call resolution, including the expression interpreter's real evaluation
equation. The recursively returned guards cover both arguments and body at `remaining`, so the
unknown-definition, truncated-arity and zero-call-fuel defaults cannot justify this certificate. -/
theorem app_resolution (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (name : String) (args : List SExpr) (h : check de fuel bound c (.app name args) = true) :
    ∃ remaining entry,
      fuel = remaining + 1 ∧
      de.find? (fun p => p.1 == name) = some entry ∧
      entry.2.params.length = args.length ∧ entry.2.second = [] ∧ entry.2.params.Nodup ∧
      (∀ a ∈ args, check de remaining bound c a = true) ∧
      check de remaining entry.2.params (definitionContext c) entry.2.body = true ∧
      SExpr.evalF de fuel c (.app name args) =
        SExpr.evalF de remaining
          { c with vars := (entry.2.params.zip
              (args.map (SExpr.evalF de remaining c))) ++ c.vars } entry.2.body := by
  cases fuel with
  | zero => simp [check, ErrorInputs.check] at h
  | succ fuel =>
      cases hf : de.find? (fun p => p.1 == name) with
      | none => simp [check, walk, hf] at h
      | some entry =>
          have hs := h
          simp only [check, walk, hf, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true] at hs
          rcases hs with ⟨⟨⟨⟨harity, hsecond⟩, hdistinct⟩, hargs⟩, hbody⟩
          refine ⟨fuel, entry, rfl, rfl, harity, hsecond, hdistinct, hargs, hbody, ?_⟩
          simp only [SExpr.evalF, hf]

/-- The corresponding checked rule for a function-valued definition. Exactly one second
parameter is supplied by the language's single second argument. -/
theorem appFun_resolution (de : DefEnv) (fuel : Nat) (bound : List String) (c : Ctx)
    (name : String) (args : List SExpr) (x : SExpr)
    (h : check de fuel bound c (.appFun name args x) = true) :
    ∃ remaining entry,
      fuel = remaining + 1 ∧
      de.find? (fun p => p.1 == name) = some entry ∧
      entry.2.params.length = args.length ∧ entry.2.second.length = 1 ∧
      (entry.2.second ++ entry.2.params).Nodup ∧
      (∀ a ∈ args, check de remaining bound c a = true) ∧
      check de remaining bound c x = true ∧
      check de remaining (entry.2.second ++ entry.2.params)
        (definitionContext c) entry.2.body = true ∧
      SExpr.evalF de fuel c (.appFun name args x) =
        SExpr.evalF de remaining
          { c with vars := entry.2.second.zip [SExpr.evalF de remaining c x] ++
            entry.2.params.zip (args.map (SExpr.evalF de remaining c)) ++ c.vars }
          entry.2.body := by
  cases fuel with
  | zero => simp [check, ErrorInputs.check] at h
  | succ fuel =>
      cases hf : de.find? (fun p => p.1 == name) with
      | none => simp [check, walk, hf] at h
      | some entry =>
          have hs := h
          simp only [check, walk, hf, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true] at hs
          rcases hs with ⟨⟨⟨⟨⟨harity, hsecond⟩, hdistinct⟩, hargs⟩, hx⟩, hbody⟩
          refine ⟨fuel, entry, rfl, rfl, harity, hsecond, hdistinct, hargs, hx, hbody, ?_⟩
          simp only [SExpr.evalF, hf]

/-- Resolution guards for the optional bound in the actual parsed assertion. -/
def inputsResolved (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion) : Prop :=
  match post.err with
  | none => True
  | some e => Resolved de fuel c e

/-- Opt-in extension of the old well-formedness contract. The real/nonnegative value is read
from the same parsed assertion with the same `SExpr.evalF`; only input resolution is extended. -/
noncomputable def wellFormed (de : DefEnv) (fuel : Nat) (c : Ctx)
    (post : Assertion) : Prop :=
  errorArraysBound c post ∧
    (inputsResolved de fuel c post ∧ match post.err with
    | none => True
    | some e => (SExpr.evalF de fuel c e).im = 0) ∧
    0 ≤ errorValue de fuel c post

theorem wellFormed_of_old {de : DefEnv} {fuel : Nat} {c : Ctx} {post : Assertion}
    (h : errorWellFormed de fuel c post) : wellFormed de fuel c post := by
  refine ⟨h.1, ⟨?_, h.2.1.2⟩, h.2.2⟩
  cases he : post.err with
  | none => simp [inputsResolved, he]
  | some e =>
      simpa only [inputsResolved, he] using!
        of_supplied (by simpa [errorInputsSupplied, he] using! h.2.1.1) de fuel

#verify_clean of_supplied
#verify_clean app_resolution
#verify_clean appFun_resolution
#verify_clean wellFormed_of_old

end FormalRV.QParamSpecPPM.ErrorDefinitions
