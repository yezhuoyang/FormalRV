import FormalRV.QParamSpecPPM.Resources.ResourceUsage
import FormalRV.QParamSpec.QParam.QParamEval

/-!
# Resource expressions in the specification language

This module derives resource expressions in the specification language. `index` translates indices,
`Counts` with `Counts.add` and `Counts.interval` holds the derived counts, `Functions` and
`SynthesisNames` describe calls and pending synthesis, `derive` computes the counts and `render` prints
them. Loop counts are differences of prefix sums, so both bounds are evaluated outside the loop binder,
and no caller expression is substituted beneath a new binder; calls use ordinary specification function
application. `interval_value` and `interval_meas_reserved` are the value lemmas.

## Scope

The derivation is syntax, not a resource certificate. Its results must be checked against
`ResourceUsage.reserved`, and unresolved synthesis profiles remain explicit obligations.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceExpressions

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec

/-- Embed natural index arithmetic, preserving truncated subtraction and remainder at zero. -/
def index : GExpr → Except String SExpr
  | .var v => pure (.var v)
  | .lit n => pure (.lit n)
  | .add a b => return .add (← index a) (← index b)
  | .sub a b => return .max (.lit 0) (.sub (← index a) (← index b))
  | .mul a b => return .mul (← index a) (← index b)
  | .div a b => return .fdiv (← index a) (← index b)
  | .pow a b => return .pow (← index a) (← index b)
  | .mod a b => do
      let a ← index a
      let b ← index b
      pure (.iteCmp .eq b (.lit 0) a (.mod a b))
  | .idx name i => return .idx name (← index i)
  | .ifLt a b x y => return .iteCmp .lt (← index a) (← index b) (← index x) (← index y)
  | .recBand .. => throw "record-dependent resource bounds require a record-context certificate"
  | .tableMax .. => throw "a table maximum has no resource expression"

structure Counts where
  meas : SExpr := .lit 0
  frame : SExpr := .lit 0
  magicT : SExpr := .lit 0
  synthEps : SExpr := .lit 0
  deriving Lean.ToExpr

def add (a b : SExpr) : SExpr :=
  match a, b with
  | .lit 0, b => b
  | a, .lit 0 => a
  | .lit a, .lit b => .lit (a + b)
  | a, b => .add a b

def Counts.add (a b : Counts) : Counts :=
  ⟨ResourceExpressions.add a.meas b.meas, ResourceExpressions.add a.frame b.frame,
    ResourceExpressions.add a.magicT b.magicT, ResourceExpressions.add a.synthEps b.synthEps⟩

/-- Each summation binds only its body; a bound mentioning an outer `v` remains outside. -/
def interval (v : String) (lo hi body : SExpr) : SExpr :=
  .max (.lit 0) (.sub (.sum v hi body) (.sum v lo body))

def Counts.interval (v : String) (lo hi : SExpr) (c : Counts) : Counts :=
  let wrap : SExpr → SExpr
    | .lit 0 => .lit 0
    | e => ResourceExpressions.interval v lo hi e
  ⟨wrap c.meas, wrap c.frame, wrap c.magicT, wrap c.synthEps⟩

/-- Generated function names, with the actual gadget parameter list for arity checking. -/
structure Functions where
  unit : String
  params : List String
  meas : String
  frame : String
  magicT : String
  synthEps : String
  synthesis : Bool := true

/-- No numerical policy is inferred. These arrays must be supplied and certified by a policy. -/
structure SynthesisNames where
  meas : String
  frame : String
  error : String

def derive (functions : List Functions) (pending : Option SynthesisNames) :
    QParamPPMAST → Except String Counts
  | .nop => pure {}
  | .meas _ _ | .measP _ _ => pure { meas := .lit 1 }
  | .frameP _ => pure { frame := .lit 1 }
  | .prepMagic .cczState _ => throw "CCZ resource is not a single T state"
  | .prepMagic .tState _ => pure { magicT := .lit 1 }
  | .prepMagic .yState _ => pure {}
  | .parityC _ _ _ _ _ => pure {}
  | .prepAutoCcz _ => throw "AutoCCZ resource is not a single T state"
  | .app a b | .ite _ a b => do
      let a ← derive functions pending a
      let b ← derive functions pending b
      pure (a.add b)
  | .cond _ b | .embed _ b => derive functions pending b
  | .condNot _ b => derive functions pending b
  | .forRange v lo hi b | .forRangeH v lo hi b => do
      let lo ← index lo
      let hi ← index hi
      pure ((← derive functions pending b).interval v lo hi)
  | .forRangeDown v hi b => do
      let hi ← index hi
      pure ((← derive functions pending b).interval v (.lit 0) hi)
  | .call name args _ => do
      let some f := functions.find? (fun f => f.unit == name)
        | throw s!"unresolved resource call `{name}`"
      if f.params.length != args.length then throw s!"resource call arity `{name}`"
      let args ← args.mapM index
      pure ⟨.app f.meas args, .app f.frame args, .app f.magicT args,
        if f.synthesis then .app f.synthEps args else .lit 0⟩
  | .ppmRot _ _ e magic _ _ _ _ => do
      let some names := pending
        | throw "physical resource count needs a resolved synthesis implementation"
      let e ← index e
      pure ⟨.idx names.meas e, .idx names.frame e, ← index magic, .idx names.error e⟩
  | .gate _ | .rot _ | .frameC _ => throw "unresolved instruction in resource derivation"

/-- A printer for precisely the existing expression fragment emitted above. -/
def render : SExpr → Except String String
  | .var v => pure v
  | .lit n => pure (toString n)
  | .add a b => return "(" ++ (← render a) ++ " + " ++ (← render b) ++ ")"
  | .sub a b => return "(" ++ (← render a) ++ " - " ++ (← render b) ++ ")"
  | .mul a b => return "(" ++ (← render a) ++ " * " ++ (← render b) ++ ")"
  | .fdiv a b => return "(" ++ (← render a) ++ " // " ++ (← render b) ++ ")"
  | .mod a b => return "(" ++ (← render a) ++ " % " ++ (← render b) ++ ")"
  | .pow a b => return "(" ++ (← render a) ++ " ^ " ++ (← render b) ++ ")"
  | .max a b => return "max(" ++ (← render a) ++ ", " ++ (← render b) ++ ")"
  | .idx name i => return name ++ "[" ++ (← render i) ++ "]"
  | .sum v n b => return "(Σ " ++ v ++ " < " ++ (← render n) ++ " . " ++ (← render b) ++ ")"
  | .app name args => return name ++ "(" ++ String.intercalate ", " (← args.mapM render) ++ ")"
  | .iteCmp .lt a b x y => return "(if " ++ (← render a) ++ " < " ++ (← render b) ++
      " then " ++ (← render x) ++ " else " ++ (← render y) ++ ")"
  | .iteCmp .eq a b x y => return "(if " ++ (← render a) ++ " = " ++ (← render b) ++
      " then " ++ (← render x) ++ " else " ++ (← render y) ++ ")"
  | _ => throw "unsupported authored resource expression"

private theorem range_sum_add (g : Nat → Nat) (a b : Nat) :
    ((List.range (a + b)).map g).sum = ((List.range a).map g).sum +
      ((List.range b).map (fun k => g (a + k))).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  simp [Function.comp_def]

private theorem range_sum_sub (g : Nat → Nat) (lo hi : Nat) :
    ((List.range hi).map g).sum - ((List.range lo).map g).sum =
      ((List.range (hi - lo)).map (fun k => g (lo + k))).sum := by
  by_cases h : lo ≤ hi
  · have hp := range_sum_add g lo (hi - lo)
    rw [show lo + (hi - lo) = hi by omega] at hp
    omega
  · have hp := range_sum_add g hi (lo - hi)
    rw [show hi + (lo - hi) = lo by omega] at hp
    rw [show hi - lo = 0 by omega]
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    omega

/-- Prefix-difference emission agrees with the actual finite sequence of loop binder values. -/
theorem interval_value (de : DefEnv) (fuel : Nat) (context : Ctx)
    (v : String) (lo hi body : SExpr) (l h : Nat) (g : Nat → Nat)
    (hl : SExpr.evalF de fuel context lo = (l : ℂ))
    (hh : SExpr.evalF de fuel context hi = (h : ℂ))
    (hb : ∀ k : Nat, SExpr.evalF de fuel (context.withVar v (k : ℂ)) body = (g k : ℂ)) :
    SExpr.evalF de fuel context (interval v lo hi body) =
      ((((List.range (h - l)).map (fun k => g (l + k))).sum : Nat) : ℂ) := by
  have hlo := evalF_sum_nat de fuel context v lo body l g
    (by simp only [hl, toN, toI_natCast, Int.toNat_natCast]) (fun k _ => hb k)
  have hhi := evalF_sum_nat de fuel context v hi body h g
    (by simp only [hh, toN, toI_natCast, Int.toNat_natCast]) (fun k _ => hb k)
  rw [interval, evalF_max_any, evalF_lit_any, evalF_sub_any, hhi, hlo]
  simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re]
  by_cases hs : ((List.range l).map g).sum ≤ ((List.range h).map g).sum
  · have hle : ((((List.range l).map g).sum : Nat) : ℝ) ≤
        (((List.range h).map g).sum : Nat) := by exact_mod_cast hs
    rw [ite_eq_left (sub_nonneg.mpr hle)]
    rw [← Nat.cast_sub hs, range_sum_sub]
  · have hlt : ((((List.range h).map g).sum : Nat) : ℝ) <
        (((List.range l).map g).sum : Nat) := by exact_mod_cast (Nat.lt_of_not_ge hs)
    rw [ite_eq_right (not_le.mpr (sub_neg.mpr hlt))]
    have hz := range_sum_sub g l h
    rw [Nat.sub_eq_zero_of_le (by omega)] at hz
    rw [← hz]
    simp only [Nat.cast_zero]

#verify_clean interval_value

private theorem sum_meas (xs : List ResourceUsage.Cost) :
    (ResourceUsage.Cost.sum xs).meas = (xs.map ResourceUsage.Cost.meas).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ResourceUsage.Cost.sum, ResourceUsage.Cost.add, ih]

/-- A proved per-trip expression lifts to the existing reserved measurement count of the loop.
The bounds and body use the actual runtime environments; no free binder is evaluated once. -/
theorem interval_meas_reserved (de : DefEnv) (fuel : Nat) (context : Ctx)
    (env : VarEnv) (ae : ArrEnv) (v : String) (lo hi : GExpr) (body : QParamPPMAST)
    (specLo specHi specBody : SExpr)
    (hl : SExpr.evalF de fuel context specLo = (lo.eval env ae : ℂ))
    (hh : SExpr.evalF de fuel context specHi = (hi.eval env ae : ℂ))
    (hb : ∀ k : Nat, SExpr.evalF de fuel (context.withVar v (k : ℂ)) specBody =
      ((ResourceUsage.reserved ((v, k) :: env) ae body).meas : ℂ)) :
    SExpr.evalF de fuel context (interval v specLo specHi specBody) =
      ((ResourceUsage.reserved env ae (.forRange v lo hi body)).meas : ℂ) := by
  simpa only [ResourceUsage.reserved, ResourceUsage.costAt, sum_meas,
    List.map_map, Function.comp_def] using!
    interval_value de fuel context v specLo specHi specBody (lo.eval env ae) (hi.eval env ae)
      (fun k => (ResourceUsage.reserved ((v, k) :: env) ae body).meas) hl hh hb

#verify_clean interval_meas_reserved

end FormalRV.QParamSpecPPM.ResourceExpressions
