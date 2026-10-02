import FormalRV.Compile.RankedTargetSyntax
import FormalRV.Compile.TargetFuel

/-! Construct recursive target decoding by induction on the first parameter. Admission is
finite and independent of parameter values; neither recursive body decoding nor successful
expansion is an input. This layer proves decoding, not protocol quantum correctness. -/
namespace FormalRV.Compile.RankedTargetConstruction

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open RankedTargetSyntax TargetBodyProduction
open TranslationValidation (Environment)

def value (ctx : TargetExecution.Context) (rank : String) : Nat :=
  ctx.environment.eval (.var rank)

theorem bind_value (ctx : TargetExecution.Context) (fresh : binder ≠ rank) (n : Nat) :
    value (bind ctx binder n) rank = value ctx rank := by
  simp [value, TargetBodyProduction.bind, Environment.eval, nexpr_eval, List.lookup,
    beq_eq_false_iff_ne.mpr (Ne.symm fresh)]

theorem enter_value (ctx : TargetExecution.Context) (rank : String) (params : List String)
    (args : List IdxExpr) (bases : CallConvention.Bases) :
    value (CallConvention.enter ctx (rank :: params)
      (.sub (.var rank) (.lit 1) :: args) bases) rank = value ctx rank - 1 := by
  simp [value, CallConvention.enter, CallConvention.environment, Environment.eval, nexpr_eval]

theorem positive_trip (ctx : TargetExecution.Context)
    (lower : FramedOperandNormalization.index lo = .lit 0)
    (upper : FramedOperandNormalization.index hi = positiveUpper rank)
    (inside : i < ctx.environment.eval hi - ctx.environment.eval lo) :
    0 < value ctx rank := by
  rw [← FramedOperandNormalization.index_eval ctx.environment hi,
    ← FramedOperandNormalization.index_eval ctx.environment lo, lower, upper] at inside
  change i < (1 - (1 - value ctx rank)) - 0 at inside
  omega

noncomputable def construct (admitted : Admitted name rank family arity active input)
    (ctx : TargetExecution.Context) (limit fuel : Nat)
    (bounded : value ctx rank ≤ limit) (positive : active = true → 0 < value ctx rank)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla")
    (recursive : ∀ (ctx : TargetExecution.Context), value ctx rank ≤ limit →
      0 < value ctx rank → ctx.environment.dataFamily = family →
      ctx.logicalFamily = "LogicalAncilla" → ∀ (args : List IdxExpr) (bases : CallConvention.Bases),
      args.length + 1 = arity → Result gadgets fuel ctx [.call name (CallConvention.actuals
        (.sub (.var rank) (.lit 1) :: args) bases family "LogicalAncilla")]) :
    Result gadgets fuel ctx input := by
  induction admitted generalizing ctx with
  | nil => exact TargetBodyProduction.nil
  | protocol p _ ih => exact protocol p (ih ctx bounded positive data logical)
  | primitive d _ ih => exact primitive d (ih ctx bounded positive data logical)
  | preparation species band _ ih =>
      exact preparation species band (ih ctx bounded positive data logical)
  | guard selectors _ _ inside tail =>
      exact guard selectors (inside ctx bounded positive data logical)
        (tail ctx bounded positive data logical)
  | range fresh _ _ inside tail =>
      apply TargetBodyProduction.range ctx _ _ _ _ (tail ctx bounded positive data logical)
      intro i trip
      exact inside _ (by simpa only [bind_value ctx fresh] using bounded)
        (by simpa only [bind_value ctx fresh] using positive) data logical
  | positive fresh lower upper _ _ inside tail =>
      apply TargetBodyProduction.range ctx _ _ _ _
        (tail ctx bounded positive data logical)
      intro i trip
      exact inside _ (by simpa only [bind_value ctx fresh] using bounded)
        (by intro _; rw [bind_value ctx fresh]; exact positive_trip ctx lower upper trip)
        data logical
  | call args bases length _ tail =>
      exact append (recursive ctx bounded (positive rfl) data logical args bases length)
        (tail ctx bounded positive data logical)

structure Certificate (gadgets : List Gadget) (name rank : String) (params : List String)
    (code family : String) where
  signature : DeclaredCallSignature.Certificate gadgets name (rank :: params) code family
  admitted : Admitted name rank family (params.length + 1) false signature.gadget.gbody.spine

def generate (gadgets : List Gadget) (name rank : String) (params : List String)
    (code family : String) (budget : Nat) :
    Option (Certificate gadgets name rank params code family) := do
  let signature ← DeclaredCallSignature.generate gadgets name (rank :: params) code family
  let admitted ← RankedTargetSyntax.generate name rank family (params.length + 1) budget false
    signature.gadget.gbody.spine
  return ⟨signature, admitted⟩

noncomputable def Certificate.body (c : Certificate gadgets name rank params code family)
    (fuel : Nat) (ctx : TargetExecution.Context) (bounded : value ctx rank ≤ fuel)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla") :
    Result gadgets fuel ctx c.signature.gadget.gbody.spine := by
  induction fuel generalizing ctx with
  | zero =>
      apply construct c.admitted ctx 0 0 bounded (by simp) data logical
      intro ctx bounded positive
      omega
  | succ fuel ih =>
      apply construct c.admitted ctx (fuel + 1) (fuel + 1) bounded (by simp) data logical
      intro caller bounded positive data logical args bases arity
      have resolved := CallConvention.resolved gadgets caller name c.signature.gadget
        (rank :: params) (.sub (.var rank) (.lit 1) :: args) bases code
        c.signature.dataWidth c.signature.logicalWidth c.signature.found
        (by simpa only [data, logical] using c.signature.shape)
        (by simp only [List.length_cons]; omega)
      rw [data, logical] at resolved
      exact call resolved (ih _ (by rw [enter_value]; omega) data logical)

noncomputable def Certificate.call (c : Certificate gadgets name rank params code family)
    (ctx : TargetExecution.Context) (first : IdxExpr) (args : List IdxExpr)
    (bases : CallConvention.Bases) (arity : params.length = args.length)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla") :
    Result gadgets (ctx.environment.eval first + 1) ctx
      [.call name (CallConvention.actuals (first :: args) bases family "LogicalAncilla")] := by
  have resolved := CallConvention.resolved gadgets ctx name c.signature.gadget
    (rank :: params) (first :: args) bases code c.signature.dataWidth c.signature.logicalWidth
    c.signature.found (by simpa only [data, logical] using c.signature.shape)
    (by simp only [List.length_cons, arity])
  rw [data, logical] at resolved
  apply TargetBodyProduction.call resolved
  apply c.body (ctx.environment.eval first)
    (CallConvention.enter ctx (rank :: params) (first :: args) bases) _ data logical
  simp [value, CallConvention.enter, CallConvention.environment, Environment.eval, nexpr_eval]

theorem Certificate.call_decodes (c : Certificate gadgets name rank params code family)
    (ctx : TargetExecution.Context) (first : IdxExpr) (args : List IdxExpr)
    (bases : CallConvention.Bases) (arity : params.length = args.length)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand gadgets budget (ctx.environment.eval first + 1)
      ctx [.call name (CallConvention.actuals (first :: args) bases family "LogicalAncilla")] =
        .ok tree :=
  let produced := c.call ctx first args bases arity data logical
  ⟨produced.budget, produced.tree, produced.expands⟩

theorem Certificate.call_stable (c : Certificate gadgets name rank params code family)
    (ctx : TargetExecution.Context) (first : IdxExpr) (args : List IdxExpr)
    (bases : CallConvention.Bases) (arity : params.length = args.length)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla")
    (extraBudget extraFuel : Nat) :
    let produced := c.call ctx first args bases arity data logical
    GuardedTargetExecution.expand gadgets (produced.budget + extraBudget)
      (ctx.environment.eval first + 1 + extraFuel) ctx
      [.call name (CallConvention.actuals (first :: args) bases family "LogicalAncilla")] =
        .ok produced.tree := by
  dsimp only
  exact TargetFuel.expand_add _ _ _ _ _ _ _ _
    (c.call ctx first args bases arity data logical).expands

#verify_clean bind_value
#verify_clean enter_value
#verify_clean positive_trip
#verify_clean construct
#verify_clean generate
#verify_clean Certificate.body
#verify_clean Certificate.call
#verify_clean Certificate.call_decodes
#verify_clean Certificate.call_stable

end FormalRV.Compile.RankedTargetConstruction
