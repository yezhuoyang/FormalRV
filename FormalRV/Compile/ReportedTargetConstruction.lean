import FormalRV.Compile.RankedTargetConstruction
import FormalRV.Compile.RecursiveResourceCheck

/-! Uniform target decoding from the actual recursion report. Self edges use the report's
formal/actual associations, so the rank need not be the first formal. The numerical rank
decrease is supplied by the existing report checker; this layer checks emitted control flow.
It does not assert source replay or quantum validity. -/
namespace FormalRV.Compile.ReportedTargetConstruction

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open RecursiveResourceCheck (Report)
open RankedTargetSyntax (positiveUpper)
open RankedTargetConstruction (value bind_value positive_trip)
open TargetBodyProduction

inductive Admitted (report : Report) (family : String) : Bool → List Prog → Type where
  | nil : Admitted report family active []
  | protocol (p : TranslationValidation.Protocol)
      (tail : Admitted report family active rest) :
      Admitted report family active (p.instructions ++ rest)
  | primitive (d : PrimitiveSyntaxComparison.Data)
      (tail : Admitted report family active rest) :
      Admitted report family active (.stmt d.statement :: rest)
  | preparation (species : FormalRV.QParamPPM.MagicSpecies) (band : Band)
      (tail : Admitted report family active rest) :
      Admitted report family active
        (.stmt (.alloc .logical band) :: .stmt (LocalLowering.delivery species band) :: rest)
  | guard (selectors : SelectorSyntaxComparison.Certificate ss ss)
      (body : Admitted report family active p.spine)
      (tail : Admitted report family active rest) :
      Admitted report family active (.guard ss p :: rest)
  | range (fresh : binder ≠ report.rank) (body : Admitted report family active p.spine)
      (tail : Admitted report family active rest) :
      Admitted report family active (.forRange binder lo hi p :: rest)
  | positive (fresh : binder ≠ report.rank)
      (lower : FramedOperandNormalization.index lo = .lit 0)
      (upper : FramedOperandNormalization.index hi = positiveUpper report.rank)
      (body : Admitted report family true p.spine)
      (tail : Admitted report family active rest) :
      Admitted report family active (.forRange binder lo hi p :: rest)
  | call (args : List IdxExpr) (bases : CallConvention.Bases) (edge : args ∈ report.actuals)
      (tail : Admitted report family true rest) :
      Admitted report family true
        (.call report.name (CallConvention.actuals args bases family "LogicalAncilla") :: rest)

def read (report : Report) (family : String) :
    (fuel : Nat) → (active : Bool) → (input : List Prog) →
      Option (Admitted report family active input)
  | 0, _, _ => none
  | _ + 1, _, [] => some .nil
  | fuel + 1, active, input => do
      match found : TranslationValidation.readPrefix input with
      | some (p, rest) =>
          let tail ← read report family fuel active rest
          return (TranslationValidation.readPrefix_sound input p rest found ▸ .protocol p tail)
      | none =>
          match input with
          | .stmt (.alloc .logical band) :: .stmt delivery :: rest =>
              let species ← FlatBodyComparison.preparation band delivery
              let tail ← read report family fuel active rest
              return (by rw [species.2.down]; exact .preparation species.1 band tail)
          | .stmt stmt :: rest =>
              let d ← PrimitiveSyntaxComparison.read stmt
              let tail ← read report family fuel active rest
              return (by rw [d.equal]; exact .primitive d.data tail)
          | .guard ss p :: rest =>
              let selectors ← SelectorSyntaxComparison.generate ss ss
              let body ← read report family fuel active p.spine
              let tail ← read report family fuel active rest
              return .guard selectors body tail
          | .forRange binder lo hi p :: rest =>
              if fresh : binder ≠ report.rank then do
                let tail ← read report family fuel active rest
                if lower : FramedOperandNormalization.index lo = .lit 0 then
                  if upper : FramedOperandNormalization.index hi = positiveUpper report.rank then
                    let body ← read report family fuel true p.spine
                    return .positive fresh lower upper body tail
                  else
                    return .range fresh (← read report family fuel active p.spine) tail
                else
                  return .range fresh (← read report family fuel active p.spine) tail
              else none
          | .call callee actuals :: rest =>
              let parsed ← CallSyntaxComparison.read actuals
              if same : callee = report.name then
                if positive : active = true then
                  if data : parsed.data.dataFamily = family then
                    if logical : parsed.data.logicalFamily = "LogicalAncilla" then
                      if edge : parsed.data.args ∈ report.actuals then do
                        let tail ← read report family fuel true rest
                        return (by
                          rw [same, positive, parsed.equal, CallSyntaxComparison.Data.actuals,
                            data, logical]
                          exact .call parsed.data.args parsed.data.bases edge tail)
                      else none
                    else none
                  else none
                else none
              else none
          | _ => none

noncomputable def construct (admitted : Admitted report family active input)
    (ctx : TargetExecution.Context) (limit fuel : Nat)
    (bounded : value ctx report.rank ≤ limit)
    (positive : active = true → 0 < value ctx report.rank)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla")
    (recursive : ∀ (ctx : TargetExecution.Context), value ctx report.rank ≤ limit →
      0 < value ctx report.rank → ctx.environment.dataFamily = family →
      ctx.logicalFamily = "LogicalAncilla" → ∀ (args : List IdxExpr) (bases : CallConvention.Bases),
      args ∈ report.actuals → Result gadgets fuel ctx
        [.call report.name (CallConvention.actuals args bases family "LogicalAncilla")]) :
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
      apply TargetBodyProduction.range ctx _ _ _ _ (tail ctx bounded positive data logical)
      intro i trip
      exact inside _ (by simpa only [bind_value ctx fresh] using bounded)
        (by intro _; rw [bind_value ctx fresh]; exact positive_trip ctx lower upper trip)
        data logical
  | call args bases edge _ tail =>
      exact append (recursive ctx bounded (positive rfl) data logical args bases edge)
        (tail ctx bounded positive data logical)

structure Certificate (gadgets : List Gadget) (report : Report) (code family : String) where
  checked : RecursiveResourceCheck.Certificate report
  signature : DeclaredCallSignature.Certificate gadgets report.name report.formals code family
  admitted : Admitted report family false signature.gadget.gbody.spine

def generate (gadgets : List Gadget) (report : Report) (code family : String) (budget : Nat) :
    Option (Certificate gadgets report code family) := do
  let checked ← RecursiveResourceCheck.generate report
  let signature ← DeclaredCallSignature.generate gadgets report.name report.formals code family
  let admitted ← read report family budget false signature.gadget.gbody.spine
  return ⟨checked, signature, admitted⟩

noncomputable def Certificate.body (c : Certificate gadgets report code family)
    (fuel : Nat) (ctx : TargetExecution.Context) (bounded : value ctx report.rank ≤ fuel)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla") :
    Result gadgets fuel ctx c.signature.gadget.gbody.spine := by
  induction fuel generalizing ctx with
  | zero =>
      apply construct c.admitted ctx 0 0 bounded (by simp) data logical
      intro ctx bounded positive
      omega
  | succ fuel ih =>
      apply construct c.admitted ctx (fuel + 1) (fuel + 1) bounded (by simp) data logical
      intro caller bounded positive data logical args bases edge
      have resolved := CallConvention.resolved gadgets caller report.name c.signature.gadget
        report.formals args bases code c.signature.dataWidth c.signature.logicalWidth
        c.signature.found (by simpa only [data, logical] using c.signature.shape)
        (c.checked.edges args edge).1
      rw [data, logical] at resolved
      apply TargetBodyProduction.call resolved
      apply ih (CallConvention.enter caller report.formals args bases) _ data logical
      have decreases := c.checked.rank_decreases args edge caller.environment bases
      change value (CallConvention.enter caller report.formals args bases) report.rank =
        value caller report.rank - 1 at decreases
      rw [decreases]
      omega

theorem Certificate.body_decodes (c : Certificate gadgets report code family)
    (ctx : TargetExecution.Context) (data : ctx.environment.dataFamily = family)
    (logical : ctx.logicalFamily = "LogicalAncilla") :
    ∃ budget tree, GuardedTargetExecution.expand gadgets budget (value ctx report.rank)
      ctx c.signature.gadget.gbody.spine = .ok tree :=
  let produced := c.body (value ctx report.rank) ctx (Nat.le_refl _) data logical
  ⟨produced.budget, produced.tree, produced.expands⟩

noncomputable def Certificate.call (c : Certificate gadgets report code family)
    (ctx : TargetExecution.Context) (args : List IdxExpr) (bases : CallConvention.Bases)
    (arity : report.formals.length = args.length)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla") :
    Result gadgets (value (CallConvention.enter ctx report.formals args bases) report.rank + 1)
      ctx [.call report.name (CallConvention.actuals args bases family "LogicalAncilla")] := by
  have resolved := CallConvention.resolved gadgets ctx report.name c.signature.gadget
    report.formals args bases code c.signature.dataWidth c.signature.logicalWidth
    c.signature.found (by simpa only [data, logical] using c.signature.shape) arity
  rw [data, logical] at resolved
  exact TargetBodyProduction.call resolved (c.body _ _ (Nat.le_refl _) data logical)

theorem Certificate.call_stable (c : Certificate gadgets report code family)
    (ctx : TargetExecution.Context) (args : List IdxExpr) (bases : CallConvention.Bases)
    (arity : report.formals.length = args.length)
    (data : ctx.environment.dataFamily = family) (logical : ctx.logicalFamily = "LogicalAncilla")
    (extraBudget extraFuel : Nat) :
    let produced := c.call ctx args bases arity data logical
    GuardedTargetExecution.expand gadgets (produced.budget + extraBudget)
      (value (CallConvention.enter ctx report.formals args bases) report.rank + 1 + extraFuel)
      ctx [.call report.name (CallConvention.actuals args bases family "LogicalAncilla")] =
        .ok produced.tree := by
  dsimp only
  exact TargetFuel.expand_add _ _ _ _ _ _ _ _
    (c.call ctx args bases arity data logical).expands

#verify_clean read
#verify_clean construct
#verify_clean generate
#verify_clean Certificate.body
#verify_clean Certificate.body_decodes
#verify_clean Certificate.call
#verify_clean Certificate.call_stable

end FormalRV.Compile.ReportedTargetConstruction
