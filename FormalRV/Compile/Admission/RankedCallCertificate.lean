import FormalRV.Compile.Admission.RankedCallFuel

/-! Construct a rank certificate by resolving the actual source gadget and inspecting its
body. The call-site bound evaluates the first actual in the caller, before installing any
formal; all remaining arguments, arrays and placements are arbitrary. -/
namespace FormalRV.Compile.RankedCallCertificate

open FormalRV.QParamPPM Instrument SourceExecution
open FormalRV.Shor.Program.GateLang (GExpr MapExpr)

structure Certificate (gadgets : PPMGadgetEnv) (name : String) where
  gadget : PPMGadget
  rank : String
  parameters : List String
  resolved : gadgets.find? (fun g ↦ g.name == name) = some gadget
  formals : gadget.params = rank :: parameters
  admitted : RankedCallAdmission.Admitted name rank gadget.params.length false gadget.body

def generate (gadgets : PPMGadgetEnv) (name : String) : Option (Certificate gadgets name) :=
  match found : gadgets.find? (fun g ↦ g.name == name) with
  | none => none
  | some gadget =>
      match formals : gadget.params with
      | [] => none
      | rank :: parameters => do
          let admitted ←
            RankedCallAdmission.generate name rank gadget.params.length false gadget.body
          return ⟨gadget, rank, parameters, found, formals, admitted.down⟩

def callFuel (ctx : Context) (args : List GExpr) : Nat :=
  (args.head?.map ctx.index).getD 0 + 1

theorem Certificate.body_ready (certificate : Certificate gadgets name) (ctx : Context) :
    SourceFuel.ready (expand gadgets (ctx.index (.var certificate.rank)) ctx
      certificate.gadget.body) = true :=
  RankedCallFuel.ready_bound gadgets certificate.gadget certificate.rank certificate.resolved
    certificate.formals certificate.admitted _ ctx (Nat.le_refl _)

theorem Certificate.call_ready (certificate : Certificate gadgets name) (ctx : Context)
    (args : List GExpr) (placement : MapExpr)
    (arity : certificate.gadget.params.length = args.length) :
    SourceFuel.ready (expand gadgets (callFuel ctx args) ctx (.call name args placement)) =
      true := by
  cases args with
  | nil => simp [certificate.formals] at arity
  | cons arg rest =>
      simp only [callFuel, List.head?_cons, Option.map_some, Option.getD_some, expand,
        expandBody, certificate.resolved, arity, ↓reduceIte]
      apply RankedCallFuel.ready_bound gadgets certificate.gadget certificate.rank
        certificate.resolved certificate.formals certificate.admitted
      simp [Context.called, Context.index, certificate.formals, nexpr_eval]

theorem Certificate.call_stable (certificate : Certificate gadgets name) (ctx : Context)
    (args : List GExpr) (placement : MapExpr)
    (arity : certificate.gadget.params.length = args.length)
    (fuel : Nat) (enough : callFuel ctx args ≤ fuel) :
    expand gadgets fuel ctx (.call name args placement) =
      expand gadgets (callFuel ctx args) ctx (.call name args placement) :=
  SourceFuel.expand_le gadgets ctx _ (certificate.call_ready ctx args placement arity) enough

theorem Certificate.eval_stable (certificate : Certificate gadgets name) (ctx : Context)
    (args : List GExpr) (placement : MapExpr)
    (arity : certificate.gadget.params.length = args.length)
    (leaf : LeafAlgebra α) (fuel : Nat) (enough : callFuel ctx args ≤ fuel) :
    eval leaf gadgets fuel ctx (.call name args placement) =
      eval leaf gadgets (callFuel ctx args) ctx (.call name args placement) :=
  SourceFuel.eval_le leaf gadgets ctx _ (certificate.call_ready ctx args placement arity) enough

#verify_clean generate
#verify_clean Certificate.body_ready
#verify_clean Certificate.call_ready
#verify_clean Certificate.call_stable
#verify_clean Certificate.eval_stable

end FormalRV.Compile.RankedCallCertificate
