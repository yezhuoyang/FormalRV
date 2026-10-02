import FormalRV.QParamSpecPPM.RetainedResourceExecution

/-! One structural reservation proof encapsulates all non-call instructions. The only client
work is to supply the budgets of actual calls under the environments where they occur. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RetainedResourceExecution

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv MapExpr)
open ResourceUsage

abbrev CallCost := VarEnv → String → List GExpr → MapExpr → Cost

def fold (calls : CallCost) (env : VarEnv) (ae : ArrEnv) : QParamPPMAST → Cost
  | .meas _ _ | .measP _ _ => ⟨1, 0, 0⟩
  | .frameP _ => ⟨0, 1, 0⟩
  | .prepMagic sp _ => ⟨0, 0, if sp == .tState then 1 else 0⟩
  | .app a b | .ite _ a b => (fold calls env ae a).add (fold calls env ae b)
  | .cond _ b | .embed _ b => fold calls env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      Cost.sum ((List.range (hi.eval env ae-lo.eval env ae)).map fun k ↦
        fold calls ((v, lo.eval env ae+k)::env) ae b)
  | .forRangeDown v hi b =>
      Cost.sum ((List.range (hi.eval env ae)).reverse.map fun k ↦
        fold calls ((v, k)::env) ae b)
  | .call name args placement => calls env name args placement
  | _ => {}

/-- Unsupported leaves are false. Call obligations are indexed by the actual loop binders. -/
def CallInputs (gs : List PPMGadget) (ae : ArrEnv) (calls : CallCost) (env : VarEnv) :
    QParamPPMAST → Prop
  | .nop | .meas _ _ | .measP _ _ | .frameP _ => True
  | .prepMagic sp _ => sp != .cczState
  | .app a b | .ite _ a b => CallInputs gs ae calls env a ∧ CallInputs gs ae calls env b
  | .cond _ b | .embed _ b => CallInputs gs ae calls env b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      ∀ k ∈ List.range (hi.eval env ae-lo.eval env ae),
        CallInputs gs ae calls ((v, lo.eval env ae+k)::env) b
  | .forRangeDown v hi b => ∀ k ∈ (List.range (hi.eval env ae)).reverse,
        CallInputs gs ae calls ((v, k)::env) b
  | .call name args placement => Budget gs ae env (.call name args placement)
      (calls env name args placement)
  | _ => False

theorem Budget.of_calls (gs : List PPMGadget) (ae : ArrEnv) (calls : CallCost)
    (env : VarEnv) (p : QParamPPMAST) (inputs : CallInputs gs ae calls env p) :
    Budget gs ae env p (fold calls env ae p) := by
  induction p generalizing env with
  | nop | meas q r | measP ps r | frameP fr => exact Budget.resolved gs ae env _ rfl
  | prepMagic sp q =>
      exact Budget.resolved gs ae env _ inputs
  | app a b iha ihb => exact (iha env inputs.1).app (ihb env inputs.2)
  | ite g a b iha ihb => exact (iha env inputs.1).ite_reserved (ihb env inputs.2)
  | cond bit p ih => exact (ih env inputs).cond
  | embed off p ih => exact (ih env inputs).embed
  | forRange v lo hi p ih => exact Budget.forRange _ (fun k hk ↦ ih _ (inputs k hk))
  | forRangeH v lo hi p ih => exact Budget.forRangeH _ (fun k hk ↦ ih _ (inputs k hk))
  | forRangeDown v hi p ih => exact Budget.forRangeDown _ (fun k hk ↦ ih _ (inputs k hk))
  | call name args placement => exact inputs
  | _ => exact False.elim inputs

/-- Finite witnesses for straight-line call composition; call-free subtrees may contain
arbitrary loops and conditionals. Recursive clients construct call witnesses by induction. -/
def SequenceWitnesses (gs : List PPMGadget) (ae : ArrEnv) (env : VarEnv) : QParamPPMAST → Prop
  | .app a b => SequenceWitnesses gs ae env a ∧ SequenceWitnesses gs ae env b
  | .call name args placement => ∃ cost, Run gs ae env (.call name args placement) cost
  | p => supported p = true

theorem Run.sequence_exists (gs : List PPMGadget) (ae : ArrEnv) (env : VarEnv)
    (p : QParamPPMAST) (witnesses : SequenceWitnesses gs ae env p) :
    ∃ cost, Run gs ae env p cost := by
  induction p with
  | app a b iha ihb =>
      obtain ⟨ca, ha⟩ := iha witnesses.1
      obtain ⟨cb, hb⟩ := ihb witnesses.2
      exact ⟨ca.add cb, .app ha hb⟩
  | call name args placement => exact witnesses
  | _ => exact ⟨_, .resolved env _ witnesses (fun _ ↦ false)⟩

#verify_clean Budget.of_calls
#verify_clean Run.sequence_exists

end FormalRV.QParamSpecPPM.RetainedResourceExecution
