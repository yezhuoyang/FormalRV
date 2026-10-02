import FormalRV.QParamSpecPPM.BinaryResourceSummary
import FormalRV.QParamSpecPPM.RetainedResourceBudgets

/-! Encapsulation of binary retained-call recursion. Clients prove the actual root guard,
call bindings, and local instruction counts once. Depth induction and finite resource
execution are shared. No quantum state, SSA, or capacity admission is inferred here. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BinaryRetainedResources

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr GPred VarEnv ArrEnv)
open ResourceUsage RetainedResourceExecution BinaryResourceSummary

def bind (g : PPMGadget) (args : List GExpr) (env : VarEnv) (ae : ArrEnv) : VarEnv :=
  g.params.zip (args.map (fun a ↦ a.eval env ae)) ++ env

/-- A straight-line spine may contain arbitrary supported blocks. Every retained call
must be an arity-correct self-call that decreases depth and preserves width. -/
def SelfSpine (g : PPMGadget) (depth width : String) : QParamPPMAST → Prop
  | .app a b => SelfSpine g depth width a ∧ SelfSpine g depth width b
  | .call name args _ => name = g.name ∧ g.params.length = args.length ∧
      ∀ env ae, (.var depth : GExpr).eval (bind g args env ae) ae =
          (.var depth : GExpr).eval env ae - 1 ∧
        (.var width : GExpr).eval (bind g args env ae) ae = (.var width : GExpr).eval env ae
  | p => supported p = true

def spineCost (callee : Cost) (env : VarEnv) (ae : ArrEnv) : QParamPPMAST → Cost
  | .app a b => (spineCost callee env ae a).add (spineCost callee env ae b)
  | .call .. => callee
  | p => reserved env ae p

theorem SelfSpine.budget {g : PPMGadget} {depth width : String} {p : QParamPPMAST}
    (shape : SelfSpine g depth width p) (gs : List PPMGadget)
    (found : gs.find? (fun h ↦ h.name == g.name) = some g)
    (d W : Nat) (env : VarEnv) (ae : ArrEnv) (c : Cost)
    (hd : (.var depth : GExpr).eval env ae = d+1)
    (hw : (.var width : GExpr).eval env ae = W)
    (child : ∀ e, (.var depth : GExpr).eval e ae = d →
      (.var width : GExpr).eval e ae = W → Budget gs ae e g.body c) :
    Budget gs ae env p (spineCost c env ae p) := by
  induction p with
  | app a b iha ihb => exact (iha shape.1).app (ihb shape.2)
  | call name args placement =>
      rcases shape with ⟨rfl, _, hbind⟩
      apply Budget.call found
      apply child
      · change (.var depth : GExpr).eval (bind g args env ae) ae = d
        rw [(hbind env ae).1, hd]; omega
      · exact (hbind env ae).2.trans hw
  | _ => exact Budget.resolved gs ae env _ shape

theorem SelfSpine.exists_run {g : PPMGadget} {depth width : String} {p : QParamPPMAST}
    (shape : SelfSpine g depth width p) (gs : List PPMGadget)
    (found : gs.find? (fun h ↦ h.name == g.name) = some g)
    (d : Nat) (env : VarEnv) (ae : ArrEnv)
    (hd : (.var depth : GExpr).eval env ae = d+1)
    (child : ∀ e, (.var depth : GExpr).eval e ae = d → ∃ c, Run gs ae e g.body c) :
    ∃ c, Run gs ae env p c := by
  induction p with
  | app a b iha ihb =>
      obtain ⟨ca, ha⟩ := iha shape.1
      obtain ⟨cb, hb⟩ := ihb shape.2
      exact ⟨ca.add cb, .app ha hb⟩
  | call name args placement =>
      rcases shape with ⟨rfl, arity, hbind⟩
      have hc : (.var depth : GExpr).eval (bind g args env ae) ae = d := by
        rw [(hbind env ae).1, hd]; omega
      obtain ⟨c, run⟩ := child _ hc
      exact ⟨c, .call found arity run⟩
  | _ => exact ⟨_, .resolved env _ shape (fun _ ↦ false)⟩

theorem cost_zero (leaf node : Cost) : cost leaf node 0 = leaf := by simp [cost]

theorem cost_succ (leaf node : Cost) (d : Nat) :
    cost leaf node (d+1) = node.add ((cost leaf node d).add (cost leaf node d)) := by
  have hp : 0 < 2^d := by positivity
  have hs : 2^(d+1)-1 = 2*(2^d-1)+1 := by rw [pow_succ]; omega
  unfold cost
  rw [hs]
  simp only [Cost.add, pow_succ]
  rw [show 2^d = (2^d-1)+1 by omega]
  simp only [Nat.add_sub_cancel]
  congr 1 <;> ring

structure Capsule (g : PPMGadget) (depth width : String) where
  recursiveBody : QParamPPMAST
  leafBody : QParamPPMAST
  leafCoefficients : Cost
  node : Cost
  root : g.body = .ite (.nonzero (.var depth)) recursiveBody leafBody
  leafSupported : supported leafBody = true
  selfCalls : SelfSpine g depth width recursiveBody
  leafCount : ∀ env ae, reserved env ae leafBody =
    linearCost leafCoefficients ((.var width : GExpr).eval env ae)
  nodeCount : ∀ env ae c, spineCost c env ae recursiveBody = node.add (c.add c)

def Capsule.bound {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) (d W : Nat) : Cost :=
  cost (linearCost certificate.leafCoefficients W) certificate.node d

theorem Capsule.budget {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) (gs : List PPMGadget)
    (found : gs.find? (fun h ↦ h.name == g.name) = some g)
    (d W : Nat) (env : VarEnv) (ae : ArrEnv)
    (hd : (.var depth : GExpr).eval env ae = d)
    (hw : (.var width : GExpr).eval env ae = W) :
    Budget gs ae env g.body (certificate.bound d W) := by
  induction d generalizing env with
  | zero =>
      rw [certificate.root]
      apply Budget.ite
      simp only [GPred.eval, hd, bne_self_eq_false, Bool.false_eq_true, if_false]
      have h := Budget.resolved gs ae env certificate.leafBody certificate.leafSupported
      simpa only [certificate.leafCount, hw, Capsule.bound, cost_zero] using h
  | succ d ih =>
      rw [certificate.root]
      apply Budget.ite
      have hg : GPred.eval env ae (.nonzero (.var depth)) = true := by simp [GPred.eval, hd]
      simp only [hg, if_true]
      have h := certificate.selfCalls.budget gs found d W env ae (certificate.bound d W)
        hd hw ih
      simpa only [certificate.nodeCount, Capsule.bound, cost_succ] using h

theorem Capsule.exists_run {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) (gs : List PPMGadget)
    (found : gs.find? (fun h ↦ h.name == g.name) = some g)
    (d : Nat) (env : VarEnv) (ae : ArrEnv)
    (hd : (.var depth : GExpr).eval env ae = d) : ∃ c, Run gs ae env g.body c := by
  induction d generalizing env with
  | zero =>
      rw [certificate.root]
      refine ⟨_, .ite_false ?_ (.resolved env _ certificate.leafSupported (fun _ ↦ false))⟩
      simp [GPred.eval, hd]
  | succ d ih =>
      obtain ⟨c, run⟩ := certificate.selfCalls.exists_run gs found d env ae hd ih
      rw [certificate.root]
      refine ⟨c, .ite_true ?_ run⟩
      simp [GPred.eval, hd]

/-- The emitted summary remains symbolic in the actual parameter names. -/
def Capsule.summary {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) : ResourceExpressions.Counts :=
  linearSummary (.var depth) (.var width) certificate.leafCoefficients certificate.node

theorem Capsule.summary_value {g : PPMGadget} {depth width : String}
    (certificate : Capsule g depth width) (de : FormalRV.QParamSpec.QParamSpec.DefEnv)
    (fuel d W : Nat) (c : FormalRV.QParamSpec.QParamSpec.Ctx)
    (hd : c.lookupVar depth = (d : ℂ)) (hw : c.lookupVar width = (W : ℂ)) :
    certificate.summary.Value de fuel c (certificate.bound d W) := by
  apply linearSummary_value
  · exact (FormalRV.QParamSpec.QParamSpec.evalF_var_any _ _ _ _).trans hd
  · exact (FormalRV.QParamSpec.QParamSpec.evalF_var_any _ _ _ _).trans hw

#verify_clean SelfSpine.budget
#verify_clean SelfSpine.exists_run
#verify_clean cost_zero
#verify_clean cost_succ
#verify_clean Capsule.budget
#verify_clean Capsule.exists_run
#verify_clean Capsule.summary_value

end FormalRV.QParamSpecPPM.BinaryRetainedResources
