import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLocal

/-! Checked expansion bridges for the actual multiplication and adapter controlled bodies.
Both sides are tied to canonical elaboration before applying the existing control theorem. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlExpanded
open FormalRV.Shor.Program.GateLang FormalRV.Descent.CtrlGadget
open FormalRV.Descent.CtrlElim FormalRV.Audit.Vanilla.CtrlDescend
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.BQAlgo
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.Resource (width)
open Matrix

inductive Body where | mulConst | inPlace | adapter

def bodyName : Body → String
  | .mulConst => "modMulConst"
  | .inPlace => "modMulInPlace"
  | .adapter => "encodeAdapter"

def original (kind : Body) : GadgetDef :=
  (GadgetEnv.find shGadgetsV (bodyName kind)).get (by cases kind <;> qppm_kernel_rfl)
def transformed (kind : Body) : GadgetDef :=
  (GadgetEnv.find shGadgetsCtl (ctlName (bodyName kind))).get
    (by cases kind <;> qppm_kernel_rfl)
def sourceBody (kind : Body) : Circ := Circ.expand shGadgetsV 16 (original kind).body
def targetBody (kind : Body) : Circ := Circ.expand shGadgetsCtl 16 (transformed kind).body

theorem expanded_twin (kind : Body) :
    Circ.ctrlOne (.var ctlAncParam) (.var ctlCwParam) (sourceBody kind) =
      some (targetBody kind) := by
  cases kind <;> qppm_kernel_rfl

theorem source_expansion (kind : Body) (env : VarEnv) :
    FormalRV.QParam.elabAt shGadgetsV [] 64 env (original kind).body =
      FormalRV.QParam.elabAt [] [] 64 env (sourceBody kind) := by
  cases kind <;> qppm_kernel_rfl

theorem target_expansion (kind : Body) (env : VarEnv) :
    FormalRV.QParam.elabAt shGadgetsCtl [] 64 env (transformed kind).body =
      FormalRV.QParam.elabAt [] [] 64 env (targetBody kind) := by
  cases kind <;> qppm_kernel_rfl

theorem source_local (kind : Body) :
    ShorControlLocal.localArithmetic (sourceBody kind) = true := by
  cases kind <;> qppm_kernel_rfl

theorem target_local (kind : Body) :
    ShorControlLocal.localArithmetic (targetBody kind) = true := by
  cases kind <;> qppm_kernel_rfl

theorem source_depth (kind : Body) : FormalRV.QParam.depth (sourceBody kind) ≤ 64 := by
  apply of_decide_eq_true
  cases kind <;> qppm_kernel_rfl

theorem target_depth (kind : Body) : FormalRV.QParam.depth (targetBody kind) ≤ 64 := by
  apply of_decide_eq_true
  cases kind <;> qppm_kernel_rfl

theorem control_fresh (kind : Body) : ctlCwParam ∉ Circ.loopVars (sourceBody kind) := by
  apply of_decide_eq_true
  cases kind <;> qppm_kernel_rfl

theorem scratch_fresh (kind : Body) : ctlAncParam ∉ Circ.loopVars (sourceBody kind) := by
  apply of_decide_eq_true
  cases kind <;> qppm_kernel_rfl

theorem var_independent (name : String) (vars : List String) (fresh : name ∉ vars) :
    GIndep (.var name) vars := by
  intro v hv k env
  have hne : v ≠ name := by intro h; subst v; exact fresh hv
  simp [nexpr_eval, hne]

theorem emitted_gate (kind : Body) (env : VarEnv) :
    Circ.toGate env (targetBody kind) =
      ctrlAnc1 ((GExpr.var ctlCwParam).eval env) ((GExpr.var ctlAncParam).eval env)
        (Circ.toGate env (sourceBody kind)) :=
  ctrlOne_toGate _ _ _ _ (expanded_twin kind) env
    (var_independent _ _ (control_fresh kind)) (var_independent _ _ (scratch_fresh kind))

theorem source_execution (kind : Body) (dim off : Nat) (env : VarEnv) :
    At shGadgetsV 64 [] dim env off (original kind).body
      (gateCom dim (gateShift off (Circ.toGate env (sourceBody kind)))) := by
  intro reader
  rw [source_expansion]
  exact ShorControlLocal.local_execution _ (source_local kind) [] 64 dim off env
    (source_depth kind) reader

theorem target_execution (kind : Body) (dim off : Nat) (env : VarEnv) :
    At shGadgetsCtl 64 [] dim env off (transformed kind).body
      (gateCom dim (gateShift off (Circ.toGate env (targetBody kind)))) := by
  intro reader
  rw [target_expansion]
  exact ShorControlLocal.local_execution _ (target_local kind) [] 64 dim off env
    (target_depth kind) reader

#verify_clean expanded_twin
#verify_clean source_expansion
#verify_clean target_expansion
#verify_clean source_local
#verify_clean target_local
#verify_clean source_depth
#verify_clean target_depth
#verify_clean control_fresh
#verify_clean scratch_fresh
#verify_clean var_independent
#verify_clean emitted_gate
#verify_clean source_execution
#verify_clean target_execution
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlExpanded
