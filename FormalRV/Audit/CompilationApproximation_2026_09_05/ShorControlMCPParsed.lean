import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlExpanded
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCP

/-! The actual parsed MCP source and controlled twin, tied to their canonical elaborations
and to the copy/control/uncompute gate sequence. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPParsed
open FormalRV.Shor.Program.GateLang FormalRV.Descent.CtrlGadget
open FormalRV.Descent.CtrlElim FormalRV.Audit.Vanilla.CtrlDescend
open ShorControlExpanded

def original : GadgetDef :=
  (GadgetEnv.find shGadgetsV "modMulMCP").get (by qppm_kernel_rfl)
def transformed : GadgetDef :=
  (GadgetEnv.find shGadgetsCtl "!ctl!modMulMCP").get (by qppm_kernel_rfl)

def controlledBody (kind : Body) (anc cw : GExpr) : Circ :=
  (Circ.ctrlOne anc cw (sourceBody kind)).get (by cases kind <;> qppm_kernel_rfl)

def bits : GExpr := .var "bits"
def innerControl : GExpr := .add (.mul (.lit 3) bits) (.lit 3)
def innerScratch : GExpr := .add (.mul (.lit 3) bits) (.lit 4)
def outerControl : GExpr := .var ctlCwParam
def outerScratch : GExpr := .var ctlAncParam

def source : Circ :=
  .seq (sourceBody .adapter)
    (.seq (.embed bits (sourceBody .inPlace)) (sourceBody .adapter))

def target : Circ :=
  let adapter := controlledBody .adapter outerScratch outerControl
  let copy := Circ.CX outerControl (.add bits innerControl)
  .seq adapter (.seq
    (.seq (.seq copy (.embed bits (controlledBody .inPlace innerScratch innerControl))) copy)
    adapter)

theorem source_expansion (env : VarEnv) :
    FormalRV.QParam.elabAt shGadgetsV [] 64 env original.body =
      FormalRV.QParam.elabAt [] [] 64 env source := by
  qppm_kernel_rfl

theorem target_expansion (env : VarEnv) :
    FormalRV.QParam.elabAt shGadgetsCtl [] 64 env transformed.body =
      FormalRV.QParam.elabAt [] [] 64 env target := by
  qppm_kernel_rfl

#verify_clean source_expansion
#verify_clean target_expansion
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPParsed

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPParsed
open FormalRV.Shor.Program.GateLang FormalRV.Descent.CtrlGadget
open FormalRV.Descent.CtrlElim FormalRV.Framework
open ShorControlExpanded

theorem controlledBody_pin (kind : Body) (anc cw : GExpr) :
    Circ.ctrlOne anc cw (sourceBody kind) = some (controlledBody kind anc cw) := by
  cases kind <;> qppm_kernel_rfl

theorem controlledBody_local (kind : Body) (anc cw : GExpr) :
    ShorControlLocal.localArithmetic (controlledBody kind anc cw) = true := by
  cases kind <;> qppm_kernel_rfl

theorem controlledBody_depth (kind : Body) (anc cw : GExpr) :
    FormalRV.QParam.depth (controlledBody kind anc cw) ≤ 59 := by
  apply of_decide_eq_true
  cases kind <;> qppm_kernel_rfl

theorem bits_fresh (kind : Body) : "bits" ∉ Circ.loopVars (sourceBody kind) := by
  apply of_decide_eq_true
  cases kind <;> qppm_kernel_rfl

theorem controlledBody_gate (kind : Body) (anc cw : GExpr) (env : VarEnv)
    (hc : GIndep cw (Circ.loopVars (sourceBody kind)))
    (ha : GIndep anc (Circ.loopVars (sourceBody kind))) :
    Circ.toGate env (controlledBody kind anc cw) =
      ctrlAnc1 (cw.eval env) (anc.eval env) (Circ.toGate env (sourceBody kind)) :=
  ctrlOne_toGate _ _ _ _ (controlledBody_pin kind anc cw) env hc ha

theorem innerControl_independent : GIndep innerControl (Circ.loopVars (sourceBody .inPlace)) := by
  intro v hv k env
  have he := var_independent "bits" _ (bits_fresh .inPlace) v hv k env
  simpa only [innerControl, bits, nexpr_eval] using congrArg (fun b => 3 * b + 3) he

theorem innerScratch_independent : GIndep innerScratch (Circ.loopVars (sourceBody .inPlace)) := by
  intro v hv k env
  have he := var_independent "bits" _ (bits_fresh .inPlace) v hv k env
  simpa only [innerScratch, bits, nexpr_eval] using congrArg (fun b => 3 * b + 4) he

theorem shift_control (off control scratch : Nat) (g : Gate) :
    gateShift off (ctrlAnc1 control scratch g) =
      ctrlAnc1 (off + control) (off + scratch) (gateShift off g) := by
  induction g <;> simp_all [gateShift, ctrlAnc1]

def adapterGate (env : VarEnv) : Gate := Circ.toGate env (sourceBody .adapter)
def multiplyGate (env : VarEnv) : Gate :=
  gateShift (bits.eval env) (Circ.toGate env (sourceBody .inPlace))

theorem target_gate (env : VarEnv) :
    Circ.toGate env target =
      ShorControlMCP.implemented (outerControl.eval env) (outerScratch.eval env)
        (bits.eval env + innerControl.eval env) (bits.eval env + innerScratch.eval env)
        (adapterGate env) (multiplyGate env) := by
  have ha := controlledBody_gate .adapter outerScratch outerControl env
    (var_independent _ _ (control_fresh .adapter))
    (var_independent _ _ (scratch_fresh .adapter))
  have hi := controlledBody_gate .inPlace innerScratch innerControl env
    innerControl_independent innerScratch_independent
  simp only [target, Circ.toGate, ha, hi, shift_control, nexpr_eval,
    ShorControlMCP.implemented, ShorControlMCP.wrapped, adapterGate, multiplyGate]

theorem source_gate (env : VarEnv) :
    Circ.toGate env source = .seq (adapterGate env) (.seq (multiplyGate env) (adapterGate env)) :=
  rfl

#verify_clean controlledBody_pin
#verify_clean controlledBody_local
#verify_clean controlledBody_depth
#verify_clean bits_fresh
#verify_clean controlledBody_gate
#verify_clean innerControl_independent
#verify_clean innerScratch_independent
#verify_clean shift_control
#verify_clean target_gate
#verify_clean source_gate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPParsed

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPParsed
open FormalRV.Shor.Program.GateLang FormalRV.Framework
open FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed (gateShift_add)
open ShorControlExpanded

theorem source_depth59 (kind : Body) : FormalRV.QParam.depth (sourceBody kind) ≤ 59 := by
  apply of_decide_eq_true
  cases kind <;> qppm_kernel_rfl

theorem execution_embed (gs : GadgetEnv) (fuel dim off : Nat) (env : VarEnv)
    (o : GExpr) (c : Circ)
    (h : At gs fuel [] dim env (off + o.eval env) c
      (gateCom dim (gateShift (off + o.eval env) (Circ.toGate env c)))) :
    At gs (fuel + 1) [] dim env off (.embed o c)
      (gateCom dim (gateShift off (Circ.toGate env (.embed o c)))) := by
  simpa only [Circ.toGate, gateShift_add] using At.embed o h

theorem source_template_execution (dim off : Nat) (env : VarEnv) :
    At [] 64 [] dim env off source
      (gateCom dim (gateShift off (Circ.toGate env source))) := by
  apply At.seq
  · exact ShorControlLocal.local_execution _ (source_local .adapter) [] 63 dim off env
      (Nat.le_trans (source_depth59 .adapter) (by decide))
  · apply At.seq
    · apply execution_embed
      exact ShorControlLocal.local_execution _ (source_local .inPlace) [] 61 dim _ env
        (Nat.le_trans (source_depth59 .inPlace) (by decide))
    · exact ShorControlLocal.local_execution _ (source_local .adapter) [] 62 dim off env
        (Nat.le_trans (source_depth59 .adapter) (by decide))

theorem target_template_execution (dim off : Nat) (env : VarEnv) :
    At [] 64 [] dim env off target
      (gateCom dim (gateShift off (Circ.toGate env target))) := by
  apply At.seq
  · exact ShorControlLocal.local_execution _ (controlledBody_local .adapter _ _) [] 63 dim off env
      (Nat.le_trans (controlledBody_depth .adapter _ _) (by decide))
  · apply At.seq
    · apply At.seq
      · apply At.seq
        · exact ShorControlLocal.local_execution _ rfl [] 60 dim off env (by decide)
        · apply execution_embed
          exact ShorControlLocal.local_execution _ (controlledBody_local .inPlace _ _)
            [] 59 dim _ env (controlledBody_depth .inPlace _ _)
      · exact ShorControlLocal.local_execution _ rfl [] 61 dim off env (by decide)
    · exact ShorControlLocal.local_execution _ (controlledBody_local .adapter _ _)
        [] 62 dim off env
        (Nat.le_trans (controlledBody_depth .adapter _ _) (by decide))

theorem source_execution (dim off : Nat) (env : VarEnv) :
    At FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsV 64 [] dim env off original.body
      (gateCom dim (gateShift off (Circ.toGate env source))) := by
  intro reader
  rw [source_expansion]
  exact source_template_execution dim off env reader

theorem target_execution (dim off : Nat) (env : VarEnv) :
    At FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl 64 [] dim env off transformed.body
      (gateCom dim (gateShift off (Circ.toGate env target))) := by
  intro reader
  rw [target_expansion]
  exact target_template_execution dim off env reader

#verify_clean source_depth59
#verify_clean execution_embed
#verify_clean source_template_execution
#verify_clean target_template_execution
#verify_clean source_execution
#verify_clean target_execution
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPParsed
