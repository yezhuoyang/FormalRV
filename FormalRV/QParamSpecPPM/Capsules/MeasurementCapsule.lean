import FormalRV.QParamSpecPPM.Certificates.PendingCertificate

/-!
# The source measurement leaf through the actual compiler and allocator

An ordinary source measurement retains its explicit record expression. It does not consume
one of the allocator's internal PPM measurement slots. Both interpreters use the same recorded
measurement command, so this leaf has zero approximation error and identity resource junk.
Record freshness remains the source program's obligation; channel equality does not assert it.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.MeasurementCapsule

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PendingCertificate FormalRV.QParamSpecPPM.Junk
open scoped Matrix.Norms.L2Operator

noncomputable def command (dim q r : Nat) : BaseCom dim :=
  Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip

theorem source_pin (gs : GadgetEnv) (fuel : Nat) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) (q r : GExpr) :
    PendingCompiler.SourceAt gs fuel aenv dim env off (.measure q r)
      (command dim (off + q.eval env aenv) (r.eval env aenv)) := by
  cases fuel <;> rfl

theorem allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (q r : GExpr) :
    AllocatedAs cfg st st aenv dim env (.meas q r)
      (command dim (cfg.dataOff.eval env aenv + q.eval env aenv) (r.eval env aenv)) := by
  refine ⟨.measure (.add cfg.dataOff q) r, _, rfl, rfl, ?_⟩
  intro ρ
  simp only [nexpr_eval, Nat.zero_add, command]

theorem realized (policy : Synthesis.Policy) (gs : PPMGadgetEnv) (fuel : Nat)
    (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (q r : GExpr) :
    Realizes policy gs fuel cfg st st aenv dim env (.meas q r)
      (command dim (cfg.dataOff.eval env aenv + q.eval env aenv) (r.eval env aenv)) := by
  refine ⟨.meas q r, rfl, ?_⟩
  cases fuel <;> exact allocated cfg st aenv dim env q r

theorem local_rule (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (pin : PendingRun) (q r : GExpr) (W : List Nat) :
    Certificate dim aenv (.body pin pin.flushAt.2) env off
      (.measure q r) (.meas q r) W
      (command dim (off + q.eval env aenv) (r.eval env aenv))
      (command dim (off + q.eval env aenv) (r.eval env aenv)) id 0 := by
  apply Certificate.measure
  intro ρ _
  simp

#verify_clean FormalRV.QParamSpecPPM.MeasurementCapsule.source_pin
#verify_clean FormalRV.QParamSpecPPM.MeasurementCapsule.allocated
#verify_clean FormalRV.QParamSpecPPM.MeasurementCapsule.realized
#verify_clean FormalRV.QParamSpecPPM.MeasurementCapsule.local_rule

end FormalRV.QParamSpecPPM.MeasurementCapsule
