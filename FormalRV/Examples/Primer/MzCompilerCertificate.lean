import FormalRV.Examples.Primer.Proof
import FormalRV.Examples.Primer.ArtifactIsTheCompilation
import FormalRV.QParamSpecPPM.Capsules.MeasurementCapsule
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionary
import FormalRV.QParamSpecPPM.GateDictionary.RzDictionary
import FormalRV.QParamSpecPPM.Certificates.ExactChannelBounds

/-!
# Local compiler certificates for the parsed Primer `mz` body

This module gives local certificates for the actual parsed `mz` body: an explicit source measurement,
followed by the outcome-controlled, locally applied X frame. `source_body_pin` and `target_body_pin`
pin the bodies `sourceBody` and `targetBody`, `raw_compilation` and `artifact_is_compilation` show that
the compiler produces them, and `x_certificate` and `certificate` certify the frame and the whole
body; `source_pin` and `source_spec` reuse the source quantum proof.
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.MzCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingCertificate FormalRV.QParamSpecPPM.StructuralCertificate
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.DJTransport
open FormalRV.QParamSpecPPM.PendingApproximation FormalRV.QParamSpecPPM.ExactChannelBounds
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.Examples.Primer.ArtifactIsTheCompilation (primerQppm)
open scoped Matrix.Norms.L2Operator

def sourceBody : Circ :=
  ((primerGadgets.find? (·.name == "mz")).map GadgetDef.body).getD .skip

def targetBody : QParamPPMAST :=
  ((primerQppm.gadgets.find? (·.name == "mz")).map PPMGadget.body).getD .nop

def q : GExpr := .var "q0"
def r : GExpr := .var "cb"
def axis : List PFactorS := [⟨q, .x, .q⟩]
def rotation : RotSym := ⟨false, .lit 1, axis⟩
def rawTarget : QParamPPMAST := .app (.meas q r) (.cond ⟨r, .c⟩ (.frameP axis))

theorem source_body_pin : sourceBody = .seq (.measure q r) (.cif r (.X q)) := rfl
theorem target_body_pin : targetBody =
    .app (.measP [⟨q, .z, .q⟩] ⟨r, .c⟩) (.cond ⟨r, .c⟩ (.frameP axis)) := rfl
theorem raw_compilation : Circ.toQParamPPMAST sourceBody = some rawTarget := by decide
theorem artifact_is_compilation : (compilePPM sourceBody).map railNorm = some targetBody := by decide

noncomputable def model (dim Q CB : Nat) : BaseCom dim :=
  Com.useq (MeasurementCapsule.command dim Q CB) (MeasurementCapsule.command dim CB Q)

def initial : PendingRun := .emptyAt (.lit 0)
def afterMeasurement : PendingRun := .emptyAt initial.flushAt.2
def xRun : PendingRun := ⟨[rotation], [], afterMeasurement.flushAt.2⟩
def finalRun : PendingRun := .emptyAt xRun.flushAt.2

theorem x_certificate (dim : Nat) (env : VarEnv) (hq : q.eval env [] < dim) :
    Certificate dim [] (.closed afterMeasurement.flushAt.2 xRun) env 0 (.X q)
      (.frameP axis) [] (Com.embedU (BaseUCom.X (q.eval env [])))
      (Com.embedU (BaseUCom.X (q.eval env []))) id 0 := by
  have hd : ∀ ρ, idealRotations dim env [] 0 [rotation] ρ =
      c_eval (Com.embedU (BaseUCom.X (q.eval env []))) ρ := by
    intro ρ
    simpa only [q, rotation, axis, xRotsSym, Nat.zero_add] using!
      GateDictionary.ideal_x dim env [] 0 q (by simpa using! hq) ρ
  have hs : RunDictionary.Certificate dim env [] 0 (.X q) [rotation] []
      (Com.embedU (BaseUCom.X (q.eval env []))) :=
    .leaf (.X q) [rotation] _ rfl (by simp [Circ.toBaseCom]) hd
  have hf : Flush dim env [] 0 xRun [] (Com.embedU (BaseUCom.X (q.eval env []))) id 0 := by
    refine ⟨fun P ↦ P = axis, ?_, ?_, ?_⟩
    · rw [show xRun.rots = [rotation] from rfl, RzDictionary.merge_singleton]
      apply FlushCertificate.Certificate.single
      intro ρ _
      rw [hd ρ]
      simp
    · intro s hs
      obtain rfl := List.mem_singleton.mp hs
      rfl
    · exact RotMergeSoundness.axesCommute_sameAxis [] _ axis (fun _ h ↦ h) dim env [] 0
  exact Certificate.run_close hs hf

theorem certificate (dim : Nat) (env : VarEnv) (hq : q.eval env [] < dim) :
    Certificate dim [] (.closed (.lit 0) finalRun) env 0 sourceBody rawTarget []
      (model dim (q.eval env []) (r.eval env []))
      (model dim (q.eval env []) (r.eval env [])) id 0 := by
  have hm := Certificate.enter_empty
    (MeasurementCapsule.local_rule dim env [] 0 initial q r [])
  have hx := x_certificate dim env hq
  have hb := Certificate.cif (pin := afterMeasurement) r hx (cif_id dim (r.eval env []))
  have hb0 : Certificate dim [] (.body afterMeasurement xRun.flushAt.2) env 0
      (.cif r (.X q)) (.cond ⟨r, .c⟩ (.frameP axis)) []
      (MeasurementCapsule.command dim (r.eval env []) (q.eval env []))
      (MeasurementCapsule.command dim (r.eval env []) (q.eval env [])) id 0 := by
    simpa only [zero_mul, MeasurementCapsule.command] using! hb
  have hc := Certificate.enter_empty hb0
  have hs := Certificate.seq hm hc (seq_id
    (MeasurementCapsule.command dim (0 + q.eval env []) (r.eval env []))
    (MeasurementCapsule.command dim (r.eval env []) (q.eval env [])))
  have he := Certificate.close_empty hs
  simpa only [source_body_pin, rawTarget, model, MeasurementCapsule.command,
    initial, afterMeasurement, finalRun, Nat.zero_add, zero_mul, mul_zero, add_zero,
    Function.id_comp, QParamPPMAST.appS] using! he

def runEnv (Q CB theta phaseNum phaseDen : Nat) : VarEnv :=
  [("q0", Q), ("cb", CB), ("theta", theta), ("phaseNum", phaseNum), ("phaseDen", phaseDen)]

def specCtx (dim Q CB theta phaseNum phaseDen : Nat) : Ctx :=
  Obligation.ctxOfEnv dim (runEnv Q CB theta phaseNum phaseDen)

theorem record_origin (dim Q CB theta phaseNum phaseDen : Nat) :
    (specCtx dim Q CB theta phaseNum phaseDen).recBase = 0 := rfl

theorem source_pin (dim Q CB theta phaseNum phaseDen : Nat) :
    PendingCompiler.SourceAt [] 0 [] dim (runEnv Q CB theta phaseNum phaseDen) 0 sourceBody
      (model dim Q CB) := by
  simp [PendingCompiler.SourceAt, source_body_pin, FormalRV.QParam.elabAt, Circ.instantiate, Circ.toBaseCom,
    model, MeasurementCapsule.command, q, r, nexpr_eval, runEnv]

theorem source_spec (de : DefEnv) (fuel dim Q CB theta phaseNum phaseDen : Nat)
    (hCB : CB + 1 ≤ dim) (hQR : Q + 1 ≤ CB) :
    specTriple mzReq de fuel (specCtx dim Q CB theta phaseNum phaseDen) dim (model dim Q CB) := by
  apply mz_correct de fuel _ dim Q CB _ hCB hQR
  simp [SExpr.evalF, specCtx, Obligation.ctxOfEnv, Ctx.lookupVar, runEnv, toN, toI]

#verify_clean FormalRV.Examples.Primer.MzCompilerCertificate.certificate
#verify_clean FormalRV.Examples.Primer.MzCompilerCertificate.source_spec

end FormalRV.Examples.Primer.MzCompilerCertificate

