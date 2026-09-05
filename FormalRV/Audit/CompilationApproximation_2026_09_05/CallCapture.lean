import FormalRV.QParam.Elab
import FormalRV.QParamPPM.ToCirc
import FormalRV.Descent.CoherentPPM
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge
import FormalRV.QParamSpecPPM.Approximation

/-!
# Regression: a caller argument is captured by a callee's loop binder

The source elaborator evaluates call arguments in the caller's environment before substitution.
The target inliner substitutes the symbolic argument directly. For `g(k) := for i in [0,2) X(k)`
and a caller with `i = 3`, these two existing adapters therefore address different data wires.
The gadget and the call below are pinned to the actual pending compiler, including its frames.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CallCapture

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk

def sourceBody : Circ := .forRange "i" (.lit 0) (.lit 2) (.X (.var "k"))

def sourceEnv : GadgetEnv := [{ name := "g", params := ["k"], body := sourceBody }]

def sourceCall : Circ := .call "g" [.var "i"] MapExpr.idM

def targetBody : QParamPPMAST :=
  .forRange "i" (.lit 0) (.lit 2) (.frameP [⟨.var "k", .x, .q⟩])

def targetEnv : PPMGadgetEnv := [{ name := "g", params := ["k"], body := targetBody }]

def targetCall : QParamPPMAST := .call "g" [.var "i"] MapExpr.idM

def caller : VarEnv := [("i", 3)]

/-- The problematic target gadget really is the production compiler's output. -/
theorem body_compiles : Circ.toQParamPPMAST sourceBody = some targetBody := by rfl

/-- The production compiler preserves this call and its symbolic argument. -/
theorem call_compiles : Circ.toQParamPPMAST sourceCall = some targetCall := by rfl

/-- Source call-by-value argument handling fixes both addresses to the caller's `i = 3`. -/
theorem source_expansion :
    FormalRV.QParam.elabAt sourceEnv [] 4 caller sourceCall =
      .seq (.seq .skip (.X (.lit 3))) (.X (.lit 3)) := by rfl

/-- The target's symbolic substitution leaves `i` inside the loop that binds `i`. -/
theorem target_expansion :
    ToCirc.inlineCalls targetEnv 4 targetCall =
      .forRange "i" (.lit 0) (.lit 2) (.frameP [⟨.var "i", .x, .q⟩]) := by rfl

def targetAllocated : Circ :=
  .forRange "i" (.lit 0) (.lit 2) (.seq .skip (.X (.add (.lit 0) (.var "i"))))

/-- The existing fresh allocator actually applies each software frame at its local boundary. -/
theorem target_allocation :
    ToCirc.toCircFreshInlined targetEnv 4 (.lit 4) (.lit 4) (.lit 4) targetCall =
      some targetAllocated := by rfl

/-- Once the preserved target loop is evaluated, the two frame updates address wires 0 and 1. -/
theorem target_ground :
    FormalRV.QParam.elabAt [] [] 4 caller targetAllocated =
      .seq (.seq .skip (.seq .skip (.X (.lit 0)))) (.seq .skip (.X (.lit 1))) := by rfl

noncomputable def sourceCommand : BaseCom 4 :=
  .useq (.useq .cskip (.embedU (BaseUCom.X 3))) (.embedU (BaseUCom.X 3))

noncomputable def targetCommand : BaseCom 4 :=
  .useq (.useq .cskip (.useq .cskip (.embedU (BaseUCom.X 0))))
    (.useq .cskip (.embedU (BaseUCom.X 1)))

/-- The source command used below is returned by the actual source interpreter. -/
theorem source_denotation :
    (FormalRV.QParam.elabAt sourceEnv [] 4 caller sourceCall).toBaseCom [] 4 caller 0 =
      some sourceCommand := by rfl

/-- The target command used below is returned by the actual target allocator and interpreter. -/
theorem target_denotation :
    (ToCirc.toCircFreshInlined targetEnv 4 (.lit 4) (.lit 4) (.lit 4) targetCall).bind
      (fun c ↦ c.toBaseCom [] 4 caller 0) = some targetCommand := by rfl

noncomputable def basisDensity (f : Nat → Bool) : DensityMat 4 :=
  f_to_vec 4 f * (f_to_vec 4 f).conjTranspose

private theorem x_basisDensity (q : Nat) (hq : q < 4) (f : Nat → Bool) :
    c_eval (Com.embedU (BaseUCom.X q) : BaseCom 4) (basisDensity f) =
      basisDensity (update f q (!f q)) := by
  rw [c_eval_embedU]
  unfold basisDensity
  calc
    _ = (uc_eval (BaseUCom.X q : BaseUCom 4) * f_to_vec 4 f) *
        (uc_eval (BaseUCom.X q : BaseUCom 4) * f_to_vec 4 f).conjTranspose := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [f_to_vec_X_uc_eval 4 q hq]

/-- On the all-zero input, the source leaves the probability of `0000` equal to one. -/
theorem source_zero_probability :
    c_eval sourceCommand (basisDensity (fun _ ↦ false)) 0 0 = 1 := by
  change c_eval (Com.embedU (BaseUCom.X 3))
    (c_eval (Com.embedU (BaseUCom.X 3)) (basisDensity (fun _ ↦ false))) 0 0 = 1
  rw [x_basisDensity 3 (by decide), x_basisDensity 3 (by decide)]
  norm_num [basisDensity, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply,
    funbool_to_nat, update]

/-- The captured target flips wires 0 and 1, so its probability of `0000` is zero. -/
theorem target_zero_probability :
    c_eval targetCommand (basisDensity (fun _ ↦ false)) 0 0 = 0 := by
  change c_eval (Com.embedU (BaseUCom.X 1))
    (c_eval (Com.embedU (BaseUCom.X 0)) (basisDensity (fun _ ↦ false))) 0 0 = 0
  rw [x_basisDensity 0 (by decide), x_basisDensity 1 (by decide)]
  norm_num [basisDensity, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply,
    funbool_to_nat, update]

/-- The actual compiled command and source command have different quantum channels. -/
theorem quantum_channels_differ : c_eval sourceCommand ≠ c_eval targetCommand := by
  intro h
  have he := congrArg (fun f ↦ f (basisDensity (fun _ ↦ false)) 0 0) h
  dsimp only at he
  rw [source_zero_probability, target_zero_probability] at he
  exact one_ne_zero he

/-- The checked compilation cannot pass a zero-error lowering obligation with no resource junk. -/
theorem zero_error_rejected :
    ¬ ApproxLowersUpToJunkOn [] targetCommand sourceCommand id 0 := by
  intro h
  apply quantum_channels_differ
  funext ρ
  exact (approxLowersUpToJunkOn_zero_iff.mp h ρ (cleanOn_nil ρ)).symm

/-- A separate defect: the loop binder shadows a formal, even with a literal call argument. -/
def shadowSource : GadgetEnv :=
  [{ name := "g", params := ["k"],
     body := .forRange "k" (.lit 0) (.lit 2) (.X (.var "k")) }]

def shadowTarget : PPMGadgetEnv :=
  [{ name := "g", params := ["k"],
     body := .forRange "k" (.lit 0) (.lit 2) (.frameP [⟨.var "k", .x, .q⟩]) }]

/-- This second target body is also produced by the actual compiler. -/
theorem shadow_body_compiles :
    Circ.toQParamPPMAST (.forRange "k" (.lit 0) (.lit 2) (.X (.var "k"))) =
      some (.forRange "k" (.lit 0) (.lit 2) (.frameP [⟨.var "k", .x, .q⟩])) := by rfl

/-- Source substitution removes the bound name from the substitution before entering the loop. -/
theorem shadow_source_expansion :
    FormalRV.QParam.elabAt shadowSource [] 4 [] (.call "g" [.lit 3] MapExpr.idM) =
      .seq (.seq .skip (.X (.lit 0))) (.X (.lit 1)) := by rfl

/-- Target substitution fails to remove the bound name and replaces both uses by the argument. -/
theorem shadow_target_expansion :
    ToCirc.inlineCalls shadowTarget 4 (.call "g" [.lit 3] MapExpr.idM) =
      .forRange "k" (.lit 0) (.lit 2) (.frameP [⟨.lit 3, .x, .q⟩]) := by rfl

#verify_clean FormalRV.Audit.CallCapture.body_compiles
#verify_clean FormalRV.Audit.CallCapture.call_compiles
#verify_clean FormalRV.Audit.CallCapture.source_expansion
#verify_clean FormalRV.Audit.CallCapture.target_expansion
#verify_clean FormalRV.Audit.CallCapture.target_allocation
#verify_clean FormalRV.Audit.CallCapture.target_ground
#verify_clean FormalRV.Audit.CallCapture.source_denotation
#verify_clean FormalRV.Audit.CallCapture.target_denotation
#verify_clean FormalRV.Audit.CallCapture.quantum_channels_differ
#verify_clean FormalRV.Audit.CallCapture.zero_error_rejected
#verify_clean FormalRV.Audit.CallCapture.shadow_body_compiles
#verify_clean FormalRV.Audit.CallCapture.shadow_source_expansion
#verify_clean FormalRV.Audit.CallCapture.shadow_target_expansion

end FormalRV.Audit.CallCapture
