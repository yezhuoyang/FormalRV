import FormalRV.QParam.Elab
import FormalRV.QParamPPM.ToCirc
import FormalRV.Descent.CoherentPPM
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge
import FormalRV.QParamSpecPPM.Approximation

/-!
# Regression: repaired caller-argument and placement capture

The source elaborator evaluates call arguments in the caller's environment before substitution.
The target retains symbolic arguments and now alpha-renames conflicting callee loop binders.
The historical incorrect expansion remains an explicitly named legacy fixture, with its quantum
counterexample. The repaired production expansion is checked separately, including its frames.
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

/-- The production inliner preserves the caller's free `i` by renaming the callee loop. -/
theorem target_expansion :
    ToCirc.inlineCalls targetEnv 4 targetCall =
      .forRange "__" (.lit 0) (.lit 2) (.frameP [⟨.var "i", .x, .q⟩]) := by rfl

def targetAllocated : Circ :=
  .forRange "__" (.lit 0) (.lit 2) (.seq .skip (.X (.add (.lit 0) (.var "i"))))

/-- The existing fresh allocator actually applies each software frame at its local boundary. -/
theorem target_allocation :
    ToCirc.toCircFreshInlined targetEnv 4 (.lit 4) (.lit 4) (.lit 4) targetCall =
      some targetAllocated := by rfl

/-- Both locally applied frames now address the caller's wire 3. -/
theorem target_ground :
    FormalRV.QParam.elabAt [] [] 4 caller targetAllocated =
      .seq (.seq .skip (.seq .skip (.X (.lit 3)))) (.seq .skip (.X (.lit 3))) := by rfl

noncomputable def sourceCommand : BaseCom 4 :=
  .useq (.useq .cskip (.embedU (BaseUCom.X 3))) (.embedU (BaseUCom.X 3))

noncomputable def legacyTargetCommand : BaseCom 4 :=
  .useq (.useq .cskip (.useq .cskip (.embedU (BaseUCom.X 0))))
    (.useq .cskip (.embedU (BaseUCom.X 1)))

/-- The exact AST emitted before capture-avoiding substitution was installed. -/
def legacyExpansion : QParamPPMAST :=
  .forRange "i" (.lit 0) (.lit 2) (.frameP [⟨.var "i", .x, .q⟩])

/-- The legacy counterexample uses the same allocator and quantum interpreter. -/
theorem legacy_denotation :
    (ToCirc.toCircFresh (.lit 4) (.lit 4) (.lit 4) legacyExpansion).bind
      (fun c ↦ c.toBaseCom [] 4 caller 0) = some legacyTargetCommand := by rfl

/-- The source command used below is returned by the actual source interpreter. -/
theorem source_denotation :
    (FormalRV.QParam.elabAt sourceEnv [] 4 caller sourceCall).toBaseCom [] 4 caller 0 =
      some sourceCommand := by rfl

/-- The repaired command is pinned to the actual target allocator and interpreter. -/
noncomputable def targetCommand : BaseCom 4 :=
  .useq (.useq .cskip (.useq .cskip (.embedU (BaseUCom.X 3))))
    (.useq .cskip (.embedU (BaseUCom.X 3)))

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

/-- The legacy captured expansion flips wires 0 and 1. -/
theorem target_zero_probability :
    c_eval legacyTargetCommand (basisDensity (fun _ ↦ false)) 0 0 = 0 := by
  change c_eval (Com.embedU (BaseUCom.X 1))
    (c_eval (Com.embedU (BaseUCom.X 0)) (basisDensity (fun _ ↦ false))) 0 0 = 0
  rw [x_basisDensity 0 (by decide), x_basisDensity 1 (by decide)]
  norm_num [basisDensity, Matrix.mul_apply, Matrix.conjTranspose_apply, f_to_vec_apply,
    funbool_to_nat, update]

/-- The historical incorrect expansion has a different quantum channel. -/
theorem quantum_channels_differ : c_eval sourceCommand ≠ c_eval legacyTargetCommand := by
  intro h
  have he := congrArg (fun f ↦ f (basisDensity (fun _ ↦ false)) 0 0) h
  dsimp only at he
  rw [source_zero_probability, target_zero_probability] at he
  exact one_ne_zero he

/-- The historical incorrect expansion cannot pass the zero-error lowering obligation. -/
theorem zero_error_rejected :
    ¬ ApproxLowersUpToJunkOn [] legacyTargetCommand sourceCommand id 0 := by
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

/-- A callee loop binder shadows a formal parameter in the repaired target substitution. -/
theorem shadow_target_expansion :
    ToCirc.inlineCalls shadowTarget 4 (.call "g" [.lit 3] MapExpr.idM) =
      .forRange "k" (.lit 0) (.lit 2) (.frameP [⟨.var "k", .x, .q⟩]) := by rfl

/-- The repaired production target has exactly the source channel, on arbitrary full inputs. -/
theorem repaired_quantum_channels_equal : c_eval targetCommand = c_eval sourceCommand := by rfl

/-- The original zero-error obligation now succeeds without hidden frame debt. -/
theorem repaired_zero_error : ApproxLowersUpToJunkOn [] targetCommand sourceCommand id 0 := by
  apply approxLowersUpToJunkOn_zero_iff.mpr
  intro ρ _
  exact congrFun repaired_quantum_channels_equal ρ

/-- A placement variable is protected even when it does not occur in a call argument. -/
def shiftedTarget : PPMGadgetEnv :=
  [{ name := "g", params := [],
     body := .forRange "i" (.lit 0) (.lit 2) (.frameP [⟨.lit 0, .x, .q⟩]) }]

def shiftedSource : GadgetEnv :=
  [{ name := "g", params := [],
     body := .forRange "i" (.lit 0) (.lit 2) (.X (.lit 0)) }]

theorem placement_source_denotation :
    (FormalRV.QParam.elabAt shiftedSource [] 4 caller
      (.embed (.var "i") (.call "g" [] MapExpr.idM))).toBaseCom [] 4 caller 0 =
      some sourceCommand := by rfl

/-- The channel produced by the old source call-placement path. -/
noncomputable def capturedSourcePlacement : BaseCom 4 :=
  .useq (.useq .cskip (.embedU (BaseUCom.X 0))) (.embedU (BaseUCom.X 1))

theorem source_placement_capture_denotation :
    (FormalRV.QParam.elabAt [] [] 4 caller
      ((Circ.place (MapExpr.shift (.var "i"))
        (.forRange "i" (.lit 0) (.lit 2) (.X (.lit 0)))).getD .skip)).toBaseCom
          [] 4 caller 0 =
      some capturedSourcePlacement := by rfl

/-- The historical raw placement changed the intended channel. -/
theorem source_placement_capture_changes_channel :
    c_eval capturedSourcePlacement ≠ c_eval targetCommand := by
  change c_eval legacyTargetCommand ≠ c_eval sourceCommand
  exact Ne.symm quantum_channels_differ

/-- The repaired source call freezes its map before entering the callee's loop. -/
theorem call_placement_source_denotation :
    (FormalRV.QParam.elabAt shiftedSource [] 4 caller
      (.call "g" [] (MapExpr.shift (.var "i")))).toBaseCom [] 4 caller 0 =
      some sourceCommand := by rfl

theorem placement_target_denotation :
    (ToCirc.toCircFreshInlined shiftedTarget 4 (.lit 4) (.lit 4) (.lit 4)
      (.call "g" [] (MapExpr.shift (.var "i")))).bind
      (fun c ↦ c.toBaseCom [] 4 caller 0) = some targetCommand := by rfl

/-- The repaired interpretation agrees at every caller value and matrix dimension. -/
theorem parametric_channel_agreement (dim wire : Nat) :
    ((ToCirc.toCircFreshInlined targetEnv 4 (.lit 4) (.lit 4) (.lit 4) targetCall).bind
      (fun c ↦ c.toBaseCom [] dim [("i", wire)] 0)).map c_eval =
    ((FormalRV.QParam.elabAt sourceEnv [] 4 [("i", wire)] sourceCall).toBaseCom
      [] dim [("i", wire)] 0).map c_eval := by
  rw [target_allocation]
  change some (fun ρ ↦ c_eval (Com.embedU (BaseUCom.X (0 + (0 + wire))))
      (c_eval (Com.embedU (BaseUCom.X (0 + (0 + wire)))) ρ)) =
    some (fun ρ ↦ c_eval (Com.embedU (BaseUCom.X (0 + wire)))
      (c_eval (Com.embedU (BaseUCom.X (0 + wire))) ρ))
  simp only [Nat.zero_add]

/-- Symbolic placement agrees for arbitrary caller values, with both real adapters. -/
theorem parametric_placement_channel_agreement (dim wire : Nat) :
    ((ToCirc.toCircFreshInlined shiftedTarget 4 (.lit 4) (.lit 4) (.lit 4)
      (.call "g" [] (MapExpr.shift (.var "i")))).bind
      (fun c ↦ c.toBaseCom [] dim [("i", wire)] 0)).map c_eval =
    ((FormalRV.QParam.elabAt shiftedSource [] 4 [("i", wire)]
      (.call "g" [] (MapExpr.shift (.var "i")))).toBaseCom
      [] dim [("i", wire)] 0).map c_eval := by
  change some (fun ρ ↦ c_eval (Com.embedU (BaseUCom.X (0 + ((0 + wire) + 0))))
      (c_eval (Com.embedU (BaseUCom.X (0 + ((0 + wire) + 0)))) ρ)) =
    some (fun ρ ↦ c_eval (Com.embedU (BaseUCom.X (0 + (wire + 0))))
      (c_eval (Com.embedU (BaseUCom.X (0 + (wire + 0)))) ρ))
  simp only [Nat.zero_add, Nat.add_zero]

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
#verify_clean FormalRV.Audit.CallCapture.repaired_quantum_channels_equal
#verify_clean FormalRV.Audit.CallCapture.repaired_zero_error
#verify_clean FormalRV.Audit.CallCapture.legacy_denotation
#verify_clean FormalRV.Audit.CallCapture.placement_source_denotation
#verify_clean FormalRV.Audit.CallCapture.source_placement_capture_denotation
#verify_clean FormalRV.Audit.CallCapture.source_placement_capture_changes_channel
#verify_clean FormalRV.Audit.CallCapture.call_placement_source_denotation
#verify_clean FormalRV.Audit.CallCapture.placement_target_denotation
#verify_clean FormalRV.Audit.CallCapture.parametric_channel_agreement
#verify_clean FormalRV.Audit.CallCapture.parametric_placement_channel_agreement

end FormalRV.Audit.CallCapture
