import FormalRV.Examples.GE2021Masked.PreparationCaller
import FormalRV.QParamSpecSys.Public.PublicGadgetArguments

/-! Use the saved preparation at symbolic call sites. Only the two argument
expressions and the entry time are evaluated in the caller's local scope. The
implementation, public effects and resource proofs remain the saved certificate.
This covers locals, including loop binders; global-environment extension remains
a separate obligation. -/
namespace FormalRV.Examples.GE2021Masked.PreparationArguments
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open GE2021PreparationShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

variable (locals : Bindings) (abase sbase : IdxExpr) (offset : Nat) (time : Time)

def quantumBase := abase.eval (envOf locals)
def syndromeBase := sbase.eval (envOf locals)
def epoch := SourceCompletion.start [] locals offset time

theorem arguments :
    SourceCompletion.arguments [] locals RelocationInput.gadget [abase, sbase] =
      SourceCompletion.arguments [] [] RelocationInput.gadget
        (RelocatedPublic.args (quantumBase locals abase) (syndromeBase locals sbase)) := by
  simp only [SourceCompletion.arguments, RelocationInput.formals, RelocatedPublic.args,
    List.append_nil, List.map_cons, List.map_nil, nexpr_eval, quantumBase, syndromeBase]

theorem entry : SourceCompletion.start [] locals offset time =
    SourceCompletion.start [] [] (0 + epoch locals offset time) RelocatedPublic.time := by
  simp only [SourceCompletion.start, epoch, RelocatedPublic.time, Time.toNs,
    nexpr_eval, Nat.zero_add, Nat.add_zero]

noncomputable def child (active : List String) (fresh : PreparationCaller.Fresh active) :=
  PublicGadgetArguments.child (arguments locals abase sbase) (entry locals offset time)
    (PreparationCaller.child active fresh (quantumBase locals abase)
      (syndromeBase locals sbase) (epoch locals offset time))

noncomputable def certificate (active : List String) (fresh : PreparationCaller.Fresh active) :
    PublicGadgetContract.Certificate (locals := locals) (active := active) (offset := offset)
      (name := "prepareYReturn") (args := [abase, sbase]) (time := time)
      (gadget := RelocationInput.gadget) PreparationInput.interfaces
      (child locals abase sbase offset time active fresh) :=
  PublicGadgetArguments.certificate (arguments locals abase sbase) (entry locals offset time) _
    (PreparationCaller.certificate active fresh (quantumBase locals abase)
      (syndromeBase locals sbase) (epoch locals offset time))

noncomputable def call (active : List String) (fresh : PreparationCaller.Fresh active)
    (abaseClosed : exprClosed locals abase = true)
    (sbaseClosed : exprClosed locals sbase = true)
    (timeClosed : exprClosed locals time.value = true) :=
  PublicGadgetContract.close (locals := locals) (active := active) (offset := offset)
    (name := "prepareYReturn") (args := [abase, sbase]) (time := time)
    (gadget := RelocationInput.gadget) (PreparationCaller.call_fresh active fresh) (by rfl)
    (by simpa only [RelocationInput.formals, List.length_cons, List.length_nil,
      List.append_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
      beq_self_eq_true, Bool.and_eq_true] using
      And.intro (And.intro abaseClosed sbaseClosed) timeClosed)
    (by rfl) (child locals abase sbase offset time active fresh)
    (certificate locals abase sbase offset time active fresh)

theorem operations (active : List String) (fresh : PreparationCaller.Fresh active) :
    (child locals abase sbase offset time active fresh).groups.flatMap
      GadgetServices.CertifiedGroup.ops =
      RelocatedOperations.atEpoch (quantumBase locals abase)
        (syndromeBase locals sbase) (epoch locals offset time) :=
  PreparationBoundary.exact_ops _ _ _

theorem upper (active : List String) (fresh : PreparationCaller.Fresh active) :
    TextResourceAudit.completionNs Input.timing EncoderInput.env
      ((child locals abase sbase offset time active fresh).groups.flatMap
        GadgetServices.CertifiedGroup.ops) ≤ epoch locals offset time + 11396320 :=
  PreparationBoundary.upper _ _ _

theorem all_services (active : List String) (fresh : PreparationCaller.Fresh active)
    (axis : MachineContract.Axis) (instant : Nat) :
    GadgetServices.load (child locals abase sbase offset time active fresh).groups axis instant ≤
      (certificate locals abase sbase offset time active fresh).resources.profile.capacity axis :=
  (certificate locals abase sbase offset time active fresh).services axis instant

theorem one_opaque_action (active : List String) (fresh : PreparationCaller.Fresh active)
    (abaseClosed : exprClosed locals abase = true)
    (sbaseClosed : exprClosed locals sbase = true)
    (timeClosed : exprClosed locals time.value = true) :
    (call locals abase sbase offset time active fresh abaseClosed sbaseClosed timeClosed).actions.length
      = 1 := rfl

theorem one_service_reservation (active : List String) (fresh : PreparationCaller.Fresh active)
    (abaseClosed : exprClosed locals abase = true)
    (sbaseClosed : exprClosed locals sbase = true)
    (timeClosed : exprClosed locals time.value = true) :
    (call locals abase sbase offset time active fresh abaseClosed sbaseClosed timeClosed).groups.length
      = 1 := rfl

#verify_clean arguments
#verify_clean entry
#verify_clean child
#verify_clean certificate
#verify_clean call
#verify_clean operations
#verify_clean upper
#verify_clean all_services
#verify_clean one_opaque_action
#verify_clean one_service_reservation
end FormalRV.Examples.GE2021Masked.PreparationArguments
