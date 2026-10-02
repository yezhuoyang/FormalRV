import FormalRV.Examples.GE2021PreparationShared.RelocatedExclusion
import FormalRV.Examples.GE2021PreparationShared.CallerTrace

/-! Source-level call exclusion for the exact caller. Two saved preparation bodies
are wrapped as single bounded regions; primitive use/release occurs after return. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerExclusion
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open RelocatedExclusion (Box)
set_option autoImplicit false
set_option Elab.async false

noncomputable def call (globals : Bindings) (abase sbase epoch : Nat) :
    Box globals [] [] 0
      (.call "prepareYReturn" (RelocatedPublic.args abase sbase) (CallerSource.callTime epoch))
      epoch (epoch+11396320) := by
  have source := MaterializeScopeExtension.expands (CallerTrace.call_source abase sbase epoch)
    (BindingExtension.empty globals) [] (BindingExtension.empty globals)
  have child := BoundedOwnershipCall.shift
    (RelocatedExclusion.body globals abase sbase ["prepareYReturn"] (by rfl)) epoch
  have found : RelocationInput.program.gadgets.find?
      (fun gadget ↦ gadget.name == "prepareYReturn") = some RelocationInput.gadget := by
    unfold RelocationInput.gadget
    exact (Option.some_get _).symm
  have start : SourceCompletion.start globals [] 0 (CallerSource.callTime epoch) = epoch :=
    Nat.zero_add _
  have args : SourceCompletion.arguments globals [] RelocationInput.gadget
      (RelocatedPublic.args abase sbase) = RelocatedSource.bindings abase sbase := by
    rw [SourceCompletion.arguments, RelocationInput.formals]
    rfl
  have closed := CallerWitness.spans [] "prepareYReturn" (RelocatedPublic.args abase sbase)
    RelocationInput.gadget found (by rw [RelocationInput.formals]; rfl) (by rfl)
  have span : SourceCompletion.span globals [] RelocationInput.gadget
      (RelocatedPublic.args abase sbase) = 11396320 :=
    (SourceCompletionExtension.span_equal (globals := []) (locals := [])
      (targetGlobals := globals) (targetLocals := []) (BindingExtension.empty globals)
      (BindingExtension.empty globals) RelocationInput.gadget (by rfl) closed).symm.trans
      (RelocatedPublic.span abase sbase)
  have saved : SourceOwnership.Block Input.timing RelocationInput.program.gadgets globals
      (SourceCompletion.arguments globals [] RelocationInput.gadget
        (RelocatedPublic.args abase sbase))
      ["prepareYReturn"] (SourceCompletion.start globals [] 0 (CallerSource.callTime epoch))
      RelocationInput.gadget.body := by
    rw [args, start]
    simpa only [Nat.zero_add] using child.ownership
  simpa only [start, span] using BoundedOwnershipCall.close found source saved

def gate (globals : Bindings) (base epoch : Nat) :
    Box globals [] [] 0 (.op (CallerSource.gate base epoch)) epoch (epoch+40) := by
  have start : 0 + (CallerSource.gate base epoch).startAt.toNs (envOf ([] ++ globals)) =
      epoch := Nat.zero_add _
  have finish : SourceCompletion.opEnd Input.timing globals [] 0
      (CallerSource.gate base epoch) = epoch+40 := by
    change (0+epoch)+40 = epoch+40
    rw [Nat.zero_add]
  simpa only [start, finish] using
    (BoundedOwnership.operation (timing := Input.timing)
      (gadgets := RelocationInput.program.gadgets) (globals := globals)
      (locals := []) (active := []) (offset := 0) (CallerSource.gate base epoch))

def release (globals : Bindings) (base epoch : Nat) :
    Box globals [] [] 0 (.op (CallerSource.release base epoch)) epoch epoch := by
  have start : 0 + (CallerSource.release base epoch).startAt.toNs (envOf ([] ++ globals)) =
      epoch := Nat.zero_add _
  have finish : SourceCompletion.opEnd Input.timing globals [] 0
      (CallerSource.release base epoch) = epoch := by
    change (0+epoch)+0 = epoch
    rw [Nat.zero_add, Nat.add_zero]
  simpa only [start, finish] using
    (BoundedOwnership.operation (timing := Input.timing)
      (gadgets := RelocationInput.program.gadgets) (globals := globals)
      (locals := []) (active := []) (offset := 0) (CallerSource.release base epoch))

noncomputable def body (globals : Bindings) :
    Box globals [] [] 0 RelocationInput.program.body 7 22792727 := by
  rw [CallerSource.exact_body]
  exact BoundedOwnership.sequence (call globals 17 13 7)
    (BoundedOwnership.sequence (gate globals 17 11396327)
      (BoundedOwnership.sequence (release globals 17 11396367)
        (BoundedOwnership.sequence (call globals 30000 40000 11396367)
          (BoundedOwnership.sequence (gate globals 30000 22792687)
            (release globals 30000 22792727) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)

noncomputable def certificate : SourceOwnership.Certificate Input.timing RelocationInput.program :=
  (body RelocationInput.program.witness).ownership

theorem quantum_exclusion : certificate.regions.Pairwise (fun a b ↦
    SourceOwnership.interferes a b = true → List.Disjoint a.footprint b.footprint) :=
  certificate.pairwise_disjoint

#verify_clean call
#verify_clean gate
#verify_clean release
#verify_clean body
#verify_clean certificate
#verify_clean quantum_exclusion
end FormalRV.Examples.GE2021PreparationShared.CallerExclusion
