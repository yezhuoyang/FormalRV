import FormalRV.Examples.GE2021Readout.ExtractionLink
import FormalRV.Examples.GE2021Round.LeafTemplate
import FormalRV.Examples.GE2021Round.LeafReuse
import FormalRV.QParamSpecSys.CallContracts.CallContractCoordinates
import FormalRV.QParamSpecSys.CallMemory.CallContractBudget
import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment
import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveCallAssembly
import FormalRV.QParamSpecSys.Services.AlternativeServices

/-! Every extraction call in the compiled readout reuses the saved primitive proof at
arbitrary data, ancilla and syndrome bases and entry times. Authored readout fields are
evaluated in the caller scope. Its larger envelope is proved to contain the saved one;
the actual execution peak, releases and service accounting are preserved. -/
namespace FormalRV.Examples.GE2021Readout.ExtractionContract
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open GE2021Round
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def fields (globals : Bindings) :=
  ParametricResourceSpec.evaluate (envOf globals) Input.specExpressions

def profile : GadgetServices.Profile := ⟨96, 0, 12, 192, 12, 20⟩
def budget : AuthoredResourceSpec.Budget := ⟨1457, 2132000⟩

theorem named (globals : Bindings) :
    AuthoredResourceSpec.readBudget (fields globals) "surfaceRound_" = some budget := by rfl

theorem named_profile (globals : Bindings) :
    GadgetServiceSpec.readProfile (fields globals) "surfaceRound" = some profile := by rfl

theorem same_implementation : Input.extraction = LeafInput.gadget := by rfl

def ops := LeafTemplate.ops

theorem source (globals : Bindings) (data ancilla syndrome epoch : Nat) (active : List String) :
    Expands Input.program.gadgets globals (LeafTemplate.bindings data ancilla syndrome)
      active epoch Input.extraction.body (ops globals data ancilla syndrome epoch) := by
  rw [same_implementation]
  exact LeafTemplate.source _ globals data ancilla syndrome epoch active

theorem closed (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (source globals data ancilla syndrome epoch [])

noncomputable def normalizedStorage (globals : Bindings) (data ancilla syndrome epoch : Nat) :=
  CallContractCoordinates.operands
    (LeafReuse.storage (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome) epoch)
    (ops globals data ancilla syndrome epoch) (LeafTemplate.normalized globals data ancilla syndrome epoch)

noncomputable def scopedStorage (globals : Bindings) (data ancilla syndrome epoch : Nat) :=
  IdentityTransport.lifetimeContract OperandNormalization.identity Resource.program.env (envOf globals)
    (ClosedOperationEnvironment.images _ _ (ops globals data ancilla syndrome epoch)
      (closed globals data ancilla syndrome epoch))
    (normalizedStorage globals data ancilla syndrome epoch)

noncomputable def storage (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    CallLifetimeContract.Certificate Input.timing (envOf globals) (fields globals)
      "surfaceRound" epoch (epoch + 353800) (ops globals data ancilla syndrome epoch) :=
  CallContractBudget.widen
    (CallContractCoordinates.interval (scopedStorage globals data ancilla syndrome epoch)
      epoch (epoch + 353800) (Nat.zero_add _).symm (Nat.add_comm _ _))
    (fields globals) budget (named globals) (by rfl)
    (by change 1457 ≤ 1457; decide +kernel)
    (by change 400000 ≤ 2132000; decide +kernel)

theorem storage_peak (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (storage globals data ancilla syndrome epoch).ledger.peak = 1358 := by
  unfold storage
  rw [CallContractBudget.widen_ledger, CallContractCoordinates.interval_ledger]
  unfold scopedStorage
  rw [CallContractCoordinates.identity_peak]
  unfold normalizedStorage
  rw [CallContractCoordinates.operands_ledger]
  exact LeafReuse.peak _ _ _

noncomputable def localProof (globals : Bindings) (data ancilla syndrome epoch : Nat) :=
  CallContractAssembly.LocalProof.ofStorage (storage globals data ancilla syndrome epoch)

theorem no_private_returns (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    CallLifetimeContract.retained
      (SourceServices.localInputs (envOf globals) (ops globals data ancilla syndrome epoch))
      (storage globals data ancilla syndrome epoch).ledger = [] := by
  apply List.eq_nil_of_length_eq_zero
  exact (storage globals data ancilla syndrome epoch).returnedCount

def parent (epoch : Nat) : GadgetServices.Reservation := ⟨epoch, epoch + 353800, profile⟩

theorem services (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    GadgetServices.check Input.timing (envOf globals) (VerifiedResources.factoryDemand [])
      (parent epoch) (ops globals data ancilla syndrome epoch) = true := by
  rw [ExtractionLink.timing]
  rw [IdentityTransport.service_check OperandNormalization.identity Resource.timing []
    (ClosedOperationEnvironment.images Resource.program.env (envOf globals)
      (ops globals data ancilla syndrome epoch) (closed globals data ancilla syndrome epoch))]
  rw [IdentityTransport.service_check OperandNormalization.identity Resource.timing []
    (OperandNormalization.images Resource.program.env (ops globals data ancilla syndrome epoch)),
    ops, LeafTemplate.normalized]
  let saved := LeafReuse.services (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome) epoch
  exact (AlternativeServices.reframe saved (parent epoch) (by simp [parent])
    (by constructor <;> simp [saved, LeafReuse.services, IdentityTransport.group,
      ClockTranslation.group, ClockTranslation.reservation, LeafServices.parent, parent, Nat.add_comm])
    (by intro axis
        change LeafServices.profile.capacity axis ≤ profile.capacity axis
        cases axis <;> decide +kernel)).accepted

/-- A single opaque call for arbitrary caller expressions, not a specialized numeral witness. -/
noncomputable def call (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time)
    (fresh : active.contains "surfaceRound" = false)
    (scope : ([data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true) :
    SourceServices.Block Input.timing Input.program.gadgets globals (fields globals)
      (VerifiedResources.factoryDemand []) locals active offset
      (.call "surfaceRound" [data, ancilla, syndrome] time) :=
  PrimitiveCallAssembly.close (gadget := Input.extraction) (profile := profile)
    fresh (by rfl) scope (by rfl)
    (source globals (data.eval (envOf (locals ++ globals)))
        (ancilla.eval (envOf (locals ++ globals))) (syndrome.eval (envOf (locals ++ globals)))
        (SourceCompletion.start globals locals offset time) ("surfaceRound" :: active))
    LeafInput.plain (named_profile globals)
    (localProof globals (data.eval (envOf (locals ++ globals)))
      (ancilla.eval (envOf (locals ++ globals))) (syndrome.eval (envOf (locals ++ globals)))
      (SourceCompletion.start globals locals offset time))
    (services globals (data.eval (envOf (locals ++ globals)))
      (ancilla.eval (envOf (locals ++ globals))) (syndrome.eval (envOf (locals ++ globals)))
      (SourceCompletion.start globals locals offset time))

theorem actual_call_shapes :
    (FormalRV.QParamSys.Parser.callsOf Input.readout.body).all (fun site ↦
      decide (site.1 = "surfaceRound" ∧ site.2.1.length = 3)) = true := by decide +kernel

/-- Both actual source sites (active extraction and idle maintenance) use this interface.
Only lexical scope and absence of recursion are caller premises; local resource admission
is constructed here from the saved proof. Loop trip counts are never enumerated. -/
noncomputable def actual_site (site : String × List IdxExpr × Time)
    (member : site ∈ FormalRV.QParamSys.Parser.callsOf Input.readout.body)
    (globals locals : Bindings) (active : List String) (offset : Nat)
    (fresh : active.contains site.1 = false)
    (scope : (site.2.1.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) site.2.2.value) = true) :
    SourceServices.Block Input.timing Input.program.gadgets globals (fields globals)
      (VerifiedResources.factoryDemand []) locals active offset
      (.call site.1 site.2.1 site.2.2) := by
  rcases site with ⟨name, args, time⟩
  have shape := of_decide_eq_true (List.all_eq_true.mp actual_call_shapes (name, args, time) member)
  rcases args with _ | ⟨data, _ | ⟨ancilla, _ | ⟨syndrome, rest⟩⟩⟩
  all_goals try simp at shape
  have tail : rest = [] := by simpa using shape.2
  subst rest
  have same := shape.1
  subst name
  exact call globals locals active offset data ancilla syndrome time fresh scope

#verify_clean named
#verify_clean named_profile
#verify_clean source
#verify_clean storage
#verify_clean storage_peak
#verify_clean no_private_returns
#verify_clean services
#verify_clean call
#verify_clean actual_call_shapes
#verify_clean actual_site
end FormalRV.Examples.GE2021Readout.ExtractionContract
