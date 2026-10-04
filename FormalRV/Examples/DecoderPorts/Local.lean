import FormalRV.QParamSpecSys.Decode.DecodeResponsePorts
import FormalRV.QParamSpecSys.Commands.SharedSource
import FormalRV.Verifier.ProofSharing

/-! One local measurement proof, parameterized by the machine and record identity. Nested
callers reuse its translated summary; neither the child proof nor its source is replayed.
These are response-interface certificates, not complete file resource certificates.
-/
namespace FormalRV.Examples.DecoderPorts
open FormalRV.System.SysProg FormalRV.QParamSpecSys DecodeResponsePorts
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

sys_def_shared fast from "FormalRV/Examples/DecoderPorts/nested_1000_checked.sysprog"
sys_def_shared slow from "FormalRV/Examples/DecoderPorts/nested_1700_checked.sysprog"

def fastTiming := (HeaderTiming.read fast.header).get (by decide +kernel)
def slowTiming := (HeaderTiming.read slow.header).get (by decide +kernel)

def sample : SysOp :=
  {kind := .measure 1, qubits := [Site.dataAt (.var "q")], startAt := ⟨.lit 0, .ns⟩,
   writes := [⟨.var "slot", .var "slot", .syndrome⟩]}

theorem actual_leaf : fast.gadgets[0]?.map (·.body) = some (.op sample) ∧
    slow.gadgets[0]?.map (·.body) = some (.op sample) := ⟨rfl, rfl⟩

theorem actual_wrapper : fast.gadgets[1]?.map (·.body) =
    some (.call "sample" [.var "q", .var "slot"] ⟨.lit 500, .ns⟩) ∧
    slow.gadgets[1]?.map (·.body) =
    some (.call "sample" [.var "q", .var "slot"] ⟨.lit 500, .ns⟩) := ⟨rfl, rfl⟩

theorem local_outputs (timing : SysParams) (env : String → Nat) :
    Contract timing env [sample] [⟨env "slot", timing.measureNs⟩] := by
  have inferred : infer timing env [sample] = [⟨env "slot", timing.measureNs⟩] := by
    simp [infer, ofOp, sample, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, DecodeResponseBounds.finish, Time.toNs,
    opHoldNsAt, opHoldNs]
  rw [← inferred]
  exact infer_correct timing env [sample]

def wrappedBody (env : String → Nat) : List SysOp :=
  [sample].map (ClockTranslation.operation env 500)

theorem wrapped_outputs (timing : SysParams) (env : String → Nat) :
    Contract timing env (wrappedBody env)
      ([⟨env "slot", timing.measureNs⟩].map (shift 500)) :=
  translated (local_outputs timing env) 500

theorem nested_outputs (timing : SysParams) (env : String → Nat) (origin : Nat) :
    Contract timing env ((wrappedBody env).map (ClockTranslation.operation env origin))
      (([⟨env "slot", timing.measureNs⟩].map (shift 500)).map (shift origin)) :=
  translated (wrapped_outputs timing env) origin

/-- All actual producers inside the wrapper inherit the caller's checked response bound.
The proof uses only the wrapper summary, independently of the old and new call origins. -/
theorem wrapper_response (timing : SysParams) (env : String → Nat) (old new : Nat)
    (consumer producer : SysOp) (member : producer ∈ wrappedBody env)
    (edge : DecodeResponseBounds.linked env producer consumer = true) :
    DecodeResponseBounds.retained
      ((old + (timing.measureNs + 500) + timing.decoderLatencyNs) -
        (old + DecodeResponseBounds.finish timing env producer))
      (new + DecodeResponseBounds.finish timing env producer)
      (new + (timing.measureNs + 500) + timing.decoderLatencyNs) = true := by
  apply boundary (wrapped_outputs timing env) old new _ _ consumer _ member edge
  intro port portMember _
  have only : port = shift 500 ⟨env "slot", timing.measureNs⟩ := by simpa using portMember
  subst port
  simp only [shift, DecodeResponseBounds.retained, decide_eq_true_eq]
  omega

theorem machine_sensitive : fastTiming.measureNs = 1000 ∧ slowTiming.measureNs = 1700 ∧
    shift 500 ⟨0, fastTiming.measureNs⟩ = ⟨0, 1500⟩ ∧
    shift 500 ⟨0, slowTiming.measureNs⟩ = ⟨0, 2200⟩ := by decide +kernel

theorem missing_output_rejected : ¬ Contract fastTiming fast.env [sample] [] := by
  intro falseContract
  have produced := (local_outputs fastTiming fast.env _).mp (List.mem_singleton_self _)
  have impossible := (falseContract _).mpr produced
  simp at impossible

theorem wrong_time_rejected : ¬ Contract fastTiming fast.env [sample] [⟨0, 999⟩] := by
  intro falseContract
  have produced := (falseContract _).mp (List.mem_singleton_self _)
  have exactTime := (local_outputs fastTiming fast.env _).mpr produced
  have : (999 : Nat) = 1000 := congrArg Port.readyNs (List.mem_singleton.mp exactTime)
  omega

theorem early_move (produced consumed oldOrigin newOrigin : Nat)
    (ordered : produced ≤ consumed) :
    DecodeResponseBounds.retained ((oldOrigin + consumed) - (oldOrigin + produced))
      (newOrigin + produced) (newOrigin + consumed) = true := by
  simp only [DecodeResponseBounds.retained, decide_eq_true_eq]
  omega

theorem queue_controls :
    DecodeResponseBounds.retained 2000 1500 3500 = true ∧
    DecodeResponseBounds.retained 2000 1500 5500 = false ∧
    DecodeResponseBounds.retained 2000 2200 4200 = true := by decide +kernel

-- Instantiating at a huge caller origin has the same proof size as a tiny origin.
def small := nested_outputs fastTiming fast.env 2
def large := nested_outputs fastTiming fast.env 1000000000000000000
#verify_shared small via nested_outputs within 18
#verify_shared large via nested_outputs within 18
#verify_clean actual_leaf
#verify_clean actual_wrapper
#verify_clean local_outputs
#verify_clean wrapped_outputs
#verify_clean nested_outputs
#verify_clean wrapper_response
#verify_clean small
#verify_clean large
#verify_clean machine_sensitive
#verify_clean missing_output_rejected
#verify_clean wrong_time_rejected
#verify_clean early_move
#verify_clean queue_controls
end FormalRV.Examples.DecoderPorts
