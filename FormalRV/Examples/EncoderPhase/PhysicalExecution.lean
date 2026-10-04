import FormalRV.Examples.EncoderPhase.RoleTransport
import FormalRV.Compile.System.Physical.SystemPhysicalChannels

/-! Every instruction in the four compiled listings is executed by the strict physical leaf
adapter. Successful branch conservation and coordinate transport concern the original parsed
program body, including both allocations, the measurement, decoder and every release. -/
namespace FormalRV.Examples.EncoderPhase.PhysicalExecution

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemPhysicalInstrument SystemPhysicalChannels
open SystemInstrument SystemInstrumentConservation SystemInstrumentQuantum

def block : SystemEncoder.Block 1 := ⟨.anc, 0⟩

theorem all_instructions_recognized :
    [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops].all
      (fun ops ↦ ops.all (fun op ↦ (read Automatic.env block op).isSome)) = true := by
  decide +kernel

theorem baseline_requirements :
    Requirements Positive weight (leaf block) (dispatch (leaf block) [] [] 0)
      Automatic.env 0 Baseline.program.body := by
  simp only [Baseline.program, Requirements]
  repeat' constructor
  all_goals exact read_conserves block _ _ _ (by decide +kernel)

theorem route_requirements :
    Requirements Positive weight (leaf block) (dispatch (leaf block) [] [] 0)
      Automatic.env 0 SlowRoute.program.body := by
  simp only [SlowRoute.program, Requirements]
  repeat' constructor
  all_goals exact read_conserves block _ _ _ (by decide +kernel)

theorem decoder_requirements :
    Requirements Positive weight (leaf block) (dispatch (leaf block) [] [] 0)
      Automatic.env 0 SlowDecode.program.body := by
  simp only [SlowDecode.program, Requirements]
  repeat' constructor
  all_goals exact read_conserves block _ _ _ (by decide +kernel)

theorem ancilla_requirements :
    Requirements Positive weight (leaf block) (dispatch (leaf block) [] [] 0)
      Automatic.env 0 SlowPrepare.program.body := by
  simp only [SlowPrepare.program, Requirements]
  repeat' constructor
  all_goals exact read_conserves block _ _ _ (by decide +kernel)

theorem all_profiles_conserve :
    Conserves Positive weight (execute (leaf block) [] [] 0 Automatic.env 0 Baseline.program.body) ∧
    Conserves Positive weight
      (execute (leaf block) [] [] 0 Automatic.env 0 SlowRoute.program.body) ∧
    Conserves Positive weight
      (execute (leaf block) [] [] 0 Automatic.env 0 SlowDecode.program.body) ∧
    Conserves Positive weight
      (execute (leaf block) [] [] 0 Automatic.env 0 SlowPrepare.program.body) :=
  ⟨execute_conserves_scoped _ _ _ _ _ _ _ _ _ baseline_requirements,
    execute_conserves_scoped _ _ _ _ _ _ _ _ _ route_requirements,
    execute_conserves_scoped _ _ _ _ _ _ _ _ _ decoder_requirements,
    execute_conserves_scoped _ _ _ _ _ _ _ _ _ ancilla_requirements⟩

/-- On every positive input, full execution succeeds; each output record is transported exactly.
The starting state is arbitrary, so this cannot be satisfied just by testing an all-zero input. -/
theorem baseline_successful_transport (state : DensityState (Fin 8)) (positive : Positive state) :
    ∃ outputs,
      execute (leaf block) [] [] 0 Automatic.env 0 Baseline.program.body state = .ok outputs ∧
      (∀ next ∈ outputs, Positive next) ∧ (outputs.map weight).sum = weight state ∧
      execute (movedLeaf block RoleTransport.σ) [] [] 0 Automatic.env 0 Baseline.program.body
          (SystemInstrumentTransport.stateMap
            (SystemChannelPermutation.coordinates RoleTransport.σ) state) =
        .ok (outputs.map (SystemInstrumentTransport.stateMap
          (SystemChannelPermutation.coordinates RoleTransport.σ))) := by
  obtain ⟨outputs, ran, valid, mass⟩ := all_profiles_conserve.1 state positive
  exact ⟨outputs, ran, valid, mass, SystemInstrumentTransport.success _ _ _
    (execution_map block RoleTransport.σ [] [] 0 Automatic.env 0 Baseline.program.body)
      state outputs ran⟩

/-- Exact timings still come from the separate machine-sensitive admission certificates. -/
theorem resources_still_required :
    TextResourceAudit.ScheduledMatches Baseline.certificate 3 3100 ∧
    TextResourceAudit.ScheduledMatches SlowRoute.certificate 3 4100 ∧
    TextResourceAudit.ScheduledMatches SlowDecode.certificate 3 3800 ∧
    TextResourceAudit.ScheduledMatches SlowPrepare.certificate 3 3200 :=
  ⟨baseline_exact, routing_sensitive, decoding_sensitive, preparation_sensitive⟩

#verify_clean all_instructions_recognized
#verify_clean baseline_requirements
#verify_clean route_requirements
#verify_clean decoder_requirements
#verify_clean ancilla_requirements
#verify_clean all_profiles_conserve
#verify_clean baseline_successful_transport
#verify_clean resources_still_required

end FormalRV.Examples.EncoderPhase.PhysicalExecution
