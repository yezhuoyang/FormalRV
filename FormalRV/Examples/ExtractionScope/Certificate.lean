import FormalRV.Compile.Extraction.ExtractionCertificateCommand
import FormalRV.QParamSpecSys.Instrument.SystemInstrument

/-! Source-linked certificates for actual compiler output. The loop theorem is symbolic
in the original round parameter and keeps the extraction gadget as an opaque call. -/
namespace FormalRV.Examples.ExtractionScope.Four
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrument FormalRV.QParamPPM.Instrument
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_qec_extraction from "FormalRV/Examples/ExtractionScope/four.qec"
  on "FormalRV/Examples/ExtractionScope/four.machine"
  under "FormalRV/Examples/ExtractionScope/four.sysspec"
  to "FormalRV/Examples/ExtractionScope/four.sysprog"

def loop : SysProg := match program.body with | .seq first _ => first | _ => .skip
def call : SysProg := match loop with | .forRange _ _ _ _ body => body | _ => .skip
def env (n : Nat) : Environment := fun name ↦ if name = "rv_r" then n else 0

theorem source_loop_shape :
    loop = .forRange "rv_r_1" (.lit 0) extractionRequest.rounds ⟨.lit 7700, .ns⟩ call := rfl

theorem source_count_and_base (n : Nat) :
    extractionRequest.rounds.eval (env n) = n ∧
      extractionRequest.site.edst.lo.eval (env n) = n := ⟨rfl, rfl⟩

theorem actual_call {α : Type*} (leaf : Leaf α) (calls : Calls α) (n i offset : Nat)
    (state : State α) :
    run leaf calls (SystemInstrument.bind (env n) "rv_r_1" i) offset call state =
      calls "surfaceRound" [0, i * 2, extractionRequest.site.edst.lo.eval (env n) + i * 2]
        offset state := by
  change calls "surfaceRound" [0, i * 2, n + i * 2] (offset + 0) state = _
  simp only [Nat.add_zero, source_count_and_base]

theorem loop_execution {α : Type*} (leaf : Leaf α) (calls : Calls α) (n offset : Nat)
    (state : State α) :
    run leaf calls (env n) offset loop state =
      runIndices (fun i ↦ calls "surfaceRound" [0, i * 2, n + i * 2]
        (offset + i * 7700)) (List.range n) state := by
  rw [source_loop_shape]
  change runIndices (fun i ↦ run leaf calls
    (SystemInstrument.bind (env n) "rv_r_1" (0 + i))
    (offset + i * 7700) call) (List.range (n - 0)) state = _
  simp only [Nat.zero_add, Nat.sub_zero]
  have steps : ∀ i, run leaf calls (SystemInstrument.bind (env n) "rv_r_1" i)
      (offset + i * 7700) call = calls "surfaceRound" [0, i * 2, n + i * 2]
        (offset + i * 7700) := by
    intro i
    funext state
    exact actual_call leaf calls n i (offset + i * 7700) state
  rw [runIndices_congr _ _ steps]

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 25100 :=
  by decide +kernel

#verify_clean source_loop_shape
#verify_clean source_count_and_base
#verify_clean actual_call
#verify_clean loop_execution
#verify_clean hand_observation
end FormalRV.Examples.ExtractionScope.Four

namespace FormalRV.Examples.ExtractionScope.Steane
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
sys_certify_qec_extraction from "FormalRV/Examples/ExtractionScope/steane.qec"
  on "FormalRV/Examples/ExtractionScope/steane.machine"
  under "FormalRV/Examples/ExtractionScope/steane.sysspec"
  to "FormalRV/Examples/ExtractionScope/steane.sysprog"
theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 8 72800 := by decide +kernel
#verify_clean hand_observation
end FormalRV.Examples.ExtractionScope.Steane
