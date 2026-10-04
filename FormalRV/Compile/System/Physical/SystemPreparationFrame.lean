import FormalRV.Compile.System.Physical.SystemPhysicalKraus
import FormalRV.Compile.System.Physical.SystemInitializedPlan

/-! Local execution supplies a reusable preparation channel, whose caller framing follows
without inspecting its reset/gate implementation again. These are quantum contracts for the
recognized live prefix; the original continuation and resource/SSA checks remain in force. -/
namespace FormalRV.Compile.SystemPreparationFrame

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrument SystemInstrumentQuantum SystemInstrumentTransport
open SystemPhysicalInstrument PreparationExecution ObservedPreparationExecution
open scoped Kronecker

variable {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n} {ops : List SysOp}

theorem contiguous_run (plan : SystemPreparationPlan.Plan env block ops)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram plan.live) state =
      channel (SystemPhysicalKraus.preparation plan.prepared plan.operator).run state := by
  rw [plan.live_run]
  simp only [SystemInstrumentQuantum.unitary, channel, SystemPhysicalKraus.preparation_run]

theorem mixed_run (plan : SystemInterleavedPlan.Plan env block ops)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram plan.live) state =
      channel (SystemPhysicalKraus.preparation plan.view.prepared plan.view.operator).run
        state := by
  rw [SystemInterleavedPreparation.read_run _ _ _ _ plan.liveRead]
  simp only [SystemInstrumentQuantum.unitary, channel, SystemPhysicalKraus.preparation_run]

theorem contiguous_caller {S : Type*} [Fintype S] [DecidableEq S]
    (plan : SystemPreparationPlan.Plan env block ops)
    (initializes : SystemPreparationContract.Initializes plan)
    (ρ : Matrix (S × Fin (2 ^ (n + 2))) (S × Fin (2 ^ (n + 2))) ℂ) :
    (SystemChannelFrame.frame
      (SystemPhysicalKraus.preparation plan.prepared plan.operator)).run ρ =
        partialTrace ρ ⊗ₖ SystemPreparationContract.density plan :=
  SystemPhysicalKraus.framed_prepared _ _ initializes ρ

theorem mixed_caller {S : Type*} [Fintype S] [DecidableEq S]
    (plan : SystemInterleavedPlan.Plan env block ops)
    (initializes : SystemInterleavedPlan.Initializes plan)
    (ρ : Matrix (S × Fin (2 ^ (n + 2))) (S × Fin (2 ^ (n + 2))) ℂ) :
    (SystemChannelFrame.frame
      (SystemPhysicalKraus.preparation plan.view.prepared plan.view.operator)).run ρ =
        partialTrace ρ ⊗ₖ SystemInterleavedPlan.density plan :=
  SystemPhysicalKraus.framed_prepared _ _ initializes ρ

/-- A reader-produced initialized plan supplies the whole local premise for caller framing. -/
theorem checked_mixed_caller {S : Type*} [Fintype S] [DecidableEq S]
    (checked : {plan : SystemInterleavedPlan.Plan env block ops //
      SystemInterleavedPlan.Initializes plan})
    (ρ : Matrix (S × Fin (2 ^ (n + 2))) (S × Fin (2 ^ (n + 2))) ℂ) :
    (SystemChannelFrame.frame
      (SystemPhysicalKraus.preparation checked.val.view.prepared checked.val.view.operator)).run ρ =
        partialTrace ρ ⊗ₖ SystemInterleavedPlan.density checked.val :=
  mixed_caller checked.val checked.property ρ

#verify_clean contiguous_run
#verify_clean mixed_run
#verify_clean contiguous_caller
#verify_clean mixed_caller
#verify_clean checked_mixed_caller

end FormalRV.Compile.SystemPreparationFrame
