import FormalRV.Examples.EncoderPhase.DeclaredCaller

/-! A real parametric call at base two: the callee footprint is three identities, the caller
declares five ancilla identities, and only three ancillas plus two data qubits are live. -/
namespace FormalRV.Examples.EncoderPhase.DeclaredOffset

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentQuantum
open SystemPhysicalArena PreparationExecution SystemPhysicalInstrument
open scoped Kronecker

sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/declared_offset.sysprog"

def env := program.env
def block : SystemEncoder.Block 1 := ⟨.anc, 2⟩
def space := ofTotals env (program.totals.get (by decide +kernel))
def placement := (certify space block).get (by decide +kernel)
def checked := (SystemInitializedPlan.readMixed env block ops).get (by decide +kernel)

theorem declaration_and_resources : space.width = 7 ∧
    TextResourceAudit.ScheduledMatches certificate 5 3300 := by decide +kernel

theorem call_argument : program.body = .call "preparePhase" [.lit 2] ⟨.lit 0, .ns⟩ := by
  decide +kernel

theorem inferred_gates : checked.val.view.gates = LivePreparation.gates := rfl

theorem density_matches : SystemInterleavedPlan.density checked.val = LivePreparation.density := by
  simp only [SystemInterleavedPlan.density, SystemInterleavedPreparation.View.operator,
    inferred_gates]
  rfl

theorem live_correct (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
        (Materialize.asProgram checked.val.live) state =
      .ok [{quantum := trace state.quantum • LivePreparation.density,
            records := state.records}] := by
  rw [SystemInterleavedPlan.live_initialized checked.val checked.property, density_matches]

theorem continuation_run (μ : ℂ) (state : DensityState (Fin 8))
    (live : state.quantum = μ • LivePreparation.density) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
        (Materialize.asProgram checked.val.continuation) state =
      .ok [measuredState state .m 0 false (μ • FinalExecution.vacant),
        measuredState state .m 0 true 0] := by
  exact InterleavedAllocation.continuation_run μ state live

theorem listing_complete (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
        (Materialize.asProgram ops) state = .ok (FinalExecution.output state) := by
  rw [SystemInterleavedPlan.run_initialized checked.val checked.property, density_matches]
  rw [continuation_run (trace state.quantum) _ rfl]
  rfl

/-- The actual parameterized dispatch has the same local action after checked relocation. -/
theorem dispatched_complete (state : DensityState (Fin 8)) :
    execute (leaf block) program.gadgets program.witness 1 env 0 program.body state =
      .ok (FinalExecution.output state) := by
  exact CompleteCaller.local_complete state

/-- The same local contract determines all caller blocks, including off-diagonal coherence. -/
theorem framed_complete {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (state : DensityState (S × Fin 8)) :
    execute (SystemFramedInstrument.leaf block) program.gadgets program.witness 1 env 0
      program.body state = .ok (CompleteCaller.output state) := by
  apply SystemInstrumentBlock.results_joint
  intro a b
  rw [SystemFramedInstrument.execute_block block a b program.gadgets program.witness 1 env 0
    program.body state, dispatched_complete]
  exact (CompleteCaller.output_block state a b).symm

noncomputable def localChannel := SystemPhysicalKraus.preparation
  checked.val.view.prepared checked.val.view.operator

theorem local_contract (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    localChannel.run ρ = trace ρ • LivePreparation.density := by
  have h := SystemPhysicalKraus.prepared checked.val.view.prepared checked.val.view.operator
    checked.property ρ
  change localChannel.run ρ = trace ρ • SystemInterleavedPlan.density checked.val at h
  rwa [density_matches] at h

theorem declared_caller (ρ : Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) :
    (SystemChannelFrameLayout.atLayout localChannel placement.chart.index.symm).run ρ =
      (partialTrace (ρ.submatrix placement.chart.index placement.chart.index) ⊗ₖ
        LivePreparation.density).submatrix placement.chart.index.symm placement.chart.index.symm :=
  SystemPhysicalBinding.framed_contract placement localChannel LivePreparation.density
    local_contract ρ

#verify_clean declaration_and_resources
#verify_clean call_argument
#verify_clean inferred_gates
#verify_clean density_matches
#verify_clean live_correct
#verify_clean continuation_run
#verify_clean listing_complete
#verify_clean dispatched_complete
#verify_clean framed_complete
#verify_clean local_contract
#verify_clean declared_caller

end FormalRV.Examples.EncoderPhase.DeclaredOffset
