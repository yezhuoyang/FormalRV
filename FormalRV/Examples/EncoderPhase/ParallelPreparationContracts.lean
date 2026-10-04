import FormalRV.Examples.EncoderPhase.StructuredParallelExecution
import FormalRV.Examples.EncoderPhase.InterleavedAllocation
import FormalRV.Compile.System.Physical.SystemPreparationReadout
import FormalRV.Compile.System.Physical.SystemGadgetSummary

/-! Local complete-output contracts for the two actual preparation call instances. Only the
thirteen-instruction callee is inspected; the caller later composes its opaque branch summaries. -/
namespace FormalRV.Examples.EncoderPhase.ParallelPreparationContracts

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemPhysicalArena SystemPhysicalInstrument
open SystemInstrument SystemInstrumentTransport SystemInstrumentQuantum SystemInstrumentSummary
open ParallelGadgetOrdering
open scoped Kronecker

def gadget := program.gadgets.get ⟨0, by decide +kernel⟩
def bodyOps := (Lifetimes.flatten gadget.body).get (by decide +kernel)
def localEnv (lane : Fin 2) := Materialize.envOf [("base", 2 + 3 * lane.val), ("record", lane.val)]
def localArena (lane : Fin 2) : SystemEncoder.Block 1 := ⟨.anc, 2 + 3 * lane.val⟩
def localPlacement (lane : Fin 2) : Certificate space (localArena lane) :=
  ⟨Or.inl rfl, by have h := lane.isLt; change 2 + 3 * lane.val + 3 ≤ 8; omega⟩

def plan (lane : Fin 2) :=
  (SystemInterleavedPlan.read (localEnv lane) (localArena lane) bodyOps).get
    (by fin_cases lane <;> decide +kernel)

theorem initializes (lane : Fin 2) : SystemInterleavedPlan.Initializes (plan lane) := by
  apply SystemInterleavedPlan.initializes_checked
  fin_cases lane <;> decide +kernel

theorem density (lane : Fin 2) :
    SystemInterleavedPlan.density (plan lane) = LivePreparation.density := by
  fin_cases lane <;> rfl

noncomputable def localOutput (lane : Fin 2) (state : DensityState (Fin 8)) :=
  [measuredState state .m lane.val false (trace state.quantum • FinalExecution.vacant),
    measuredState state .m lane.val true 0]

theorem local_run (lane : Fin 2) (calls : Calls (Matrix (Fin 8) (Fin 8) ℂ))
    (offset : Nat) (state : DensityState (Fin 8)) :
    run (leaf (localArena lane)) calls (localEnv lane) offset
      (Materialize.asProgram bodyOps) state = .ok (localOutput lane state) := by
  rw [SystemInterleavedPlan.run_initialized (plan lane) (initializes lane), density]
  change run _ _ _ _ (Materialize.asProgram (plan lane).continuation) _ = _
  have suffix := SystemPreparationReadout.suffix (localEnv lane) (localArena lane) calls offset
    (bodyOps.get ⟨9, by decide +kernel⟩) (bodyOps.get ⟨10, by decide +kernel⟩)
    (bodyOps.get ⟨11, by decide +kernel⟩) (bodyOps.get ⟨12, by decide +kernel⟩)
    [0, 1] [2] 2 .m lane.val
    (by fin_cases lane <;> rfl) (by fin_cases lane <;> rfl)
    (by fin_cases lane <;> rfl) (by fin_cases lane <;> rfl)
    LivePreparation.density FinalExecution.vacant FinalExecution.retired_branch
    (trace state.quantum) ⟨trace state.quantum • LivePreparation.density, state.records⟩ rfl
  have tail : (plan lane).continuation =
      [bodyOps.get ⟨9, by decide +kernel⟩, bodyOps.get ⟨10, by decide +kernel⟩,
        bodyOps.get ⟨11, by decide +kernel⟩, bodyOps.get ⟨12, by decide +kernel⟩] := by
    fin_cases lane <;> rfl
  rw [tail]
  exact suffix

theorem local_complete (lane : Fin 2) (fuel offset : Nat) (state : DensityState (Fin 8)) :
    execute (leaf (localArena lane)) program.gadgets program.witness fuel
      (localEnv lane) offset gadget.body state = .ok (localOutput lane state) := by
  rw [SystemInstrumentConservation.execute_eq_run_dispatch]
  rw [SystemInstrumentFlatten.run_flatten _ _ _ _ gadget.body bodyOps
    (by decide +kernel) ((plan lane).leaves offset)]
  exact local_run lane _ offset state

section Framed

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def framedOutput (lane : Fin 2) (state : DensityState (S × Fin 8)) :=
  [measuredState state .m lane.val false
      (PreparationExecution.partialTrace state.quantum ⊗ₖ FinalExecution.vacant),
    measuredState state .m lane.val true 0]

theorem output_block (lane : Fin 2) (state : DensityState (S × Fin 8)) (a b : S) :
    resultMap (fun ρ ↦ SystemChannelFrame.block ρ a b) (.ok (framedOutput lane state)) =
      .ok (localOutput lane (stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) state)) := by
  simp only [framedOutput, localOutput, resultMap, List.map_cons, List.map_nil,
    stateMap, measuredState, State.write, SystemInstrumentBlock.block_tensor,
    SystemInstrumentBlock.block_zero, SystemInstrumentBlock.trace_block]

theorem framed_complete [Nonempty S] (lane : Fin 2) (fuel offset : Nat) :
    Realizes (execute (SystemFramedInstrument.leaf (localArena lane)) program.gadgets
      program.witness fuel (localEnv lane) offset gadget.body) (framedOutput (S := S) lane) :=
  SystemGadgetSummary.framed (localArena lane) program.gadgets program.witness fuel
    (localEnv lane) offset gadget.body (localOutput lane) (framedOutput lane)
    (local_complete lane fuel offset) (output_block lane)

end Framed

noncomputable def nativeOutput (lane : Fin 2) :=
  SystemGadgetSummary.nativeOutput (localPlacement lane) (framedOutput lane)

theorem body_agreement (lane : Fin 2) (offset : Nat) :
    SystemNativeAgreement.check (localPlacement lane) placement
      (localEnv lane) offset gadget.body = true := by
  fin_cases lane <;> rfl

theorem common_complete (lane : Fin 2) (fuel offset : Nat) :
    Realizes (execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness
      fuel (localEnv lane) offset gadget.body) (nativeOutput lane) := by
  apply SystemGadgetSummary.shared (localPlacement lane) placement program.gadgets program.witness
    fuel (localEnv lane) offset gadget.body bodyOps (by decide +kernel) (body_agreement lane offset)
  exact SystemGadgetSummary.native (localPlacement lane) program.gadgets program.witness fuel
    (localEnv lane) offset gadget.body (framedOutput lane) (framed_complete lane fuel offset)

#verify_clean initializes
#verify_clean density
#verify_clean local_run
#verify_clean local_complete
#verify_clean output_block
#verify_clean framed_complete
#verify_clean body_agreement
#verify_clean common_complete

end FormalRV.Examples.EncoderPhase.ParallelPreparationContracts
