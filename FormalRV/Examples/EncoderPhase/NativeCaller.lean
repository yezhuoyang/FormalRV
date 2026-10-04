import FormalRV.Examples.EncoderPhase.DeclaredOffset
import FormalRV.Compile.System.Physical.SystemNativeInstrument

/-! Complete quantum execution at the declared native addresses of the relocated call.
The result transports every matrix entry and record, rather than observing only a marginal. -/
namespace FormalRV.Examples.EncoderPhase.NativeCaller

set_option autoImplicit false

open Matrix FormalRV.Compile FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTransport SystemInstrumentQuantum DeclaredOffset

noncomputable def output (state : DensityState (Fin (2 ^ space.width))) :=
  resultMap (fun M ↦ M.submatrix placement.chart.index.symm placement.chart.index.symm)
    (.ok (CompleteCaller.output (stateMap (SystemNativeInstrument.coordinates placement) state)))

/-- This is the original parsed call, with gates and resets on its actual declared addresses. -/
theorem complete (state : DensityState (Fin (2 ^ space.width))) :
    execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness 1 env 0
      program.body state = output state := by
  apply SystemNativeInstrument.result_injective placement
  rw [SystemNativeInstrument.execute_chart placement program.gadgets program.witness 1 env 0
    program.body state, DeclaredOffset.framed_complete]
  exact (SystemNativeInstrument.result_roundtrip placement _).symm

theorem complete_with_resources (state : DensityState (Fin (2 ^ space.width))) :
    execute (SystemNativeInstrument.leaf placement) program.gadgets program.witness 1 env 0
      program.body state = output state ∧
    TextResourceAudit.ScheduledMatches certificate 5 3300 :=
  ⟨complete state, declaration_and_resources.2⟩

/-- Wrong addresses cannot be hidden by the chart's change of coordinates. -/
theorem coordinate_distinguishes (ρ σ : Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ)
    (different : ρ ≠ σ) :
    SystemNativeInstrument.coordinates placement ρ ≠
      SystemNativeInstrument.coordinates placement σ :=
  fun h ↦ different (SystemNativeInstrument.coordinates_injective placement h)

#verify_clean complete
#verify_clean complete_with_resources
#verify_clean coordinate_distinguishes

end FormalRV.Examples.EncoderPhase.NativeCaller
