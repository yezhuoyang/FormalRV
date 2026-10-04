import FormalRV.Compile.System.Physical.SystemFramedInstrument
import FormalRV.Compile.System.Physical.SystemNativeInstrument
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSummary
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentFlatten

/-! Complete local branch contracts lift to entangled caller space and its common native
reader. These proofs preserve every output record, matrix entry and branch, and reuse
the original executor. Resource and ownership admission remain separate obligations. -/
namespace FormalRV.Compile.SystemGadgetSummary

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalArena SystemInstrument SystemInstrumentTransport SystemInstrumentSummary

theorem framed {n : Nat} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (arena : SystemEncoder.Block n) (gadgets : List SysGadget) (globals : Materialize.Bindings)
    (fuel : Nat) (env : Environment) (offset : Nat) (program : SysProg)
    (small : Summary (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (large : Summary (Matrix (S × Fin (2 ^ (n + 2))) (S × Fin (2 ^ (n + 2))) ℂ))
    (proved : Realizes (execute (SystemPhysicalInstrument.leaf arena) gadgets globals fuel
      env offset program) small)
    (images : ∀ state a b,
      resultMap (fun ρ ↦ SystemChannelFrame.block ρ a b) (.ok (large state)) =
        .ok (small (stateMap (fun ρ ↦ SystemChannelFrame.block ρ a b) state))) :
    Realizes (execute (SystemFramedInstrument.leaf arena) gadgets globals fuel
      env offset program) large := by
  intro state
  apply SystemInstrumentBlock.results_joint
  intro a b
  rw [SystemFramedInstrument.execute_block arena a b gadgets globals fuel env offset program,
    proved]
  exact (images state a b).symm

variable {n m : Nat} {space : Space} {arena : SystemEncoder.Block n}

noncomputable def nativeOutput (c : Certificate space arena)
    (summary : Summary (Matrix
      (Fin (2 ^ (space.width - c.start - (n + 2)) * 2 ^ c.start) × Fin (2 ^ (n + 2)))
      (Fin (2 ^ (space.width - c.start - (n + 2)) * 2 ^ c.start) × Fin (2 ^ (n + 2))) ℂ)) :
    Summary (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ) := fun state ↦
  (summary (stateMap (SystemNativeInstrument.coordinates c) state)).map
    (stateMap (fun M ↦ M.submatrix c.chart.index.symm c.chart.index.symm))

theorem native (c : Certificate space arena) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (summary)
    (proved : Realizes (execute (SystemFramedInstrument.leaf arena) gadgets globals fuel
      env offset program) summary) :
    Realizes (execute (SystemNativeInstrument.leaf c) gadgets globals fuel env offset program)
      (nativeOutput c summary) := by
  intro state
  apply SystemNativeInstrument.result_injective c
  rw [SystemNativeInstrument.execute_chart c gadgets globals fuel env offset program, proved]
  exact (SystemNativeInstrument.result_roundtrip c _).symm

theorem shared {callerArena : SystemEncoder.Block m} (c : Certificate space arena)
    (caller : Certificate space callerArena) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (ops : List SysOp) (flat : Lifetimes.flatten program = some ops)
    (checked : SystemNativeAgreement.check c caller env offset program = true)
    (summary : Summary (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (proved : Realizes (execute (SystemNativeInstrument.leaf c) gadgets globals fuel
      env offset program) summary) :
    Realizes (execute (SystemNativeInstrument.leaf caller) gadgets globals fuel
      env offset program) summary := by
  intro state
  rw [← proved state, SystemInstrumentConservation.execute_eq_run_dispatch,
    SystemInstrumentConservation.execute_eq_run_dispatch,
    SystemNativeAgreement.run_eq c caller _ env offset program checked]
  exact SystemInstrumentFlatten.calls_irrelevant _ _ _ env offset program ops flat state

#verify_clean framed
#verify_clean native
#verify_clean shared

end FormalRV.Compile.SystemGadgetSummary
