import FormalRV.Compile.System.Physical.SystemInterleavedPlan
import FormalRV.Compile.System.Physical.SystemFramedInstrument
import FormalRV.Compile.System.Physical.SystemReadoutRetirement
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSummary

/-! A reusable complete local preparation/readout contract. The exact reader supplies all
four continuation actions and the return record; local quantum work proves the retained
branches. Caller frame transport and opaque composition can then reuse this result. -/
namespace FormalRV.Compile.SystemPreparationReadout

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemPhysicalInstrument SystemInstrument SystemInstrumentQuantum SystemInstrumentTransport
open SystemReadoutRetirement

variable {n : Nat}

theorem suffix (env : Environment) (arena : SystemEncoder.Block n)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) (offset : Nat)
    (a b c d : SysOp) (before after : List (Fin (n + 2))) (q : Fin (n + 2))
    (reg : FormalRV.QParamPPM.CReg) (index : Nat)
    (ha : read env arena a = some (.retire before))
    (hb : read env arena b = some (.measure q reg index))
    (hc : read env arena c = some (.retire after))
    (hd : read env arena d = some .service)
    (density target : Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)
    (branches : ∀ (μ : ℂ) (bit : Bool), resetWires after
      (branch (FormalRV.PauliRotation.axisMat (n + 2) [⟨q.val, .z⟩]) bit
        (resetWires before (μ • density))) = if bit then 0 else μ • target)
    (μ : ℂ) (state : DensityState (Fin (2 ^ (n + 2)))) (live : state.quantum = μ • density) :
    run (leaf arena) calls env offset (Materialize.asProgram [a, b, c, d]) state =
      .ok [measuredState state reg index false (μ • target),
        measuredState state reg index true 0] := by
  simp only [Materialize.asProgram, List.foldr_cons, List.foldr_nil, run, leaf,
    ha, hb, hc, hd, Action.step, channel, SystemInstrumentQuantum.measure, List.map_cons,
    List.map_nil, pureStep, follow, collect, List.append_nil, List.cons_append,
    measuredState, State.write]
  change (Except.ok [measuredState state reg index false
      (resetWires after (branch _ false (resetWires before state.quantum))),
    measuredState state reg index true
      (resetWires after (branch _ true (resetWires before state.quantum)))] : Result _) = _
  rw [live, branches, branches]
  rfl

#verify_clean suffix

end FormalRV.Compile.SystemPreparationReadout
