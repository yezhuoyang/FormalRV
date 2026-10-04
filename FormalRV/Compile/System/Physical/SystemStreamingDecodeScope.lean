import FormalRV.Compile.System.Physical.SystemDecodeBatchScope
import FormalRV.QParamSpecSys.Machine.StreamingDecode

/-! The bounded-delay theorem applied to the real decoder operand and clock expressions.
The inherited origin and round-count expression remain in their caller scope. Only the fresh
batch binder is rebound. Record partition, bandwidth, decoder slots and physical identity use
the existing decoder contract; this module changes its scheduled placement, not its semantics. -/
namespace FormalRV.Compile.SystemStreamingDecodeScope
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open SystemDecodeBatchScope
set_option autoImplicit false

def startExpr (binder : String) (rounds origin : IdxExpr) (capacity period : Nat) : IdxExpr :=
  .add origin (.mul (sizeExpr binder rounds capacity) (.lit period))

def decoder (binder : String) (rounds base origin : IdxExpr)
    (capacity checks period : Nat) (reg : CReg) : SysOp :=
  operation binder rounds base (startExpr binder rounds origin capacity period) capacity checks reg

theorem emitted_clock (binder : String) (rounds base origin : IdxExpr)
    (capacity checks period latency : Nat) (reg : CReg)
    (freeRounds : IndexScope.absent binder rounds = true)
    (freeOrigin : IndexScope.absent binder origin = true) (env : String → Nat) (index : Nat) :
    index * (capacity * period + latency) +
      (decoder binder rounds base origin capacity checks period reg).startAt.toNs
        (SystemInstrument.bind env binder index) =
      origin.eval env + StreamingDecode.decodeStart (rounds.eval env) capacity period latency
        index := by
  have unchanged := IndexScope.independent binder origin freeOrigin env [] index
  change origin.eval (SystemInstrument.bind env binder index) = origin.eval env at unchanged
  simp only [decoder, operation, startExpr, Time.toNs, nexpr_eval,
    size_eval binder rounds capacity freeRounds, unchanged, StreamingDecode.decodeStart,
    StreamingDecode.batchStart]
  omega

/-- The actual operation reads each source record in one and only one batch. -/
theorem records_once (binder : String) (rounds base origin : IdxExpr)
    (capacity checks period : Nat) (reg : CReg)
    (freeRounds : IndexScope.absent binder rounds = true)
    (freeBase : IndexScope.absent binder base = true) (env : String → Nat)
    (positive : 0 < capacity) (hasChecks : 0 < checks) (record : Nat)
    (inside : record < rounds.eval env * checks) : ∃! index,
    index < (jobsExpr rounds capacity).eval env ∧
      (reg, base.eval env + record) ∈ Protocol.recordKeys (SystemInstrument.bind env binder index)
        (decoder binder rounds base origin capacity checks period reg).reads :=
  unique_record binder rounds base (startExpr binder rounds origin capacity period)
    capacity checks reg freeRounds freeBase env positive hasChecks record inside

/-- A local round's measured-record readiness bound becomes a bound on the actual emitted
decoder completion. The period is derived from that round's physical schedule. -/
theorem response (binder : String) (rounds base origin : IdxExpr)
    (capacity checks period latency : Nat) (reg : CReg)
    (freeRounds : IndexScope.absent binder rounds = true)
    (freeOrigin : IndexScope.absent binder origin = true) (env : String → Nat)
    (positive : 0 < capacity) (round ready : Nat) (present : round < rounds.eval env)
    (begun : origin.eval env + StreamingDecode.roundStart capacity period latency round ≤ ready)
    (finished : ready ≤
      origin.eval env + StreamingDecode.roundStart capacity period latency round + period) :
    let actual := round / capacity * (capacity * period + latency) +
      (decoder binder rounds base origin capacity checks period reg).startAt.toNs
        (SystemInstrument.bind env binder (round / capacity))
    ready ≤ actual ∧ actual + latency - ready ≤ capacity * period + latency := by
  have localReady := StreamingDecode.response_bound (rounds.eval env) capacity period latency
    round (ready - origin.eval env) positive present (by omega) (by omega)
  dsimp only
  rw [emitted_clock binder rounds base origin capacity checks period latency reg
    freeRounds freeOrigin env (round / capacity)]
  unfold StreamingDecode.decodeFinish at localReady
  omega

theorem bandwidth (binder : String) (rounds base origin : IdxExpr)
    (checks period bandwidth : Nat) (reg : CReg) (timing : SysParams)
    (freeRounds : IndexScope.absent binder rounds = true)
    (freeBase : IndexScope.absent binder base = true) (env : String → Nat) (index : Nat)
    (positive : 0 < timing.decoderLatencyNs) :
    MachineContract.weight timing (SystemInstrument.bind env binder index) .classical
      (decoder binder rounds base origin
        (DecodeBatching.limit bandwidth timing.decoderLatencyNs checks) checks period reg) ≤
      bandwidth :=
  SystemDecodeBatchScope.bandwidth binder rounds base
    (startExpr binder rounds origin
      (DecodeBatching.limit bandwidth timing.decoderLatencyNs checks) period)
    checks bandwidth reg timing freeRounds freeBase env index positive

#verify_clean emitted_clock
#verify_clean records_once
#verify_clean response
#verify_clean bandwidth
end FormalRV.Compile.SystemStreamingDecodeScope
