import FormalRV.Compile.System.Physical.SystemStreamingDecodeScope
import FormalRV.Compile.System.Protocol.SystemWrapperScope
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Universally quantified clock and record identities read from three fresh compiler outputs.
The source round parameter deliberately collides with compiler binder prefixes in two files.
Only local syntax is inspected; no expanded loop is evaluated by these proofs. -/
namespace FormalRV.Examples.StreamingMaintenance.SourceTiming
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.QEC.Parametric FormalRV.QParamSys.Parser Materialize
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace two
sys_def program from "FormalRV/Examples/StreamingMaintenance/rv_maint_decode.sysprog"
end two
namespace one
sys_def program from "FormalRV/Examples/StreamingMaintenance/rv_maint_round.sysprog"
end one
namespace three
sys_def program from "FormalRV/Examples/StreamingMaintenance/ordinary.sysprog"
end three

inductive Variant where
  | one | two | three
  deriving DecidableEq

def output : Variant → SysFile
  | .one => one.program | .two => two.program | .three => three.program

def capacity : Variant → Nat | .one => 1 | .two => 2 | .three => 3
def latency : Variant → Nat | .one => 1500 | .two => 2000 | .three => 3000
def parameter : Variant → String
  | .one => "rv_maint_round" | .two => "rv_maint_decode" | .three => "ordinary"

def loops : SysProg → List (String × IdxExpr × IdxExpr × Time)
  | .skip | .op _ | .call _ _ _ => []
  | .seq a b => loops a ++ loops b
  | .guard _ body => loops body
  | .forRange name lo hi period body => (name, lo, hi, period) :: loops body

def outer (v : Variant) := (loops (output v).body)[0]'(by cases v <;> decide +kernel)
def inner (v : Variant) := (loops (output v).body)[1]'(by cases v <;> decide +kernel)
def leaves (v : Variant) := SystemWrapperScope.leaves (output v).body
def decoder (v : Variant) := (leaves v)[17]'(by cases v <;> decide +kernel)
def scope (v : Variant) (rounds batch round : Nat) :=
  envOf [((inner v).1, round), ((outer v).1, batch), (parameter v, rounds)]

theorem complete_shape (v : Variant) :
    (output v).params = [parameter v] ∧ (output v).gadgets = [] ∧
      (loops (output v).body).length = 2 ∧ (leaves v).length = 18 ∧
      (leaves v).filter (fun op ↦ match op.kind with
        | .decodeSyndrome _ => true | _ => false) = [decoder v] := by
  cases v <;> decide +kernel

theorem loop_clocks (v : Variant) (rounds batch round : Nat) :
    (outer v).2.2.1.eval (scope v rounds batch round) =
        DecodeBatching.jobs rounds (capacity v) ∧
      (inner v).2.2.1.eval (scope v rounds batch round) =
        DecodeBatching.size rounds (capacity v) batch ∧
      (outer v).2.2.2.toNs (scope v rounds batch round) =
        capacity v * 7700 + latency v ∧
      (inner v).2.2.2.toNs (scope v rounds batch round) = 7700 := by
  cases v <;> dsimp only [scope, outer, inner, output] <;>
    delta one.program two.program three.program <;>
    simp [loops, parameter, capacity, latency, envOf, nexpr_eval, Time.toNs,
      DecodeBatching.jobs, DecodeBatching.size] <;> split <;> omega

theorem decoder_clock (v : Variant) (rounds batch : Nat) :
    batch * (capacity v * 7700 + latency v) +
      (decoder v).startAt.toNs (scope v rounds batch 0) =
        StreamingDecode.decodeStart rounds (capacity v) 7700 (latency v) batch := by
  cases v <;> dsimp only [decoder, leaves, scope, outer, inner, output] <;>
    delta one.program two.program three.program <;>
    simp [SystemWrapperScope.leaves, loops, parameter, capacity, latency,
      envOf, nexpr_eval, Time.toNs, StreamingDecode.decodeStart, StreamingDecode.batchStart,
      DecodeBatching.size] <;> omega

theorem actual_response (v : Variant) (rounds round ready : Nat) (present : round < rounds)
    (begun : StreamingDecode.roundStart (capacity v) 7700 (latency v) round ≤ ready)
    (finished : ready ≤ StreamingDecode.roundStart (capacity v) 7700 (latency v) round + 7700) :
    let start := round / capacity v * (capacity v * 7700 + latency v) +
      (decoder v).startAt.toNs (scope v rounds (round / capacity v) 0)
    ready ≤ start ∧ start + latency v - ready ≤ capacity v * 7700 + latency v := by
  dsimp only
  rw [decoder_clock]
  exact StreamingDecode.response_bound rounds (capacity v) 7700 (latency v) round ready
    (by cases v <;> decide) present begun finished

def allocations (v : Variant) := (leaves v).filter fun op ↦ match op.kind with
  | .requestAncilla _ => true | _ => false

def measurements (v : Variant) := (leaves v).filter fun op ↦ match op.kind with
  | .measure _ => true | _ => false

/-- The compiler keeps the global round index in both fresh ancilla and record identities. -/
theorem actual_addresses (v : Variant) (rounds batch round : Nat) :
    (allocations v).flatMap (Lifetimes.allocationKeys (scope v rounds batch round)) =
      [(.anc, 2 * (batch * capacity v + round)),
        (.anc, 2 * (batch * capacity v + round) + 1)] ∧
      (measurements v).flatMap (fun op ↦ Protocol.recordKeys (scope v rounds batch round)
        op.writes) = [(.syndrome, 2 * (batch * capacity v + round)),
          (.syndrome, 2 * (batch * capacity v + round) + 1)] := by
  cases v <;> dsimp only [allocations, measurements, leaves, scope, outer, inner, output] <;>
    delta one.program two.program three.program <;>
    simp [SystemWrapperScope.leaves, loops, parameter, capacity, envOf, nexpr_eval,
      Lifetimes.allocationKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf] <;> omega

/-- Different bounded batch/round/check positions never alias, including a partial final batch.
Together with the actual address equation this supplies the physical SSA identity obligation. -/
theorem address_injective (v : Variant) (batch round check otherBatch otherRound otherCheck : Nat)
    (roundBound : round < capacity v) (otherBound : otherRound < capacity v)
    (checkBound : check < 2) (otherCheckBound : otherCheck < 2)
    (equal : 2 * (batch * capacity v + round) + check =
      2 * (otherBatch * capacity v + otherRound) + otherCheck) :
    batch = otherBatch ∧ round = otherRound ∧ check = otherCheck := by
  cases v <;> simp only [capacity] at * <;> omega

#verify_clean complete_shape
#verify_clean loop_clocks
#verify_clean decoder_clock
#verify_clean actual_response
#verify_clean actual_addresses
#verify_clean address_injective
end FormalRV.Examples.StreamingMaintenance.SourceTiming
