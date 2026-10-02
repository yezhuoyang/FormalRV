import FormalRV.Examples.GE2021PreparationShared.PlacementBoundary
import FormalRV.Examples.GE2021Readout.MaintenanceSource

/-! Apply the saved extraction boundary to the actual nested preparation call site.
The loop remains symbolic: index arithmetic establishes disjoint workspace and records for
every iteration. The preparation prefix and decoder executions are separate obligations. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationLoop
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def loop := (GE2021Readout.MaintenanceSource.findLoop "rv_maint_decode" Input.program.body).get (by rfl)
def batch := match loop with | .forRange _ _ _ _ body => body | _ => .skip
def rounds := match batch with | .seq (.forRange _ _ hi _ _) _ => hi | _ => .lit 0
def callSite := match batch with | .seq (.forRange _ _ _ _ body) _ => body | _ => .skip
def decoder := match batch with
  | .seq _ (.op op) => op
  | _ => {kind := .decodeSyndrome (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}
def arguments := match callSite with | .call _ args _ => args | _ => []
def privateBase := arguments[1]!
def recordBase := arguments[2]!
def locals (batch round : Nat) : Bindings := [("rv_maint_round", round), ("rv_maint_decode", batch)]
def epoch (batch round : Nat) := 1073400 * batch + 353800 * round + 1735720

theorem source_structure : loop = .forRange "rv_maint_decode" (.lit 0) (.lit 9)
    ⟨.lit 1073400, .ns⟩ (.seq (.forRange "rv_maint_round" (.lit 0) rounds
      ⟨.lit 353800, .ns⟩ callSite) (.op decoder)) := rfl

theorem call_structure : callSite = .call "surfaceRoundLogicalAncilla"
    [.lit 0, privateBase, recordBase] ⟨.lit 1735720, .ns⟩ := rfl

theorem trip_count (env : String → Nat) (legal : env "rv_maint_decode" < 9) :
    rounds.eval env = 3 := by
  change 3 - (3 - (27 - env "rv_maint_decode" * 3)) = 3
  omega

theorem private_base (globals : Bindings) (batch round : Nat) :
    privateBase.eval (envOf (locals batch round ++ globals)) = (batch * 3 + round) * 728 + 729 := rfl

theorem record_base (globals : Bindings) (batch round : Nat) :
    recordBase.eval (envOf (locals batch round ++ globals)) = (batch * 3 + round) * 728 := rfl

/-- One opaque action is assembled from the actual call syntax, with arbitrary caller globals. -/
noncomputable def call (globals : Bindings) (active : List String) (batch round : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceServices.Block Input.timing Input.program.gadgets globals (PlacementContract.fields globals)
      (VerifiedResources.factoryDemand []) (locals batch round) active
      (1073400 * batch + 353800 * round) callSite := by
  rw [call_structure]
  exact PlacementMemory.callBlock globals (locals batch round) active _ (.lit 0) privateBase recordBase
    ⟨.lit 1735720, .ns⟩ fresh (by rfl) (by rw [private_base]; change 0 + 729 ≤ _; omega)

theorem one_action (globals : Bindings) (active : List String) (batch round : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (call globals active batch round fresh).actions =
      [.call (PlacementMemory.summary 0 ((batch * 3 + round) * 728 + 729) (epoch batch round))] := rfl

theorem borrowed_private_separate (batch round : Nat) :
    0 + 729 ≤ (batch * 3 + round) * 728 + 729 := by omega

/-- The same public callee certificate serves every actual nested iteration. -/
noncomputable def boundary (globals : Bindings) (active : List String) (batch round : Nat) :=
  PlacementBoundary.certificate globals active 0 ((batch * 3 + round) * 728 + 729)
    ((batch * 3 + round) * 728) (epoch batch round) (borrowed_private_separate batch round)

theorem within_registers (batch round : Nat) (batchLegal : batch < 9) (roundLegal : round < 3) :
    (batch * 3 + round) * 728 + 729 + 728 ≤ 20385 ∧
      (batch * 3 + round) * 728 + 728 ≤ 19656 := by omega

theorem fresh_records (a b r s : Nat) (ra : r < 3) (sb : s < 3)
    (later : a < b ∨ a = b ∧ r < s) :
    (a * 3 + r) * 728 + 728 ≤ (b * 3 + s) * 728 := by omega

theorem calls_separated (a b r s : Nat) (ra : r < 3) (sb : s < 3)
    (later : a < b ∨ a = b ∧ r < s) : epoch a r + 353800 ≤ epoch b s := by
  unfold epoch
  omega

theorem three_round_decode (env : String → Nat) (legal : env "rv_maint_decode" < 9) :
    decoder.kind = .decodeSyndrome rounds ∧ bandBits env decoder.reads = 2184 ∧
      MachineContract.weight Input.timing env .classical decoder = 182 := by
  have count := trip_count env legal
  change 3 - (3 - (27 - env "rv_maint_decode" * 3)) = 3 at count
  have width : bandBits env decoder.reads = 2184 := by
    change 0 + (env "rv_maint_decode" * 3 * 728 +
      (3 - (3 - (27 - env "rv_maint_decode" * 3))) * 728 - 1 + 1 -
      (env "rv_maint_decode" * 3 * 728 +
      (1 - (3 - (3 - (27 - env "rv_maint_decode" * 3))) * 728))) = 2184
    rw [count]
    omega
  refine ⟨rfl, width, ?_⟩
  change MachineContract.ratePerUs (bandBits env decoder.reads + 0) 12000 + 0 = 182
  rw [width]
  decide +kernel

#verify_clean source_structure
#verify_clean call_structure
#verify_clean trip_count
#verify_clean private_base
#verify_clean record_base
#verify_clean call
#verify_clean one_action
#verify_clean boundary
#verify_clean within_registers
#verify_clean fresh_records
#verify_clean calls_separated
#verify_clean three_round_decode
end FormalRV.Examples.GE2021PreparationShared.PreparationLoop
