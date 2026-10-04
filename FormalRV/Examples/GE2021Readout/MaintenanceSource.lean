import FormalRV.Examples.GE2021Readout.Input
import FormalRV.QParamSpecSys.Machine.MachineRates

/-! Inspect the actual compiled maintenance syntax without expanding calls or loop trips.
The decoder count and transferred width are proved for every legal batch index, independently
of all caller addresses and program parameters. The source retains nine three-round batches. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 16000000
set_option Elab.async false

def findLoop (name : String) : SysProg → Option SysProg
  | .forRange binder lo hi period body =>
      if name = binder then some (.forRange binder lo hi period body) else findLoop name body
  | .seq left right => (findLoop name left).orElse (fun _ ↦ findLoop name right)
  | .guard _ body => findLoop name body
  | _ => none

def loop := (findLoop "rv_maint_decode" Input.readout.body).get (by rfl)
def batch := match loop with | .forRange _ _ _ _ body => body | _ => .skip
def roundLoop := match batch with | .seq rounds _ => rounds | _ => .skip
def rounds := match roundLoop with | .forRange _ _ hi _ _ => hi | _ => .lit 0
def callSite := match roundLoop with | .forRange _ _ _ _ body => body | _ => .skip
def decoder := match batch with
  | .seq _ (.op op) => op
  | _ => {kind := .decodeSyndrome (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}
def band := match decoder.reads with
  | first :: _ => first
  | [] => ⟨.lit 0, .lit 0, .syndrome⟩

def readoutCount (env : String → Nat) :=
  (env "bits" + env "gSep" - 1) / env "gSep" * (env "pieceLen" * 2 + 1)

def recordPrefix (env : String → Nat) :=
  env "rv_synbase" + readoutCount env * 19710 + (readoutCount env - 1) * 19710 +
    env "i" * ((readoutCount env - 1) * 19710 + env "dataBlocks" * 19656 + 19711) +
    env "i" * 19710 + env "rv_maint_patch" * 19656 + env "rv_maint_decode" * 3 * 728

theorem loop_structure : loop = .forRange "rv_maint_decode" (.lit 0) (.lit 9)
    ⟨.lit 1073400, .ns⟩
      (.seq (.forRange "rv_maint_round" (.lit 0) rounds ⟨.lit 353800, .ns⟩ callSite)
        (.op decoder)) := by rfl

theorem count (env : String → Nat) (legal : env "rv_maint_decode" < 9) : rounds.eval env = 3 := by
  change 3 - (3 - (27 - env "rv_maint_decode" * 3)) = 3
  omega

theorem decoder_kind : decoder.kind = .decodeSyndrome rounds := by rfl

theorem decoder_reads : decoder.reads = [band] := by rfl

theorem lower_endpoint (env : String → Nat) :
    band.base.eval env = recordPrefix env + (1 - rounds.eval env * 728) + 39420 := by rfl

theorem upper_endpoint (env : String → Nat) :
    band.hi.eval env = recordPrefix env + rounds.eval env * 728 + 39419 := by rfl

/-- Each atomic decode covers precisely the three rounds' 2,184 records. -/
theorem decoder_width (env : String → Nat) (legal : env "rv_maint_decode" < 9) :
    bandBits env decoder.reads = 2184 := by
  rw [decoder_reads]
  simp only [bandBits, List.foldl_cons, List.foldl_nil, Nat.zero_add,
    RecordBand.lenOf, lower_endpoint, upper_endpoint]
  rw [count env legal]
  omega

theorem decoder_start (env : String → Nat) (legal : env "rv_maint_decode" < 9) :
    decoder.startAt.toNs env = 10881840 := by
  change (3 - (3 - (27 - env "rv_maint_decode" * 3))) * 353800 + 9820440 = _
  have size := count env legal
  change 3 - (3 - (27 - env "rv_maint_decode" * 3)) = 3 at size
  rw [size]

theorem decoder_rate (env : String → Nat) (legal : env "rv_maint_decode" < 9) :
    MachineContract.weight Input.timing env .classical decoder = 182 := by
  have writes : decoder.writes = [] := rfl
  have latency : Input.timing.decoderLatencyNs = 12000 := rfl
  simp only [MachineContract.weight, decoder_kind, writes, opHoldNsAt, opHoldNs, latency]
  rw [decoder_width env legal]
  norm_num [MachineContract.ratePerUs, bandBits]

theorem call_shape : ∃ args, callSite = .call "surfaceRound" args ⟨.lit 9820440, .ns⟩ ∧
    args.length = 3 := by exact ⟨_, rfl, rfl⟩

#verify_clean loop_structure
#verify_clean count
#verify_clean decoder_kind
#verify_clean decoder_width
#verify_clean decoder_start
#verify_clean decoder_rate
#verify_clean call_shape
end FormalRV.Examples.GE2021Readout.MaintenanceSource
