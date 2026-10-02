import FormalRV.Examples.GE2021Readout.CallerMaintenanceGeometry

/-! The actual five final instructions, with all caller record and ancilla addresses.
Only this fixed suffix is evaluated; no extraction gadget or repetition is expanded. -/
namespace FormalRV.Examples.GE2021Readout.CallerFinalizationGeometry
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
open CallerMaintenanceGeometry
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def output (i : Nat) := syndrome i 3
def endAt (i : Nat) := finish i+127075
def decoder (i : Nat) : SysOp :=
  { SurgeryLeaf.op (.decodeSyndromeInput (.lit 27) (.lit 102375)) (finish i) [] with
    reads := [⟨.lit (59130+19656*i), .lit (59130+19656*i+19655), .syndrome⟩] }
def surgery (i : Nat) : SysOp :=
  { SurgeryLeaf.op (.decodeSyndrome (.lit 27)) (finish i+114375) [] with
    reads := [⟨.lit (54*i), .lit (54*i+53), .c⟩] }
def measurement (i : Nat) : SysOp :=
  { SurgeryLeaf.op (.measure 1) (finish i+126375) [SurgeryLeaf.anc (78679*i)] with
    writes := [⟨.lit (output i), .lit (output i), .c⟩] }
def releaseMany (i : Nat) : SysOp := SurgeryLeaf.op (.releaseAncilla (.lit 54)) (endAt i)
  [⟨.anc, .lit (78679*i+1), some (.lit (78679*i+54)), none⟩]
def releaseOne (i : Nat) : SysOp := SurgeryLeaf.op (.releaseAncilla (.lit 1)) (endAt i)
  [SurgeryLeaf.anc (78679*i)]
def physical (i : Nat) := [decoder i, surgery i, measurement i, releaseMany i, releaseOne i]

theorem normalized (i : Nat) (legal : i < 3) :
    NormalizedExecution.operations program.env
      (CallerFinalization.operations Input.program.witness (ReadoutServices.locals i)
        (ReadoutServices.epoch i)) = physical i := by
  interval_cases i <;> decide +kernel

theorem completion (i : Nat) (legal : i < 3) :
    TextResourceAudit.completionNs Input.timing program.env (physical i) = endAt i := by
  interval_cases i <;> decide +kernel

theorem read_widths (i : Nat) :
    bandBits program.env (decoder i).reads = 19656 ∧
      bandBits program.env (surgery i).reads = 54 := by
  simp [decoder, surgery, bandBits, RecordBand.lenOf, nexpr_eval]
  omega

theorem returned_count (i : Nat) :
    (Lifetimes.keysOf program.env 54 (releaseMany i).qubits).length +
      (Lifetimes.keysOf program.env 1 (releaseOne i).qubits).length = 55 := by
  simp [releaseMany, releaseOne, SurgeryLeaf.op, SurgeryLeaf.anc, Lifetimes.keysOf,
    Lifetimes.siteKeys, siteKeysAt, nexpr_eval]

#verify_clean normalized
#verify_clean completion
#verify_clean read_widths
#verify_clean returned_count
end FormalRV.Examples.GE2021Readout.CallerFinalizationGeometry
