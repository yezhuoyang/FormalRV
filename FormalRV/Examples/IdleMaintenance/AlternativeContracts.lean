import FormalRV.QParamSpecSys.Services.AlternativeServices
import FormalRV.QParamSpecSys.CallMemory.CallMemory
import FormalRV.Examples.IdleMaintenance.AtomicDecodeOptimal

/-! Two actual compiler schedules implement one opaque service interface. The alternative
rule is independent of how a choice is computed; selector computation is not certified here. -/
namespace FormalRV.Examples.IdleMaintenance.AlternativeContracts
open FormalRV.QParamSpecSys FormalRV.System.SysProg GadgetServices AlternativeServices

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def timing := AtomicDecode.timing
def env := AtomicDecode.program.env
def extra : MachineContract.Axis → SysOp → Nat := fun _ _ ↦ 0

def profile : Profile := ⟨0, 0, 1, 2, 0, 0⟩
def envelope : Reservation := ⟨0, 6000, profile⟩

def slow : CertifiedGroup timing env extra :=
  ⟨envelope, AtomicDecode.ops, by decide +kernel⟩

def fast : CertifiedGroup timing env extra :=
  ⟨⟨0, 4000, profile⟩, AtomicDecodeOptimal.ops, by decide +kernel⟩

def family : Family Bool timing env extra :=
  binary slow fast 0 6000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem body_counts : (family.select false).ops.length = 5 ∧
    (family.select true).ops.length = 5 := by decide +kernel

theorem all_choices_admitted (chosen : Bool) :
    GadgetServices.check timing env extra envelope (family.select chosen).ops = true :=
  (family.select chosen).accepted

theorem all_choices_machine (chosen : Bool) :
    MachineContract.check timing env AtomicDecode.supply 4 (family.select chosen).ops extra =
      true := by
  apply machine_all_choices (fun (_ : Unit) ↦ family) [()] (fun _ ↦ false)
    (fun _ ↦ chosen) AtomicDecode.supply (by decide +kernel)
    (family.select chosen).ops
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, selected_ops]
        exact List.Perm.refl _) 4 (by decide +kernel)
  cases chosen <;> decide +kernel

theorem unused_tail_remains_reserved :
    (family.select true).reservation.load .classical 5000 = 2 ∧
    Laws.loadAt (MachineContract.weight timing env .classical (extra := extra))
      (MachineContract.traceWindows timing env (family.select true).ops) 5000 = 0 := by
  decide +kernel

theorem alternative_not_sum :
    (join slow.reservation.profile fast.reservation.profile).capacity .classical = 2 ∧
    load [family.select false, family.select true] .classical 1000 = 4 := by decide +kernel

def doubled : MachineContract.Supply :=
  { AtomicDecode.supply with decoders := 2, classicalBitsPerUs := 4 }

theorem concurrent_choices_need_summed_supply :
    ReservationAdmission.fits [family.select false, family.select true]
      (MachineContract.capacity AtomicDecode.supply) = false ∧
    ReservationAdmission.fits [family.select false, family.select true]
      (MachineContract.capacity doubled) = true := by decide +kernel

/-- Service admission is insufficient: both calls reserve the same borrowed data for 6000 ns. -/
def frame : CallMemory.Summary :=
  ⟨0, 6000, VerifiedResources.dataInputs 4, [], 0, []⟩

theorem overlapping_data_refused :
    (CallMemory.run timing env (CallMemory.events env [.call frame, .call frame])
      (CallMemory.initial (VerifiedResources.dataInputs 4))).isNone = true := by decide +kernel

theorem both_implementations_same_quantum
    (calls : SystemInstrument.Calls (Matrix (Fin 16) (Fin 16) ℂ))
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 16) (Fin 16) ℂ))
    (chosen : Bool) :
    SystemInstrument.run (FormalRV.Compile.SystemPhysicalInstrument.leaf AtomicDecode.arena)
        calls env 0 (Materialize.asProgram (family.select chosen).ops) state =
      SystemInstrument.run (FormalRV.Compile.SystemPhysicalInstrument.leaf AtomicDecode.arena)
        calls env 0 (Materialize.asProgram AtomicDecode.raw) state := by
  cases chosen <;> rfl

#verify_clean slow
#verify_clean fast
#verify_clean family
#verify_clean body_counts
#verify_clean all_choices_admitted
#verify_clean all_choices_machine
#verify_clean unused_tail_remains_reserved
#verify_clean alternative_not_sum
#verify_clean concurrent_choices_need_summed_supply
#verify_clean overlapping_data_refused
#verify_clean both_implementations_same_quantum

end FormalRV.Examples.IdleMaintenance.AlternativeContracts
