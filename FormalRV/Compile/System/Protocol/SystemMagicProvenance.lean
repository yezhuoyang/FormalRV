import FormalRV.Compile.System.Protocol.SystemMagicPreparation
import FormalRV.QParamSpecSys.Certificate.MagicUse

/-!
Connect a scoped QEC preparation witness to the exact indexed token minted by MagicUse.
The token does not infer an encoding from physical width: that association is supplied by the
same source-bound preparation witness. This proves request provenance, not availability at an
arbitrary later point, injection correctness, or the factory's encoded output state.
-/

namespace FormalRV.Compile.SystemMagicProvenance

open FormalRV.QParamQEC.Syntax FormalRV.System.SysProg
open FormalRV.QParamSpecSys FormalRV.Compile.SystemMagicPreparation

def species : MagicKind → MagicUse.Species
  | .tState => .t
  | .cczState => .ccz
  | .autoCczState => .autoCcz

theorem species_tag (kind : MagicKind) : (species kind).tag = stateCode kind := by
  cases kind <;> rfl

variable {code : CodeBlock} {qecEnv : TranslationValidation.Environment}
variable {sysEnv : String → Nat} {source : Prog} {ops : List SysOp}
variable {sourceStart operationStart : Nat}

def token (timing : SysParams)
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    MagicUse.Token :=
  ⟨operationStart + 1, species w.species, w.port, MagicUse.opEnd timing sysEnv w.delivery⟩

/-- The token has the actual indexed request, species, full port and machine completion time. -/
theorem token_origin (timing : SysParams)
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    MagicUse.origin timing sysEnv ops (token timing w) = true := by
  have nonempty := port_nonempty w
  simp [MagicUse.origin, token, (indexed_operations w).2, species_tag, w.deliveryKind,
    w.deliveryPort, Lifetimes.unique, w.distinctPort, nonempty]

/-- The existing transition mints exactly this one joint token, including a joint CCZ port. -/
theorem mint_token (timing : SysParams)
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    MagicUse.mint timing sysEnv (operationStart + 1) w.delivery = some [token timing w] := by
  have nonempty := port_nonempty w
  cases kind : w.species <;>
    simp [MagicUse.mint, w.deliveryKind, kind, stateCode, MagicUse.speciesOf,
      w.deliveryPort, Lifetimes.unique, w.distinctPort, nonempty, token, species]

/-- An existing same-trace resource certificate supplies the actual producer's factory check. -/
theorem factory_checked (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (dataWidth : Nat) (program : SysProg)
    (certificate : VerifiedResources.Certificate timing sysEnv supply factories dataWidth program)
    (w : QecPreparationWitness code qecEnv sysEnv source certificate.ops
      sourceStart operationStart) :
    VerifiedResources.factoryFits timing sysEnv factories w.delivery = true := by
  apply List.all_eq_true.mp certificate.factoryContracts w.delivery
  exact List.mem_of_getElem? (indexed_operations w).2

#verify_clean species_tag
#verify_clean token_origin
#verify_clean mint_token
#verify_clean factory_checked

end FormalRV.Compile.SystemMagicProvenance
