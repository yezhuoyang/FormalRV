import FormalRV.QParamSpecSys.Normalization.NormalizedResourceCertificate
import FormalRV.QParamSpecSys.Composition.ClockTranslation

/-! Static instruction and factory obligations compose without evaluating a caller's trace.
Timing, memory, protocol and service capacity remain separate canonical obligations. -/
namespace FormalRV.QParamSpecSys.StaticResourceContract
open FormalRV.System.SysProg
set_option autoImplicit false

def Valid (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (ops : List SysOp) : Prop :=
  ops.all (VerifiedResources.supported env) = true ∧
    ops.all (VerifiedResources.factoryFits timing env factories) = true

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint} {a b : List SysOp}

theorem append (first : Valid timing env factories a) (second : Valid timing env factories b) :
    Valid timing env factories (a ++ b) := by
  simp only [Valid, List.all_append, Bool.and_eq_true]
  exact ⟨⟨first.1, second.1⟩, ⟨first.2, second.2⟩⟩

theorem shift (saved : Valid timing env factories a) (epoch : Nat) :
    Valid timing env factories (a.map (ClockTranslation.operation env epoch)) := by
  have supported (op : SysOp) : VerifiedResources.supported env
      (ClockTranslation.operation env epoch op) = VerifiedResources.supported env op := rfl
  have factory (op : SysOp) : VerifiedResources.factoryFits timing env factories
      (ClockTranslation.operation env epoch op) =
        VerifiedResources.factoryFits timing env factories op := rfl
  simpa only [Valid, List.all_map, Function.comp_def, supported, factory] using saved

theorem relocate (saved : Valid timing env factories a)
    (quantum : Reg → Nat) (classical : CReg → Nat) :
    Valid timing env factories (a.map (RegisterOffset.operation env quantum classical)) := by
  simpa only [Valid, List.all_map, Function.comp_def, RegisterOffsetAdmission.supported,
    RegisterOffsetAdmission.factory] using saved

theorem normalized {source target : List SysOp}
    (coordinates : NormalizedResourceCertificate.operations env source = target)
    (saved : Valid timing env factories target) : Valid timing env factories source := by
  simpa only [Valid, NormalizedResourceCertificate.supported env source,
    NormalizedResourceCertificate.factories timing env factories source, coordinates] using saved

theorem iterations (body : Nat → List SysOp) (n : Nat)
    (localContract : ∀ i, i < n → Valid timing env factories (body i)) :
    Valid timing env factories ((List.range n).flatMap body) := by
  constructor <;> apply List.all_eq_true.mpr <;> intro op member
  all_goals obtain ⟨i, index, inside⟩ := List.mem_flatMap.mp member
  · exact List.all_eq_true.mp (localContract i (List.mem_range.mp index)).1 op inside
  · exact List.all_eq_true.mp (localContract i (List.mem_range.mp index)).2 op inside

#verify_clean append
#verify_clean shift
#verify_clean relocate
#verify_clean normalized
#verify_clean iterations
end FormalRV.QParamSpecSys.StaticResourceContract
