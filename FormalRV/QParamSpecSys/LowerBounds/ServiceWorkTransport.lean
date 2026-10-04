import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkReuse
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.Services.ClockServices

/-! Compositional work accounting for renamed, retimed and repeated gadget bodies. The work
is exactly the canonical machine-service area, retaining all six axes and factory traffic. -/
namespace FormalRV.QParamSpecSys.ServiceWorkTransport
open FormalRV.System.SysProg ProgramResourceBounds
set_option autoImplicit false

theorem image {timing : SysParams} {fromEnv toEnv : String → Nat}
    {factories : List VerifiedResources.FactoryFootprint} {sources targets : List SysOp}
    {ren : IdentityTransport.Renaming}
    (images : List.Forall₂ (IdentityTransport.OpImage ren fromEnv toEnv) sources targets)
    (axis : MachineContract.Axis) :
    work timing toEnv factories axis targets = work timing fromEnv factories axis sources := by
  induction images with
  | nil => rfl
  | cons h tail ih =>
    simp only [work, List.map_cons, List.sum_cons] at ih ⊢
    rw [h.weight timing factories axis, h.hold timing, ih]

theorem shift (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis)
    (ops : List SysOp) (epoch : Nat) :
    work timing env factories axis (ops.map (ClockTranslation.operation env epoch)) =
      work timing env factories axis ops := by
  unfold work
  rw [List.map_map]
  congr 1

theorem append (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis)
    (left right : List SysOp) :
    work timing env factories axis (left ++ right) =
      work timing env factories axis left + work timing env factories axis right := by
  simp only [work, List.map_append, List.sum_append]

theorem iterations {timing : SysParams} {env : String → Nat}
    {factories : List VerifiedResources.FactoryFootprint} {axis : MachineContract.Axis}
    (body : Nat → List SysOp) (amount n : Nat)
    (localWork : ∀ i, i < n → work timing env factories axis (body i) = amount) :
    work timing env factories axis ((List.range n).flatMap body) = amount * n := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, append, ih (fun i h ↦ localWork i (Nat.lt_succ_of_lt h)),
      localWork n (Nat.lt_succ_self n), Nat.mul_succ]

#verify_clean image
#verify_clean shift
#verify_clean append
#verify_clean iterations
end FormalRV.QParamSpecSys.ServiceWorkTransport
