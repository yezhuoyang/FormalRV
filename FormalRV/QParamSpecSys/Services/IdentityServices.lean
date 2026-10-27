import FormalRV.QParamSpecSys.Composition.IdentityTransport
import FormalRV.QParamSpecSys.Services.ResourceTransportServices
import FormalRV.QParamSpecSys.Services.GadgetServices
import FormalRV.QParamSpecSys.Core.BoundsProofs

/-!
# Service axes under identity transport

This module proves that injective relocation preserves the six service axes, including factory traffic:
`OpImage.weight`, `factory_contract`, `service_load`, `service_peak` and `service_check`, with `group`
transporting a certified group. The reservation belongs to the same machine and interval, so it is
reused without replaying checks.
-/
namespace FormalRV.QParamSpecSys.IdentityTransport
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem record_count (env : String → Nat) (bands : List RecordBand) :
    (Protocol.recordKeys env bands).length = bandBits env bands := by
  simp [Protocol.recordKeys, Protocol.bandKeys, bandBits, BoundsProofs.foldl_add_eq_sum]

theorem site_count (env : String → Nat) (sites : List Site) :
    (Lifetimes.keysOf env 1 sites).length = (sites.map (siteWidth env)).sum := by
  induction sites with
  | nil => rfl
  | cons site rest ih =>
    cases last : site.hi <;>
      simp_all [Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, siteWidth, Nat.add_comm]

variable {ρ : Renaming} {fromEnv toEnv : String → Nat} {source target : SysOp}

theorem OpImage.weight (h : OpImage ρ fromEnv toEnv source target) (timing : SysParams)
    (factories : List VerifiedResources.FactoryFootprint) (axis : Axis) :
    MachineContract.weight timing toEnv axis target (VerifiedResources.factoryDemand factories) =
      MachineContract.weight timing fromEnv axis source
        (VerifiedResources.factoryDemand factories) :=
  ResourceTransport.OpImage.weight h.resource timing factories axis

variable (ρ : Renaming) (timing : SysParams) (factories : List VerifiedResources.FactoryFootprint)

theorem factory_contract (h : OpImage ρ fromEnv toEnv source target) :
    VerifiedResources.factoryFits timing toEnv factories target =
      VerifiedResources.factoryFits timing fromEnv factories source :=
  ResourceTransport.factory_contract ρ.resource timing factories h.resource

theorem service_load {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (axis : Axis) (time : Nat) :
    Laws.loadAt (weight timing toEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing toEnv targets) time =
    Laws.loadAt (weight timing fromEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing fromEnv sources) time :=
  ResourceTransport.service_load ρ.resource timing factories (resource_images images) axis time

theorem service_peak {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (axis : Axis) :
    Laws.peakSpec (weight timing toEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing toEnv targets) =
    Laws.peakSpec (weight timing fromEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing fromEnv sources) :=
  ResourceTransport.service_peak ρ.resource timing factories (resource_images images) axis

theorem service_check {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (item : Reservation) :
    GadgetServices.check timing toEnv (VerifiedResources.factoryDemand factories) item targets =
      GadgetServices.check timing fromEnv (VerifiedResources.factoryDemand factories)
        item sources :=
  ResourceTransport.service_check ρ.resource timing factories (resource_images images) item

/-- Only local instruction equations are checked at the new call site; the group proof is reused. -/
def group (item : CertifiedGroup timing fromEnv (VerifiedResources.factoryDemand factories))
    (targets : List SysOp) (images : List.Forall₂ (OpImage ρ fromEnv toEnv) item.ops targets) :
    CertifiedGroup timing toEnv (VerifiedResources.factoryDemand factories) :=
  ⟨item.reservation, targets, by
    rw [service_check ρ timing factories images]; exact item.accepted⟩

#verify_clean OpImage.weight
#verify_clean factory_contract
#verify_clean service_load
#verify_clean service_peak
#verify_clean service_check
#verify_clean group
end FormalRV.QParamSpecSys.IdentityTransport
