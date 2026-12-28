import FormalRV.QParamSpecSys.Composition.ResourceTransport
import FormalRV.QParamSpecSys.Services.GadgetServices
import FormalRV.QParamSpecSys.Core.BoundsProofs

/-!
# Service axes under physical-resource relocation

This module proves that physical-resource relocation preserves the six service axes, including factory
traffic: `OpImage.weight`, `factory_contract`, `service_load`, `service_peak` and `service_check`, with
`group` transporting a certified group. The reservation belongs to the same machine and interval, so it
is reused without replaying checks.
-/
namespace FormalRV.QParamSpecSys.ResourceTransport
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
        (VerifiedResources.factoryDemand factories) := by
  have readCount := congrArg List.length h.reads
  have writeCount := congrArg List.length h.writes
  have siteCount := congrArg List.length h.qubits
  have workCount := congrArg List.length h.work
  simp only [List.length_map, record_count] at readCount writeCount
  simp only [List.length_map, site_count] at siteCount
  simp only [Lifetimes.workspaceKeys, List.length_map, site_count] at workCount
  have values := h.payloads
  unfold MachineContract.weight
  rw [h.hold timing]
  cases axis <;> cases kind : source.kind <;>
    simp_all [h.kind, wGate, wMagicAt, wMagic, wDecodeAt, preparedQubits,
      VerifiedResources.factoryDemand, Materialize.kindExprs]

variable (ρ : Renaming) (timing : SysParams) (factories : List VerifiedResources.FactoryFootprint)

theorem factory_contract (h : OpImage ρ fromEnv toEnv source target) :
    VerifiedResources.factoryFits timing toEnv factories target =
      VerifiedResources.factoryFits timing fromEnv factories source := by
  unfold VerifiedResources.factoryFits
  rw [h.kind]
  cases kind : source.kind <;> simp only
  rename_i species
  cases found : VerifiedResources.factoryFor factories species with
  | none => rfl
  | some contract =>
    have hold := h.hold timing
    rw [h.kind] at hold
    simp only [found, h.qubits, h.work, List.length_map]
    simpa only [kind] using! congrArg (fun duration ↦
      (0 < contract.outputQubits && 0 < contract.workspaceQubits &&
        0 < contract.minimumLatencyNs && contract.minimumLatencyNs ≤ duration &&
        (Lifetimes.keysOf fromEnv 1 source.qubits).length == contract.outputQubits &&
        contract.workspaceQubits ≤ (Lifetimes.workspaceKeys fromEnv source).length)) hold

theorem service_load {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (axis : Axis) (time : Nat) :
    Laws.loadAt (weight timing toEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing toEnv targets) time =
    Laws.loadAt (weight timing fromEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing fromEnv sources) time := by
  induction images with
  | nil => rfl
  | cons h tail ih =>
    simp only [traceWindows, List.map_cons, Laws.loadAt, List.filter_cons]
    simp only [h.start, h.hold timing, Laws.covers]
    split
    · simp_all [Laws.loadAt, traceWindows, h.weight timing factories axis]
    · rename_i hc
      simp only [hc]
      simp_all [Laws.loadAt, traceWindows]

theorem service_peak {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (axis : Axis) :
    Laws.peakSpec (weight timing toEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing toEnv targets) =
    Laws.peakSpec (weight timing fromEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing fromEnv sources) := by
  have starts : targets.map (fun op ↦ op.startAt.toNs toEnv) =
      sources.map (fun op ↦ op.startAt.toNs fromEnv) := by
    induction images with
    | nil => rfl
    | cons h tail ih => simp only [List.map_cons, h.start, ih]
  unfold Laws.peakSpec
  congr 1
  simp only [traceWindows, List.map_map, Function.comp_def]
  have loads := service_load ρ timing factories images axis
  change targets.map (fun op ↦ Laws.loadAt _ (traceWindows timing toEnv targets)
      (op.startAt.toNs toEnv)) = _
  simp_rw [loads]
  simpa only [List.map_map, Function.comp_def] using!
    congrArg (List.map (Laws.loadAt
      (weight timing fromEnv axis (extra := VerifiedResources.factoryDemand factories))
      (traceWindows timing fromEnv sources))) starts

theorem service_check {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) (item : Reservation) :
    GadgetServices.check timing toEnv (VerifiedResources.factoryDemand factories) item targets =
      GadgetServices.check timing fromEnv (VerifiedResources.factoryDemand factories)
        item sources := by
  have windows :
      (traceWindows timing toEnv targets).all (fun window ↦ decide
        (item.startNs ≤ window.1 ∧ window.2.1 ≤ item.finishNs)) =
      (traceWindows timing fromEnv sources).all (fun window ↦ decide
        (item.startNs ≤ window.1 ∧ window.2.1 ≤ item.finishNs)) := by
    induction images with
    | nil => rfl
    | cons h tail ih =>
      simpa only [traceWindows, List.map_cons, List.all_cons, h.start, h.hold timing] using!
        congrArg (fun rest ↦ _ && rest) ih
  simp only [GadgetServices.check, windows, service_peak ρ timing factories images]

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
end FormalRV.QParamSpecSys.ResourceTransport
