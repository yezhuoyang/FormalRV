import FormalRV.QParamSpecSys.Materialize.QuantumRegisterMap
import FormalRV.QParamSpecSys.Relocation.RegisterOffset
import FormalRV.QParamSpecSys.Composition.ResourceTransport

/-! Local address equations justify register merging without weakening global ownership.
The supplied injective map must agree on every expanded operand, including implicit request
counts and factory workspace. No lifetime, protocol, scheduling or SSA computation is repeated. -/
namespace FormalRV.QParamSpecSys.QuantumRegisterImages
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false
set_option maxHeartbeats 1200000

def key (mapping : Reg → Reg) (delta : Reg → Nat) (value : Lifetimes.Key) : Lifetimes.Key :=
  (mapping value.1, value.2 + delta value.1)

def operation (env : String → Nat) (mapping : Reg → Reg) (delta : Reg → Nat)
    (classical : CReg → Nat) (op : SysOp) : SysOp :=
  QuantumRegisterMap.operation mapping (RegisterOffset.operation env delta classical op)

def count (env : String → Nat) (op : SysOp) : Nat :=
  match op.kind with
  | .requestAncilla n | .releaseAncilla n => n.eval env
  | _ => 1

def footprint (env : String → Nat) (op : SysOp) : List Lifetimes.Key :=
  Lifetimes.keysOf env 1 op.qubits ++ Lifetimes.keysOf env (count env op) op.qubits ++
    Lifetimes.workspaceKeys env op

theorem site_keys (env : String → Nat) (mapping : Reg → Reg) (delta : Reg → Nat)
    (fallback : Nat) (value : Site) :
    Lifetimes.siteKeys env fallback
      (QuantumRegisterMap.site mapping (RegisterOffset.site env delta value)) =
      (Lifetimes.siteKeys env fallback value).map (key mapping delta) := by
  cases endpoint : value.hi <;>
    simp [Lifetimes.siteKeys, siteKeysAt, QuantumRegisterMap.site, RegisterOffset.site,
      endpoint, nexpr_eval, key, List.map_map, Function.comp_def,
      Nat.add_comm, Nat.add_left_comm, Nat.add_sub_add_left]

theorem keys (env : String → Nat) (mapping : Reg → Reg) (delta : Reg → Nat)
    (fallback : Nat) (values : List Site) :
    Lifetimes.keysOf env fallback
      ((values.map (RegisterOffset.site env delta)).map (QuantumRegisterMap.site mapping)) =
      (Lifetimes.keysOf env fallback values).map (key mapping delta) := by
  simp only [Lifetimes.keysOf, List.flatMap_map, Function.comp_def,
    site_keys, List.map_flatMap]

theorem sites_valid (env : String → Nat) (mapping : Reg → Reg) (delta : Reg → Nat)
    (fallback : Nat) (values : List Site) :
    Lifetimes.validSites env fallback
      ((values.map (RegisterOffset.site env delta)).map (QuantumRegisterMap.site mapping)) =
      Lifetimes.validSites env fallback values := by
  simp only [Lifetimes.validSites, List.all_map, Function.comp_def, site_keys, List.isEmpty_map]

theorem image (env : String → Nat) (mapping : Reg → Reg) (delta : Reg → Nat)
    (classical : CReg → Nat) (ρ : ResourceTransport.Renaming) (op : SysOp)
    (quantum : ∀ value ∈ footprint env op, key mapping delta value = ρ.qubit value)
    (records : ∀ value, (value.1, value.2 + classical value.1) = ρ.classical value) :
    ResourceTransport.OpImage ρ env env op (operation env mapping delta classical op) := by
  have q1 : Lifetimes.keysOf env 1
      (operation env mapping delta classical op).qubits =
      (Lifetimes.keysOf env 1 op.qubits).map ρ.qubit := by
    rw [operation, QuantumRegisterMap.operation, RegisterOffset.operation, keys]
    apply List.map_congr_left
    intro value member
    exact quantum value (List.mem_append_left _ (List.mem_append_left _ member))
  have qc : Lifetimes.keysOf env (count env op)
      (operation env mapping delta classical op).qubits =
      (Lifetimes.keysOf env (count env op) op.qubits).map ρ.qubit := by
    rw [operation, QuantumRegisterMap.operation, RegisterOffset.operation, keys]
    apply List.map_congr_left
    intro value member
    exact quantum value (List.mem_append_left _ (List.mem_append_right _ member))
  have workspace : Lifetimes.workspaceKeys env (operation env mapping delta classical op) =
      (Lifetimes.workspaceKeys env op).map ρ.qubit := by
    unfold Lifetimes.workspaceKeys
    rw [operation, QuantumRegisterMap.operation, RegisterOffset.operation, keys]
    apply List.map_congr_left
    intro value member
    exact quantum value (List.mem_append_right _ member)
  have recordMap : (RegisterOffset.frameRenaming delta classical).classical = ρ.classical := by
    funext value
    exact records value
  refine ⟨rfl, rfl, rfl, rfl, q1, ?_, ?_, workspace, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases kind : op.kind <;> simp only [Lifetimes.allocationKeys, operation,
      QuantumRegisterMap.operation, RegisterOffset.operation, kind, List.map_nil]
    simpa only [count, kind, operation, QuantumRegisterMap.operation, RegisterOffset.operation]
      using qc
  · cases kind : op.kind <;> simp only [Lifetimes.releasedKeys, operation,
      QuantumRegisterMap.operation, RegisterOffset.operation, kind, List.map_nil]
    simpa only [count, kind, operation, QuantumRegisterMap.operation, RegisterOffset.operation]
      using qc
  · have valid (n : Nat) : Lifetimes.validSites env n
        (operation env mapping delta classical op).qubits = Lifetimes.validSites env n op.qubits :=
      sites_valid env mapping delta n op.qubits
    have validWork : Lifetimes.validSites env 1
        (operation env mapping delta classical op).work = Lifetimes.validSites env 1 op.work :=
      sites_valid env mapping delta 1 op.work
    have empty : (operation env mapping delta classical op).work.isEmpty = op.work.isEmpty := by
      simp only [operation, QuantumRegisterMap.operation, RegisterOffset.operation, List.isEmpty_map]
    have kindSame : (operation env mapping delta classical op).kind = op.kind := rfl
    cases kind : op.kind <;>
      simp only [count, kind] at qc <;>
      simp only [Lifetimes.shapeOK, kindSame, kind, qc, q1, workspace, valid, validWork, empty,
        ResourceTransport.unique, List.length_map]
  · exact sites_valid env mapping delta 1 op.qubits
  · simpa only [recordMap] using RegisterOffset.record_keys env delta classical op.reads
  · simpa only [recordMap] using RegisterOffset.record_keys env delta classical op.writes
  · exact RegisterOffset.bands_valid env classical op.reads
  · exact RegisterOffset.bands_valid env classical op.writes

#verify_clean site_keys
#verify_clean keys
#verify_clean sites_valid
#verify_clean image
end FormalRV.QParamSpecSys.QuantumRegisterImages
