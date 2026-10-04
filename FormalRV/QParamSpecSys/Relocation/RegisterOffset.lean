import FormalRV.QParamSpecSys.SSA.CompositionalSSA
import FormalRV.QParamSpecSys.Composition.ClockTranslation

/-! Uniform relocation of arbitrary physical instruction lists into caller register frames.
Each quantum and classical namespace has its own offset. Inclusive ranges, implicit allocation
counts, empty/reversed ranges, record bands and Pauli site annotations are preserved. The
existing identity-transport rules supply execution and SSA preservation; no new interpreter
is introduced and no per-instruction image proof is required from a caller. -/
namespace FormalRV.QParamSpecSys.RegisterOffset
open FormalRV.System.SysProg FormalRV.QEC.Parametric IdentityTransport
set_option autoImplicit false
set_option maxHeartbeats 2400000

def frameRenaming (quantum : Reg → Nat) (classical : CReg → Nat) : Renaming :=
  .ofIndices (fun reg i ↦ i + quantum reg) (fun reg i ↦ i + classical reg)
    (fun _ _ _ equal ↦ Nat.add_right_cancel equal)
    (fun _ _ _ equal ↦ Nat.add_right_cancel equal)

def site (env : String → Nat) (offset : Reg → Nat) (value : Site) : Site :=
  { value with
      idx := .lit (value.idx.eval env + offset value.reg)
      hi := value.hi.map (fun hi ↦ .lit (hi.eval env + offset value.reg)) }

def band (env : String → Nat) (offset : CReg → Nat) (value : RecordBand) : RecordBand :=
  { value with
      base := .lit (value.base.eval env + offset value.reg)
      hi := .lit (value.hi.eval env + offset value.reg) }

def operation (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (op : SysOp) : SysOp :=
  { op with
      qubits := op.qubits.map (site env quantum)
      work := op.work.map (site env quantum)
      reads := op.reads.map (band env classical)
      writes := op.writes.map (band env classical)
      consumes := op.consumes.map (site env quantum) }

theorem width (lo hi delta : Nat) : hi + delta + 1 - (lo + delta) = hi + 1 - lo := by omega

theorem site_keys (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (fallback : Nat) (value : Site) :
    Lifetimes.siteKeys env fallback (site env quantum value) =
      (Lifetimes.siteKeys env fallback value).map (frameRenaming quantum classical).qubit := by
  cases endpoint : value.hi <;>
    simp [Lifetimes.siteKeys, siteKeysAt, site, endpoint, nexpr_eval,
      frameRenaming, Renaming.ofIndices, List.map_map, Function.comp_def,
      Nat.add_comm, Nat.add_left_comm, Nat.add_sub_add_left]

theorem keys (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (fallback : Nat) (values : List Site) :
    Lifetimes.keysOf env fallback (values.map (site env quantum)) =
      (Lifetimes.keysOf env fallback values).map (frameRenaming quantum classical).qubit := by
  simp only [Lifetimes.keysOf, List.flatMap_map, site_keys env quantum classical,
    List.map_flatMap]

theorem sites_valid (env : String → Nat) (quantum : Reg → Nat) (fallback : Nat)
    (values : List Site) :
    Lifetimes.validSites env fallback (values.map (site env quantum)) =
      Lifetimes.validSites env fallback values := by
  simp only [Lifetimes.validSites, List.all_map, Function.comp_def,
    site_keys env quantum (fun _ ↦ 0), List.isEmpty_map]

theorem band_keys (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (value : RecordBand) :
    Protocol.bandKeys env (band env classical value) =
      (Protocol.bandKeys env value).map (frameRenaming quantum classical).classical := by
  simp [Protocol.bandKeys, RecordBand.lenOf, band, nexpr_eval,
    frameRenaming, Renaming.ofIndices, List.map_map, Function.comp_def,
    Nat.add_comm, Nat.add_left_comm, Nat.add_sub_add_left]

theorem record_keys (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (values : List RecordBand) :
    Protocol.recordKeys env (values.map (band env classical)) =
      (Protocol.recordKeys env values).map (frameRenaming quantum classical).classical := by
  simp only [Protocol.recordKeys, List.flatMap_map, band_keys env quantum classical,
    List.map_flatMap]

theorem bands_valid (env : String → Nat) (classical : CReg → Nat)
    (values : List RecordBand) :
    Protocol.bandsValid env (values.map (band env classical)) =
      Protocol.bandsValid env values := by
  simp only [Protocol.bandsValid, List.all_map, Function.comp_def,
    band_keys env (fun _ ↦ 0) classical, record_keys env (fun _ ↦ 0) classical,
    List.isEmpty_map, List.nodup_map_iff (frameRenaming (fun _ ↦ 0) classical).classical_injective]

theorem shape (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (op : SysOp) :
    Lifetimes.shapeOK env (operation env quantum classical op) = Lifetimes.shapeOK env op := by
  cases kind : op.kind <;>
    simp only [Lifetimes.shapeOK, operation, kind, sites_valid, keys env quantum classical,
      Lifetimes.workspaceKeys, IdentityTransport.unique, List.length_map, List.isEmpty_map]

theorem image (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (op : SysOp) :
    OpImage (frameRenaming quantum classical) env env op (operation env quantum classical op) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · exact keys env quantum classical 1 op.qubits
  · cases kind : op.kind <;>
      simp [Lifetimes.allocationKeys, operation, kind, keys env quantum classical]
  · cases kind : op.kind <;>
      simp [Lifetimes.releasedKeys, operation, kind, keys env quantum classical]
  · exact keys env quantum classical 1 op.work
  · exact shape env quantum classical op
  · exact sites_valid env quantum 1 op.qubits
  · exact record_keys env quantum classical op.reads
  · exact record_keys env quantum classical op.writes
  · exact bands_valid env classical op.reads
  · exact bands_valid env classical op.writes

theorem images (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (ops : List SysOp) :
    List.Forall₂ (OpImage (frameRenaming quantum classical) env env) ops
      (ops.map (operation env quantum classical)) := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih => exact .cons (image env quantum classical op) ih

theorem ssa {env : String → Nat} {ops : List SysOp}
    (quantum : Reg → Nat) (classical : CReg → Nat)
    (accepted : WholeTraceSSA.check env ops = true) :
    WholeTraceSSA.check env (ops.map (operation env quantum classical)) = true :=
  WholeTraceSSA.transported_checked (images env quantum classical ops) accepted

#verify_clean width
#verify_clean site_keys
#verify_clean keys
#verify_clean sites_valid
#verify_clean band_keys
#verify_clean record_keys
#verify_clean bands_valid
#verify_clean shape
#verify_clean image
#verify_clean images
#verify_clean ssa
end FormalRV.QParamSpecSys.RegisterOffset
