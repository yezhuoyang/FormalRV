import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-!
# Uniform public register frames

This module shows that uniform public register frames reuse the canonical identity-transport contract.
A `Frame` relocates sites, bands and operations (`site`, `band`, `operation`, `names`); offsets may
depend on arbitrary scalar parameters, and empty inclusive ranges stay empty. `image`,
`memory_execution`, `protocol_execution` and `services` transport the existing memory, protocol and
service theorems to relocated instructions, with timing and all machine parameters arbitrary. This
theorem does not justify merging two internal record namespaces with different offsets into one public
register; that case requires an injective identity witness.
-/

namespace FormalRV.Compile.PublicFrame
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open IdentityTransport

structure Frame where
  qubit : Reg → IdxExpr
  classical : CReg → IdxExpr

def names (f : Frame) (env : String → Nat) : Renaming :=
  Renaming.ofIndices (fun r i ↦ (f.qubit r).eval env + i)
    (fun r i ↦ (f.classical r).eval env + i)
    (by intro r a b h; exact Nat.add_left_cancel h)
    (by intro r a b h; exact Nat.add_left_cancel h)

def site (f : Frame) (q : Site) : Site :=
  { q with idx := .add (f.qubit q.reg) q.idx
           hi := q.hi.map (.add (f.qubit q.reg)) }

def band (f : Frame) (b : RecordBand) : RecordBand :=
  { b with base := .add (f.classical b.reg) b.base
           hi := .add (f.classical b.reg) b.hi }

def operation (f : Frame) (o : SysOp) : SysOp :=
  { o with qubits := o.qubits.map (site f), work := o.work.map (site f)
           consumes := o.consumes.map (site f)
           reads := o.reads.map (band f), writes := o.writes.map (band f) }

theorem site_keys (f : Frame) (env : String → Nat) (fallback : Nat) (q : Site) :
    Lifetimes.siteKeys env fallback (site f q) =
      (Lifetimes.siteKeys env fallback q).map (names f env).qubit := by
  cases q with
  | mk reg idx hi pauli =>
    cases hi <;>
      simp only [Lifetimes.siteKeys, siteKeysAt, site, Option.map, nexpr_eval,
        List.map_map, names, Renaming.ofIndices, Function.comp_def]
    · congr 1
      funext i
      simp [Nat.add_assoc]
    · have width (a b c : Nat) : a + b + 1 - (a + c) = b + 1 - c := by omega
      simp only [width]
      congr 1
      funext i
      simp [Nat.add_assoc]

theorem keys (f : Frame) (env : String → Nat) (n : Nat) (qs : List Site) :
    Lifetimes.keysOf env n (qs.map (site f)) =
      (Lifetimes.keysOf env n qs).map (names f env).qubit := by
  simp [Lifetimes.keysOf, List.flatMap_map, site_keys, List.map_flatMap]

theorem valid_sites (f : Frame) (env : String → Nat) (n : Nat) (qs : List Site) :
    Lifetimes.validSites env n (qs.map (site f)) = Lifetimes.validSites env n qs := by
  simp [Lifetimes.validSites, List.all_map, site_keys, Function.comp_def]

theorem band_keys (f : Frame) (env : String → Nat) (b : RecordBand) :
    Protocol.bandKeys env (band f b) =
      (Protocol.bandKeys env b).map (names f env).classical := by
  have width (a c d : Nat) : a + c + 1 - (a + d) = c + 1 - d := by omega
  simp only [Protocol.bandKeys, RecordBand.lenOf, band, nexpr_eval, width,
    List.map_map, names, Renaming.ofIndices, Function.comp_def]
  congr 1
  funext i
  simp [Nat.add_assoc]

theorem records (f : Frame) (env : String → Nat) (bs : List RecordBand) :
    Protocol.recordKeys env (bs.map (band f)) =
      (Protocol.recordKeys env bs).map (names f env).classical := by
  simp [Protocol.recordKeys, List.flatMap_map, band_keys, List.map_flatMap]

theorem valid_bands (f : Frame) (env : String → Nat) (bs : List RecordBand) :
    Protocol.bandsValid env (bs.map (band f)) = Protocol.bandsValid env bs := by
  simp [Protocol.bandsValid, List.all_map, band_keys, records, Function.comp_def,
    List.nodup_map_iff (names f env).classical_injective]

theorem shape (f : Frame) (env : String → Nat) (o : SysOp) :
    Lifetimes.shapeOK env (operation f o) = Lifetimes.shapeOK env o := by
  cases h : o.kind <;>
    simp [Lifetimes.shapeOK, operation, h, keys, valid_sites,
      Lifetimes.workspaceKeys, IdentityTransport.unique]

/-- The existing memory, protocol and service transport theorems now apply without a new
execution proof for a relocated instruction. Timing and all machine parameters remain arbitrary. -/
theorem image (f : Frame) (env : String → Nat) (o : SysOp) :
    OpImage (names f env) env env o (operation f o) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, shape f env o,
    valid_sites f env 1 o.qubits, ?_, ?_, ?_, ?_⟩
  · exact keys f env 1 o.qubits
  · cases h : o.kind <;> simp [Lifetimes.allocationKeys, operation, h, keys]
  · cases h : o.kind <;> simp [Lifetimes.releasedKeys, operation, h, keys]
  · exact keys f env 1 o.work
  · exact records f env o.reads
  · exact records f env o.writes
  · exact valid_bands f env o.reads
  · exact valid_bands f env o.writes

theorem pauli_preserved (f : Frame) (q : Site) : (site f q).pauli = q.pauli := rfl

theorem consumed_keys (f : Frame) (env : String → Nat) (o : SysOp) :
    Lifetimes.keysOf env 1 (operation f o).consumes =
      (Lifetimes.keysOf env 1 o.consumes).map (names f env).qubit :=
  keys f env 1 o.consumes

theorem trace_images (f : Frame) (env : String → Nat) (ops : List SysOp) :
    List.Forall₂ (OpImage (names f env) env env) ops (ops.map (operation f)) := by
  induction ops with
  | nil => exact .nil
  | cons op rest ih => exact .cons (image f env op) ih

theorem memory_execution (f : Frame) (env : String → Nat) (timing : SysParams)
    (ops : List SysOp) (state : Lifetimes.Ledger) :
    Lifetimes.run timing env (ops.map (operation f)) (memory (names f env) state) =
      (Lifetimes.run timing env ops state).map (memory (names f env)) :=
  memory_run (names f env) timing (trace_images f env ops) state

theorem protocol_execution (f : Frame) (env : String → Nat) (timing : SysParams)
    (ops : List SysOp) (state : Protocol.State) :
    Protocol.run timing env (ops.map (operation f)) (protocol (names f env) state) =
      (Protocol.run timing env ops state).map (protocol (names f env)) :=
  protocol_run (names f env) timing (trace_images f env ops) state

/-- Every service axis, including bandwidth and factory traffic, retains its entire load curve. -/
theorem services (f : Frame) (env : String → Nat) (timing : SysParams)
    (factories : List VerifiedResources.FactoryFootprint) (ops : List SysOp)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing env (ops.map (operation f))) time =
    Laws.loadAt (MachineContract.weight timing env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing env ops) time :=
  service_load (names f env) timing factories (trace_images f env ops) axis time

/-- Historical allocations include factory workspace and names whose qubits were released. -/
theorem allocation_history (f : Frame) (env : String → Nat) (ops : List SysOp) :
    WholeTraceSSA.allocations env (ops.map (operation f)) =
      (WholeTraceSSA.allocations env ops).map (names f env).qubit :=
  (WholeTraceSSA.transported_histories (trace_images f env ops)).1

theorem record_history (f : Frame) (env : String → Nat) (ops : List SysOp) :
    ProtocolSSA.writes env (ops.map (operation f)) =
      (ProtocolSSA.writes env ops).map (names f env).classical :=
  (WholeTraceSSA.transported_histories (trace_images f env ops)).2

/-- Uniform framing neither repairs nor introduces historical qubit-name duplication. -/
theorem allocation_ssa_iff (f : Frame) (env : String → Nat) (ops : List SysOp) :
    (WholeTraceSSA.allocations env (ops.map (operation f))).Nodup ↔
      (WholeTraceSSA.allocations env ops).Nodup := by
  rw [allocation_history, List.nodup_map_iff (names f env).qubit_injective]

theorem record_ssa_iff (f : Frame) (env : String → Nat) (ops : List SysOp) :
    (ProtocolSSA.writes env (ops.map (operation f))).Nodup ↔
      (ProtocolSSA.writes env ops).Nodup := by
  rw [record_history, List.nodup_map_iff (names f env).classical_injective]

#verify_clean site_keys
#verify_clean keys
#verify_clean valid_sites
#verify_clean band_keys
#verify_clean records
#verify_clean valid_bands
#verify_clean shape
#verify_clean image
#verify_clean pauli_preserved
#verify_clean consumed_keys
#verify_clean trace_images
#verify_clean memory_execution
#verify_clean protocol_execution
#verify_clean services
#verify_clean allocation_history
#verify_clean record_history
#verify_clean allocation_ssa_iff
#verify_clean record_ssa_iff

end FormalRV.Compile.PublicFrame
