import FormalRV.QParamSpecSys.Instrument.PotentialInventoryAssembly
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.Compile.System.Protocol.SystemWrapperScope

/-! The actual compact compiler outputs retain symbolic call arguments and fresh per-trip
ancilla/record frames. One local history proof supplies SSA for every count and guard path.
The potential inventory is used only for SSA; it is not a resource execution certificate.
-/
namespace FormalRV.Examples.CompactGuardedFrames.SourceSSA
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open Materialize SystemInstrumentPaths SystemInstrumentTrace SystemPotentialSSA
open FormalRV.QParamSys.Parser
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace fast
sys_def program from "FormalRV/Examples/CompactGuardedFrames/fast.sysprog"
end fast
namespace gates
sys_def program from "FormalRV/Examples/CompactGuardedFrames/gates_one.sysprog"
end gates
namespace decoders
sys_def program from "FormalRV/Examples/CompactGuardedFrames/decoder_one.sysprog"
end decoders
namespace classical
sys_def program from "FormalRV/Examples/CompactGuardedFrames/classical_four.sysprog"
end classical
namespace ancilla
sys_def program from "FormalRV/Examples/CompactGuardedFrames/ancilla_one.sysprog"
end ancilla
namespace qubits
sys_def program from "FormalRV/Examples/CompactGuardedFrames/qubits_three.sysprog"
end qubits

inductive Variant where
  | fast | gates | decoders | classical | ancilla | qubits
  deriving DecidableEq

def output : Variant → SysFile
  | .fast => fast.program | .gates => gates.program | .decoders => decoders.program
  | .classical => classical.program | .ancilla => ancilla.program | .qubits => qubits.program

def period (variant : Variant) : Nat := if variant = .fast then 3500 else 7000
def delay (variant : Variant) : Nat := if variant = .fast then 0 else 3500
def globals (n : Nat) : Bindings := [("n", n)]
def scope (n : Nat) := envOf (globals n)
def cell := fast.program.gadgets[0]
def raw := SystemWrapperScope.leaves cell.body
def selectorBand : RecordBand := ⟨.var "slot", .var "slot", .c⟩
def leaves : List SysOp := [
  { kind := .measure 1, qubits := [⟨.data, .var "q", none, none⟩],
    startAt := ⟨.lit 0, .ns⟩, writes := [selectorBand] },
  { kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit 300, .ns⟩,
    reads := [selectorBand] },
  { kind := .pauliFrameUpdate, qubits := [], startAt := ⟨.lit 1000, .ns⟩,
    reads := [selectorBand] },
  { kind := .requestAncilla (.lit 1), qubits := [⟨.anc, .var "slot", none, none⟩],
    startAt := ⟨.lit 1500, .ns⟩ },
  { kind := .gate1q 0, qubits := [⟨.anc, .var "slot", none, none⟩],
    startAt := ⟨.lit 2500, .ns⟩ },
  { kind := .releaseAncilla (.lit 1), qubits := [⟨.anc, .var "slot", none, none⟩],
    startAt := ⟨.lit 3500, .ns⟩ }]

theorem raw_shape : raw = leaves := by rfl
def localBindings (n q slot : Nat) : Bindings := [("q", q), ("slot", slot), ("n", n)]
def cellEvents (n q slot start : Nat) : List Event :=
  raw.map (fun op ↦ ⟨envOf (localBindings n q slot), start, op⟩)
def cellOps (n q slot start : Nat) : List SysOp :=
  raw.map (instantiateOp (localBindings n q slot) start)
def batchEvents (variant : Variant) (n i : Nat) :=
  cellEvents n 0 (2 * i) (i * period variant) ++
    cellEvents n 1 (2 * i + 1) (i * period variant + delay variant)
def batchOps (variant : Variant) (n i : Nat) :=
  cellOps n 0 (2 * i) (i * period variant) ++
    cellOps n 1 (2 * i + 1) (i * period variant + delay variant)
def events (variant : Variant) (n : Nat) := (List.range n).flatMap (batchEvents variant n)
def ops (variant : Variant) (n : Nat) := (List.range n).flatMap (batchOps variant n)

theorem gadgets_same (variant : Variant) : (output variant).gadgets = [cell] := by
  cases variant <;> rfl

theorem source_shape (variant : Variant) : (output variant).body =
    .forRange "i" (.lit 0) (.var "n") ⟨.lit (period variant), .ns⟩
      (.seq (.call "guardedCell" [.lit 0, .mul (.lit 2) (.var "i")] ⟨.lit 0, .ns⟩)
        (.call "guardedCell" [.lit 1, .add (.mul (.var "i") (.lit 2)) (.lit 1)]
          ⟨.lit (delay variant), .ns⟩)) := by
  cases variant <;> rfl

theorem source_inventory (variant : Variant) (n : Nat) :
    executionInventory (output variant).gadgets (globals n) 1 (scope n) 0
      (output variant).body = events variant n := by
  rw [source_shape, gadgets_same]
  change (List.range n).flatMap (fun i ↦
    cellEvents n 0 (2 * (0 + i)) (0 + i * period variant + 0) ++
      cellEvents n 1 ((0 + i) * 2 + 1) (0 + i * period variant + delay variant)) = _
  apply congrArg (fun f : Nat → List Event ↦ (List.range n).flatMap f)
  funext i
  simp only [batchEvents, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

theorem cell_reifies (n q slot start : Nat) :
    Reifies (cellEvents n q slot start) (cellOps n q slot start) :=
  reifies_map _ _ _ (by rfl)

theorem potential_reifies (variant : Variant) (n : Nat) :
    Reifies (events variant n) (ops variant n) := by
  apply reifies_flatMap
  intro i _
  exact reifies_append (cell_reifies _ _ _ _) (cell_reifies _ _ _ _)

theorem cell_histories (n q slot start : Nat) :
    WholeTraceSSA.allocations (scope 0) (cellOps n q slot start) = [(.anc, slot)] ∧
      ProtocolSSA.writes (scope 0) (cellOps n q slot start) = [(.c, slot)] := by
  simp [WholeTraceSSA.allocations, ProtocolSSA.writes, cellOps, raw_shape, leaves, selectorBand,
    localBindings, instantiateOp, literalBindings, substOp, substIdx,
    Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys,
    siteKeysAt, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, envOf, scope, globals]

theorem batch_histories (variant : Variant) (n i : Nat) :
    WholeTraceSSA.identities (scope 0) (batchOps variant n i) =
      [WholeTraceSSA.quantum (.anc, 2 * i), WholeTraceSSA.quantum (.anc, 2 * i + 1),
        WholeTraceSSA.classical (.c, 2 * i), WholeTraceSSA.classical (.c, 2 * i + 1)] := by
  have records (left right : List SysOp) :
      ProtocolSSA.writes (scope 0) (left ++ right) =
        ProtocolSSA.writes (scope 0) left ++ ProtocolSSA.writes (scope 0) right :=
    List.flatMap_append
  simp only [batchOps, WholeTraceSSA.identities, WholeTraceSSA.allocations_append,
    records, (cell_histories n 0 (2 * i) _).1,
    (cell_histories n 1 (2 * i + 1) _).1, (cell_histories n 0 (2 * i) _).2,
    (cell_histories n 1 (2 * i + 1) _).2]
  rfl

def pitch : Fin 6 → Nat := fun space ↦ if space = 2 ∨ space = 4 then 2 else 0

theorem local_ssa (variant : Variant) (n i : Nat) :
    WholeTraceSSA.check (scope 0) (batchOps variant n i) = true := by
  apply WholeTraceSSA.complete
  rw [batch_histories]
  simp [WholeTraceSSA.quantum, WholeTraceSSA.classical, WholeTraceSSA.Identity.mk.injEq]

theorem local_bound (variant : Variant) (n i : Nat) :
    WholeTraceSSA.Bounded (scope 0) (batchOps variant n i) (fun space ↦ i * pitch space) pitch := by
  intro key member
  rw [batch_histories] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp [WholeTraceSSA.Inside, pitch, WholeTraceSSA.quantum, WholeTraceSSA.classical,
      Nat.mul_comm]

theorem universal_ssa (variant : Variant) (n : Nat) :
    WholeTraceSSA.check (scope 0) (ops variant n) = true := by
  apply WholeTraceSSA.loop_checked (scope 0) n (batchOps variant n) 0 pitch
  · exact fun i _ ↦ local_ssa variant n i
  · intro i _
    simpa only [Pi.zero_apply, Nat.zero_add] using local_bound variant n i

theorem source_ssa (variant : Variant) (n : Nat) :
    Reifies (executionInventory (output variant).gadgets (globals n) 1 (scope n) 0
      (output variant).body) (ops variant n) ∧
      WholeTraceSSA.check (scope 0) (ops variant n) = true := by
  rw [source_inventory]
  exact ⟨potential_reifies variant n, universal_ssa variant n⟩

#verify_clean raw_shape
#verify_clean gadgets_same
#verify_clean source_shape
#verify_clean source_inventory
#verify_clean cell_reifies
#verify_clean potential_reifies
#verify_clean cell_histories
#verify_clean batch_histories
#verify_clean local_ssa
#verify_clean local_bound
#verify_clean universal_ssa
#verify_clean source_ssa
end FormalRV.Examples.CompactGuardedFrames.SourceSSA
