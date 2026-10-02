import FormalRV.Examples.GE2021Readout.SurgeryLeaf

/-! Transport the single local surgery proof to every legal pair of prepared ancillas.
All other borrowed qubits remain allocated. Only identities change; no execution is replayed. -/
namespace FormalRV.Examples.GE2021Readout.SurgeryTransport
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys
open SurgerySource SurgeryLeaf IdentityTransport Lifetimes ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option Elab.async false

def permutation (round : Nat) (reg : Reg) : Nat ≃ Nat :=
  if reg = .anc then
    (Equiv.swap 1 (round * 2 + 1)).trans (Equiv.swap 2 (round * 2 + 2))
  else Equiv.refl Nat

def mapping (round : Nat) : Renaming := .ofIndices
  (fun reg i ↦ permutation round reg i) (fun _ i ↦ i + round * 2)
  (fun reg ↦ (permutation round reg).injective) (fun _ _ _ h ↦ Nat.add_right_cancel h)

@[simp] theorem data_key (round index : Nat) :
    (mapping round).qubit (.data, index) = (.data, index) := rfl

@[simp] theorem anc_zero (round : Nat) : (mapping round).qubit (.anc, 0) = (.anc, 0) := by
  simp [mapping, Renaming.ofIndices, permutation, Equiv.swap_apply_def]

@[simp] theorem anc_first (round : Nat) :
    (mapping round).qubit (.anc, 1) = (.anc, round * 2 + 1) := by
  have odd : round * 2 + 1 ≠ 2 := by omega
  simp [mapping, Renaming.ofIndices, permutation, Equiv.swap_apply_def, odd]

@[simp] theorem anc_second (round : Nat) :
    (mapping round).qubit (.anc, 2) = (.anc, round * 2 + 2) := by
  have odd : 2 ≠ round * 2 + 1 := by omega
  simp [mapping, Renaming.ofIndices, permutation, Equiv.swap_apply_def, odd]

@[simp] theorem record_key (round : Nat) (key : Protocol.RecordKey) :
    (mapping round).classical key = (key.1, key.2 + round * 2) := rfl

theorem swap_range (a b n : Nat) (ha : a < n) (hb : b < n) :
    ((List.range n).map (Equiv.swap a b)).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_range.map (Equiv.swap a b).injective) List.nodup_range).mpr
  intro x
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro hx
    refine ⟨Equiv.swap a b x, ?_, by simp⟩
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

theorem ports (round : Nat) (legal : round < 27) :
    inputs.Perm (inputs.map (mapping round).qubit) := by
  have first := swap_range 1 (round * 2 + 1) 55 (by omega) (by omega)
  have second := swap_range 2 (round * 2 + 2) 55 (by omega) (by omega)
  have both := (first.map (Equiv.swap 2 (round * 2 + 2))).trans second
  have ancillas := both.map (fun i ↦ (Reg.anc, i))
  have dataSame : (VerifiedResources.dataInputs 27).map (mapping round).qubit =
      VerifiedResources.dataInputs 27 := by
    simp [VerifiedResources.dataInputs, List.map_map, Function.comp_def]
  rw [inputs, List.map_append, dataSame]
  apply List.Perm.append_left
  simpa [List.map_map, Function.comp_def, mapping, Renaming.ofIndices, permutation] using
    ancillas.symm

theorem images (round : Nat) : List.Forall₂ (OpImage (mapping round) env env)
    (SurgeryLeaf.operations 0) (SurgeryLeaf.operations round) := by
  unfold SurgeryLeaf.operations
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
  all_goals
    constructor <;>
      simp [op, anc, data, dataRange, SurgeryLeaf.measure, Lifetimes.keysOf, Lifetimes.siteKeys,
        siteKeysAt, Lifetimes.allocationKeys, Lifetimes.releasedKeys, Lifetimes.workspaceKeys,
        Lifetimes.shapeOK, Lifetimes.validSites, Lifetimes.unique,
        Protocol.recordKeys, Protocol.bandKeys, Protocol.bandsValid, RecordBand.lenOf,
        Time.toNs, nexpr_eval, Materialize.kindExprs, List.range_succ,
        Nat.add_comm, Nat.add_left_comm]

def renamed (round : Nat) := ReadyExecutionTransport.rename (mapping round) (images round) saved

def certificate (round : Nat) (legal : round < 27) :=
  ReadyPermutedExecution.reorder (ports round legal) (renamed round)

theorem private_operations (round : Nat) : ∀ operation ∈ SurgeryLeaf.operations round,
    LifetimeInputOrder.privateOnly env inputs operation := by
  intro operation member key present
  simp [SurgeryLeaf.operations, List.mem_map, List.mem_range] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | subst operation
      simp [op, SurgeryLeaf.measure, Lifetimes.releasedKeys, Lifetimes.allocationKeys,
        Lifetimes.workspaceKeys, Lifetimes.keysOf]
    | obtain ⟨j, _, rfl⟩ := h
      simp [op, Lifetimes.releasedKeys, Lifetimes.allocationKeys,
        Lifetimes.workspaceKeys, Lifetimes.keysOf]

theorem returns (round : Nat) (legal : round < 27) :
    ReadyBoundary inputs 9800 82 (certificate round legal).memoryAfter
      (certificate round legal).protocolAfter :=
  ReadyPermutedExecution.ready (ports round legal) (renamed round)
    (ReadyExecutionTransport.ready (mapping round) (images round) saved SurgeryLeaf.ready)
    (private_operations round)

#verify_clean data_key
#verify_clean anc_zero
#verify_clean anc_first
#verify_clean anc_second
#verify_clean record_key
#verify_clean swap_range
#verify_clean ports
#verify_clean images
#verify_clean private_operations
#verify_clean returns
end FormalRV.Examples.GE2021Readout.SurgeryTransport
