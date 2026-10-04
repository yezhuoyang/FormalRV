import FormalRV.Examples.ScalableResourceBounds.VariableCallDecoder
import FormalRV.QParamSpecSys.CallMemory.ClosedMixedCallFamily
import FormalRV.QParamSpecSys.SourceAssembly.SourceAdmissionAssembly

/-! Reuse the general mixed-call memory rule on a family with zero, one and two decoder
suffixes. The three-call instance is compared with the independently admitted parsed source;
the general memory theorem itself does not assume the whole caller checker succeeds. -/
namespace FormalRV.Examples.ScalableResourceBounds.VariableCallFamily
open FormalRV.System.SysProg FormalRV.QParamSpecSys Lifetimes CallMemory
open VariableCallDecoder
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def inputs : List Key := [(.data, 0)]
def count (i : Nat) := i % 3
def privateKeys (i : Nat) : List Key := (List.range (count i)).map (fun j ↦ (.anc, 3 * i + j))

def summary (i : Nat) : Summary :=
  ⟨3000 * i, 3000 * i + 800 * count i, [], privateKeys i, if count i = 0 then 0 else 1, []⟩

def decoder : SysOp := {
  kind := .decodeSyndrome (.lit 1), qubits := [],
  startAt := ⟨.mul (.lit 800) (.mod (.var "i") (.lit 3)), .ns⟩,
  reads := [⟨.add (.mul (.lit 3) (.var "i")) (.var "j"),
    .add (.mul (.lit 3) (.var "i")) (.var "j"), .syndrome⟩] }

def decodeOp (i j : Nat) := Materialize.instantiateOp [("j", j), ("i", i)]
  (3000 * i + 700 * j) decoder

def suffixes (i : Nat) := (List.range (count i)).map (decodeOp i)

theorem decoder_time (i j : Nat) : (decodeOp i j).startAt.toNs program.env =
    3000 * i + 700 * j + 800 * count i := rfl

theorem private_unique (i : Nat) : (privateKeys i).Nodup :=
  List.Nodup.map (fun _ _ equality ↦ Nat.add_left_cancel (Prod.mk.inj equality).2) List.nodup_range

theorem scope (i : Nat) : CallMemoryClosedFamily.Scope inputs (summary i) := by
  constructor
  · simp [Summary.valid, summary, Lifetimes.unique, private_unique]
  · simp [summary]
  · intro key member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    simp [inputs]
  · rfl

def conditions : ClosedMixedCallFamily.Conditions timing program.env inputs 2 summary suffixes
    (fun i ↦ 3000 * i) where
  unique := by decide +kernel
  initialRoom := by decide +kernel
  scopes := scope
  room := by intro i; simp [inputs, summary]; split <;> omega
  starts := fun _ ↦ Nat.le_refl _
  finishes := by
    intro i
    have bounded := Nat.mod_lt i (show 0 < 3 by decide)
    change 3000 * i + 800 * (i % 3) ≤ 3000 * (i + 1)
    omega
  passive := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    exact ⟨rfl, rfl, rfl, rfl⟩
  shape := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rfl
  duration := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rfl
  afterCall := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rw [decoder_time]
    change 3000 * i + 800 * count i ≤ 3000 * i + 700 * j + 800 * count i
    omega
  beforeNext := by
    intro i op member
    obtain ⟨j, present, rfl⟩ := List.mem_map.mp member
    have below := List.mem_range.mp present
    have bounded := Nat.mod_lt i (show 0 < 3 by decide)
    rw [decoder_time]
    change 3000 * i + 700 * j + 800 * (i % 3) ≤ 3000 * (i + 1)
    change j < i % 3 at below
    omega
  ordered := by
    intro i
    rw [suffixes, List.pairwise_map]
    have ordered : (List.range (count i)).Pairwise (· < ·) := List.pairwise_lt_range
    apply ordered.imp
    intro a b earlier
    rw [decoder_time, decoder_time]
    omega

def memory (n : Nat) := ClosedMixedCallFamily.certificate conditions n

theorem peak_bound (n : Nat) : (memory n).final.peak ≤ 2 :=
  ClosedMixedCallFamily.peak_bound conditions n

theorem returned_keys (n : Nat) : (memory n).final.outside.live.map Lease.key = inputs :=
  ClosedMixedCallFamily.returned_keys conditions n

theorem empty_cases : (memory 0).final.peak = 1 ∧ (memory 1).final.peak = 1 := by decide +kernel

theorem peak_from_two (n : Nat) : (memory (n + 2)).final.peak = 2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
      change (ClosedMixedCallFamily.certificate conditions ((n + 2) + 1)).final.peak = 2
      rw [ClosedMixedCallFamily.peak_step]
      change max (memory (n + 2)).final.peak (inputs.length + (summary (n + 2)).privateSlots) = 2
      rw [ih]
      exact max_eq_left (conditions.room (n + 2))

theorem actual_actions : source_services.block.actions =
    CallMemoryIterations.actions (ClosedMixedCallFamily.actions summary suffixes) 3 := by decide +kernel

def actualMemory := SourceAdmissionAssembly.copyMemoryActions (memory 3)
  source_services.block.actions actual_actions.symm

theorem same_memory : actualMemory.final = source_services.memory.final :=
  Option.some.inj (actualMemory.executed.symm.trans source_services.memory.executed)

theorem canonical_checker : CallMemory.certify timing program.env source_services.block.actions inputs =
    some actualMemory := CallMemory.certify_eq actualMemory

#verify_clean decoder_time
#verify_clean private_unique
#verify_clean scope
#verify_clean conditions
#verify_clean memory
#verify_clean peak_bound
#verify_clean returned_keys
#verify_clean empty_cases
#verify_clean peak_from_two
#verify_clean actual_actions
#verify_clean actualMemory
#verify_clean same_memory
#verify_clean canonical_checker
end FormalRV.Examples.ScalableResourceBounds.VariableCallFamily
