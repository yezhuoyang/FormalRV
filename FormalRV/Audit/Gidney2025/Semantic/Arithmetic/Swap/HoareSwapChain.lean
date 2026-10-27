import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily

/-!
# Coherent swap as a chain of three parsed cascade contracts

This module composes the coherent register swap from three parsed cascade child contracts. It defines the
cascade geometries `forward` and `reverse` and the lowered `command`, proves the XOR cancellation facts
`xor_cancel_left` and `xor_cancel_right` and the band-exchange facts `reversed_state` and
`reversed_assertion`, and proves `chain`: each child consumes exactly the preceding coherent
postcondition. The family may have repeated indices, arbitrary phases or cancellation; amplitudes are
never measured.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.HoareSwapContracts

open scoped BigOperators Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open Gidney2025.HoareCascadeContract (Geometry)
open Gidney2025.HoareCascadeCells (state state_control state_target)
open Gidney2025.HoareCascadeFamily (vector assertion wires)

def forward (v : String → Nat) : String → Nat
  | "n" => v "bits"
  | "cBase" => v "aBase"
  | "cStride" => v "aStride"
  | "tBase" => v "yBase"
  | "tStride" => v "yStride"
  | s => v s

def reverse (v : String → Nat) : String → Nat
  | "n" => v "bits"
  | "cBase" => v "yBase"
  | "cStride" => v "yStride"
  | "tBase" => v "aBase"
  | "tStride" => v "aStride"
  | s => v s

theorem reverse_geometry (v : String → Nat) (h : Geometry (forward v)) :
    Geometry (reverse v) :=
  ⟨h.target_stride, h.control_stride, h.target_fit, h.control_fit,
    fun i j hi hj he ↦ h.separated j i hj hi he.symm⟩

noncomputable def command (v : String → Nat) : BaseCom (v "dim") :=
  .useq (Gidney2025.HoareCascadeContract.command (forward v))
    (.useq (Gidney2025.HoareCascadeContract.command (reverse v))
      (Gidney2025.HoareCascadeContract.command (forward v)))

theorem xor_cancel_left (n x y : Nat) (hy : y < 2 ^ n) :
    xorNN n x (xorNN n y x) = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [testBit_xorNN _ _ _ _ hi, testBit_xorNN _ _ _ _ hi]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  · have hlarge : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((xorNN_lt n x _).trans_le hlarge),
      Nat.testBit_eq_false_of_lt (hy.trans_le hlarge)]

theorem xor_cancel_right (n x y : Nat) (hx : x < 2 ^ n) :
    xorNN n (xorNN n y x) y = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [testBit_xorNN _ _ _ _ hi, testBit_xorNN _ _ _ _ hi]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  · have hlarge : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((xorNN_lt n _ y).trans_le hlarge),
      Nat.testBit_eq_false_of_lt (hx.trans_le hlarge)]

theorem reversed_state (v : String → Nat) (h : Geometry (forward v)) (x y : Nat) :
    state (forward v) x y = state (reverse v) y x := by
  funext q
  by_cases hc : ∃ i < v "bits", q = v "aBase" + v "aStride" * i
  · obtain ⟨i, hi, rfl⟩ := hc
    exact (state_control (forward v) h x y i hi).trans
      (state_target (reverse v) (reverse_geometry v h) y x i hi).symm
  · by_cases ht : ∃ i < v "bits", q = v "yBase" + v "yStride" * i
    · obtain ⟨i, hi, rfl⟩ := ht
      exact (state_target (forward v) h x y i hi).trans
        (state_control (reverse v) (reverse_geometry v h) y x i hi).symm
    · push Not at hc ht
      simp only [state, forward, reverse]
      rw [writeBits_stride_off _ _ _ _ _ _ ht,
        writeBits_stride_off _ _ _ _ _ _ hc,
        writeBits_stride_off _ _ _ _ _ _ hc,
        writeBits_stride_off _ _ _ _ _ _ ht]

/-- The physical retained wires and the complete vector agree after exchanging band order. -/
theorem reversed_assertion {ι : Type*} (v : String → Nat) (h : Geometry (forward v))
    (S : Finset ι) (α : ι → ℂ) (x y : ι → Nat) :
    assertion (forward v) S α x y = assertion (reverse v) S α y x := by
  have hr : restWires (v "dim") (wires (forward v)) =
      restWires (v "dim") (wires (reverse v)) := by
    unfold restWires
    apply List.filter_congr
    intro q hq
    simp only [wires, forward, reverse, List.mem_append, or_comm]
  have hv : vector (forward v) S α x y = vector (reverse v) S α y x := by
    unfold vector
    apply Finset.sum_congr rfl
    intro i hi
    rw [reversed_state v h]
    rfl
  unfold assertion
  simp only [show forward v "dim" = v "dim" from rfl,
    show reverse v "dim" = v "dim" from rfl]
  rw [hr, hv]
  rfl

/-- Each child consumes exactly the preceding coherent postcondition. The family may have
repeated indices, arbitrary phases, or cancellation; amplitudes are never measured. -/
theorem chain {ι : Type*} (v : String → Nat) (h : Geometry (forward v))
    (A B : BaseCom (v "dim")) (S : Finset ι) (α : ι → ℂ)
    (hA : ∀ (x y : ι → Nat), (∀ i ∈ S, x i < 2 ^ v "bits") →
      (∀ i ∈ S, y i < 2 ^ v "bits") →
      Triple (assertion (forward v) S α x y) A
        (assertion (forward v) S α x (fun i ↦ xorNN (v "bits") (y i) (x i))))
    (hB : ∀ (y x : ι → Nat), (∀ i ∈ S, y i < 2 ^ v "bits") →
      (∀ i ∈ S, x i < 2 ^ v "bits") →
      Triple (assertion (reverse v) S α y x) B
        (assertion (reverse v) S α y (fun i ↦ xorNN (v "bits") (x i) (y i))))
    (x y : ι → Nat) (hx : ∀ i ∈ S, x i < 2 ^ v "bits")
    (hy : ∀ i ∈ S, y i < 2 ^ v "bits") :
    Triple (assertion (forward v) S α x y) (.useq A (.useq B A))
      (assertion (forward v) S α y x) := by
  let z := fun i ↦ xorNN (v "bits") (y i) (x i)
  have hz : ∀ i ∈ S, z i < 2 ^ v "bits" := fun _ _ ↦ xorNN_lt _ _ _
  have cancelL : vector (reverse v) S α z (fun i ↦ xorNN (v "bits") (x i) (z i)) =
      vector (reverse v) S α z y := by
    unfold vector
    apply Finset.sum_congr rfl
    intro i hi
    simp only [z, xor_cancel_left _ _ _ (hy i hi)]
  have cancelR : vector (forward v) S α y (fun i ↦ xorNN (v "bits") (z i) (y i)) =
      vector (forward v) S α y x := by
    unfold vector
    apply Finset.sum_congr rfl
    intro i hi
    simp only [z, xor_cancel_right _ _ _ (hx i hi)]
  have middle : Triple (assertion (forward v) S α x z) B
      (assertion (forward v) S α y z) := by
    rw [reversed_assertion v h S α x z, reversed_assertion v h S α y z]
    have step := hB z x hz hx
    unfold assertion at step ⊢
    rw [cancelL] at step
    exact step
  have last : Triple (assertion (forward v) S α y z) A
      (assertion (forward v) S α y x) := by
    have step := hA y z hy hz
    unfold assertion at step ⊢
    rw [cancelR] at step
    exact step
  exact Triple.seq (hA x y hx hy) (Triple.seq middle last)

#verify_clean chain

end FormalRV.Audit.HoareSwapContracts

