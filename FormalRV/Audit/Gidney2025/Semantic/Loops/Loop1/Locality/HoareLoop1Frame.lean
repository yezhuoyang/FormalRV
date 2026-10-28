import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CopyCells

/-!
# Caller frame of the first loop

This module defines the first loop's caller frame `rider`: the full exponent, the padded address, the
product workspace `products` and all as-yet unused physical records `futureRecords` from `recordStart`.
`rider_fit` places the frame inside the register and `rider_outside_data` keeps it off the data bands.
The measured adder and readout consume only their current record allocation and preserve this complete
caller frame.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Frame

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop1LookupContract (LoopLayout callEnv loop_layout_of_requires recordStride)
open HoareLoop1CopyCells (wordCells registers registers_fit)
open ResourceProof (gDefs gGadgets gL1Req)

def recordStart (v : String → Nat) (j : Nat) := v "cb" + j * recordStride v

def futureRecords (v : String → Nat) (j : Nat) : List (Nat × Bool) :=
  zeroBandCells (recordStart v j) ((v "W1" - j) * recordStride v)

def products (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ppBase") (2 ^ v "w1")

def rider (v : String → Nat) (j y addr : Nat) : List (Nat × Bool) :=
  registers v y addr ++ (products v ++ futureRecords v j)

theorem record_end (v : String → Nat) (j : Nat) (hj : j ≤ v "W1") :
    recordStart v j + (v "W1" - j) * recordStride v =
      v "cb" + v "W1" * recordStride v := by
  rw [recordStart, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hj]

theorem rider_fit (v : String → Nat) (h : LoopLayout v) (j y addr : Nat)
    (hj : j ≤ v "W1") : ∀ p ∈ rider v j y addr, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact registers_fit v h y addr p hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have hcb : v "cb" ≤ v "dim" := (Nat.le_add_right _ _).trans h.records_fit
      exact (Nat.add_lt_add_left hk _).trans_le (h.product_before_records.trans hcb)
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have he := record_end v j hj
      have := h.records_fit
      omega

theorem rider_outside_data (v : String → Nat) (h : LoopLayout v) (j y addr : Nat) :
    ∀ p ∈ rider v j y addr, p.1 < v "dlogBase" ∨ v "dlogBase" + 3 * v "D" ≤ p.1 := by
  have he := h.exponent_before_data
  have hd := h.data_before_address
  have ha := h.address_before_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_before_records
  intro p hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [registers, wordCells, List.mem_append, List.mem_map, List.mem_range,
      Nat.one_mul] at hq
    rcases hq with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases List.mem_append.mp hq with hq | hq <;>
      obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hq
    · exact Or.inr (by omega)
    · right
      change v "dlogBase" + 3 * v "D" ≤ v "cb" + j * recordStride v + k
      omega

#verify_clean record_end
#verify_clean rider_fit

end FormalRV.Audit.Gidney2025.HoareLoop1Frame
