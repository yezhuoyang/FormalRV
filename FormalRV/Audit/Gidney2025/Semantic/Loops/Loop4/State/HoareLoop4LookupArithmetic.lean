import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4LookupContract

/-!
# Fourth-loop lookup composed with the arithmetic, readout and fixup

This module composes the fourth-loop lookup with the actual arithmetic, readout and inline fixup. The ANF
array determines the operand `operand`; no intended lookup value is silently assumed. `frame` is the lookup's
frame, `frame_disjoint` shows that the lookup leaves every later arithmetic input and fresh record untouched,
and `handoff` that the child postcondition supplies the operand expected by the arithmetic row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LookupArithmetic

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4Admission (StepGuard step_guard_iff stepSize)
open HoareLoop4Window (body callEnv)
open HoareLoop4LookupContract (values lookup_layout)
open HoareLoop4AdderReadout (recordBase inputCells future nextBase flag)
open HoareAddNoCarry HoareReadoutFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def statement : Circ := .seq HoareLoop4LookupContract.statement
  (.seq HoareLoop4AdderReadout.statement HoareLoop4AdderReadout.fixupStatement)

def frame (v : String → Nat) (b : Nat) : List (Nat × Bool) :=
  (retainedCells (v "accBase") (v "f" + 1) b ++
    (zeroBandCells (recordBase v) (v "f") ++
      zeroBandCells (recordBase v + v "f") (v "f" + 1))) ++ future v

theorem frame_fit (v : String → Nat) (h : StepGuard v) (b : Nat) :
    ∀ p ∈ frame v b, p.1 < v "dim" := by
  have hh := HoareLoop4AdderReadout.layout v h
  have hs := hh.separation
  have hf := hh.records_fit
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hq with hq | hq <;>
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq <;>
        rw [List.mem_range] at hi <;> dsimp <;> omega
    · rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp <;> omega
  · exact HoareLoop4AdderReadout.future_fit v h p hp

theorem frame_position (v : String → Nat) (b : Nat)
    (p : Nat × Bool) (hp : p ∈ frame v b) :
    (∃ i < v "f" + 1, p.1 = v "accBase" + (3 * i + 1) ∨
      p.1 = v "accBase" + (3 * i + 2)) ∨ p.1 = flag v ∨ recordBase v ≤ p.1 := by
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hq with hq | hq <;>
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      · exact Or.inl ⟨i, List.mem_range.mp hi, Or.inl rfl⟩
      · exact Or.inl ⟨i, List.mem_range.mp hi, Or.inr rfl⟩
    · right; right
      rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;> dsimp <;> omega
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr (Or.inl rfl)
    right; right
    obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    dsimp; unfold nextBase; omega

/-- The lookup leaves every later arithmetic input and fresh record untouched. -/
theorem frame_disjoint (v : String → Nat) (h : StepGuard v) (b : Nat) :
    ∀ p ∈ frame v b, p.1 ∉ HoareLookupContract.owned (values v) true := by
  rcases h with ⟨_, _, _, _, _, _, _, _, har, hra, hap, _, _, _, hpt, htc, _, _⟩
  have hp := Nat.lt_two_pow_self (n := v "w4")
  intro p hm hq
  have hm := frame_position v b p hm
  simp only [HoareLookupContract.owned, ite_true, List.mem_append, strideWires,
    List.mem_map, List.mem_range, values, Nat.one_mul, HoareLookupWriters.records] at hq
  simp at hq
  rcases hm with ⟨i, hi, he | he⟩ | he | he <;>
    rcases hq with ((⟨k, hk, heq⟩ | ⟨k, hk, heq⟩) | ⟨k, hk, heq⟩) | ⟨k, hk, heq⟩ <;>
    (try simp only [recordBase, flag] at *) <;> omega

/-- The actual child postcondition supplies the operand expected by the arithmetic row. -/
theorem handoff (v : String → Nat) (h : StepGuard v) (addr a b : Nat) :
    ∀ ρ, satCells (v "dim") (HoareLookupCells.cells (values v) false addr a) ρ →
      satCells (v "dim") (frame v b) ρ →
      satCells (v "dim") (inputCells v a b ++ future v) ρ := by
  intro ρ hρ hf
  let L := HoareLookupCells.cells (values v) false addr a ++ frame v b
  have hL : ∀ p ∈ L, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact HoareLookupContract.owned_lt (values v) (lookup_layout v h) false q hq
    · exact frame_fit v h b p hp
  apply satCells_of_sub _ L _ hL ?_ ρ (satCells_append hρ hf)
  intro p hp
  change p ∈ ((dataCellsAt (v "accBase") (v "f" + 1) a b ++
    zeroBandCells (recordBase v) (v "f")) ++
      zeroBandCells (recordBase v + v "f") (v "f" + 1)) ++ future v at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rw [data_partition] at hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
          apply List.mem_append_left
          apply List.mem_map.mpr
          refine ⟨v "accBase" + 3 * k, ?_, ?_⟩
          · simp only [HoareLookupContract.owned, Bool.false_eq_true, ite_false,
              List.append_nil, List.mem_append, strideWires, List.mem_map, List.mem_range,
              values, Nat.one_mul]
            exact Or.inl (Or.inr ⟨k, List.mem_range.mp hk, rfl⟩)
          · congr 1
            exact HoareLookupWriters.state_position (values v) (lookup_layout v h)
              addr a k (List.mem_range.mp hk)
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_append_left _ hp)))
    · exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _ hp)))
  · exact List.mem_append_right _ (List.mem_append_right _ hp)

noncomputable def operand (v : String → Nat) (aenv : ArrEnv) (addr : Nat) : Nat :=
  xorNN (v "f" + 1) 0 (AnfFold.anfFoldN (arrAt aenv "Tanf") (v "w4")
    (v "f" + 1) (v "tOff") addr (2 ^ v "w4"))


#verify_clean frame_disjoint
#verify_clean handoff

end FormalRV.Audit.Gidney2025.HoareLoop4LookupArithmetic
