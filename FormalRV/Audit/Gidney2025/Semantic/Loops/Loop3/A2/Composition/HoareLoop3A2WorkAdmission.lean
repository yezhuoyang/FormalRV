import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Admission

/-!
# Clean work and record bands of the A2 input family

This module reads the clean work and record bands of the actual candidate input family off its parsed
writer: the product band (`products`), the zero rail (`zero`), the target (`target`), the carry
(`carry`), the flag (`flag`), the fresh records (`fresh`) and the persistent records (`persistent`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2WorkAdmission

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Family (Index)
open HoareLoop3A2Admission (label meets)
open HoareLoop3State
open HoareLoop1CopyCells (wordCells)
open HoareAddNoCarry HoareReadoutFrame

theorem products (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    ∀ i < 2 ^ (2 * v "w3"), label F c p (v "ppBase" + i) = false := by
  intro i hi
  apply meets F c v hv h p (_, _)
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
    ((mem_zeroBandCells _ _ _).mpr ⟨i, hi, rfl⟩)))

theorem zero (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    ∀ i < v "ell" + 1, label F c p (v "helpBase" + 3 * i) = false := by
  intro i hi
  apply meets F c v hv h p (_, _)
  simpa only [Nat.zero_testBit] using! List.mem_append_left
    (rider v p.2.2.1 p.2.2.2.1 p.2.1 ++ records v)
    (operand_mem v p.2.2.2.2 i hi)

theorem target (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    ∀ i < v "ell" + 1,
      label F c p (v "helpBase" + (3 * i + 1)) = p.2.2.2.2.testBit i := by
  intro i hi
  apply meets F c v hv h p (_, _)
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  change _ ∈ dataCellsAt (v "helpBase") (v "ell" + 1) 0 p.2.2.2.2
  rw [data_partition]
  apply List.mem_append_right
  rw [retainedCells, List.map_append]
  apply List.mem_append_left
  simp only [rail, List.map_map, Function.comp_def]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem carry (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    ∀ i < v "ell" + 1, label F c p (v "helpBase" + (3 * i + 2)) = false := by
  intro i hi
  apply meets F c v hv h p (_, _)
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  change _ ∈ dataCellsAt (v "helpBase") (v "ell" + 1) 0 p.2.2.2.2
  rw [data_partition]
  apply List.mem_append_right
  rw [retainedCells, List.map_append]
  apply List.mem_append_right
  simp only [rail, List.map_map, Function.comp_def]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by simp only [Nat.zero_testBit]⟩

theorem flag (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    label F c p (v "helpBase" + ModAddBackRow.flagW (v "ell")) = false := by
  apply meets F c v hv h p (_, _)
  exact List.mem_append_left _ List.mem_cons_self

theorem fresh (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    ∀ q, v "cb" ≤ q → q < v "cb" + recordCount v → label F c p q = false := by
  intro q hlo hhi
  apply meets F c v hv h p (_, _)
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_left
  exact (mem_zeroBandCells _ _ _).mpr ⟨q - v "cb", by omega, by congr 1; omega⟩

theorem persistent (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    label F c p (v "rslot") = false := by
  apply meets F c v hv h p (_, _)
  exact List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ List.mem_cons_self))

#verify_clean products
#verify_clean zero
#verify_clean target
#verify_clean carry
#verify_clean flag
#verify_clean fresh
#verify_clean persistent

end FormalRV.Audit.Gidney2025.HoareLoop3A2WorkAdmission
