import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3InitValue

/-!
# Executed initialization prefix of gLoop3

This module composes the executed initialization prefix with the shared cell frame and sequential Hoare rules.
Fixed operands retain the full exponent and caller cells. `exponent`, `address`, `residue`, `products`,
`records` and `core` name the cell lists, `lookup_cells` and `core_fit` place them, and `copy_core` copies the
low window while preserving the complete exponent and all lookup resources.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InitState

open scoped Classical
open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets)
open HoareLoop3Layout (Layout firstSize localEnd)
open HoareLoop3InitCalls (lookupValues copyStatement lookupStatement uncopyStatement)
open HoareLoop3StepUse (copyValues)
open HoareLoop1CopyCells (wordCells extend_cells)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def exponent (v : String → Nat) (x : Nat) := wordCells (v "dlogBase" + 1) 3 (v "D") x
def address (v : String → Nat) (a : Nat) := wordCells (v "addrBase") 1 (2 * v "w3") a
def residue (v : String → Nat) (b : Nat) := wordCells (v "resBase" + 1) 3 (v "ell" + 1) b
def products (v : String → Nat) := wordCells (v "ppBase") 1 (2 ^ (2 * v "w3")) 0
def records (v : String → Nat) (fresh : Bool) :=
  if fresh then wordCells (v "cb") 1 (firstSize v) 0 else []
def core (v : String → Nat) (fresh : Bool) (x a b : Nat) :=
  (exponent v x ++ address v a) ++ ((residue v b ++ products v) ++ records v fresh)
def low (v : String → Nat) (x : Nat) := x % 2 ^ (2 * v "w3")

theorem lookup_cells (v : String → Nat) (h : Layout v) (fresh : Bool) (a b : Nat) :
    HoareLookupCells.cells (lookupValues v) fresh a b =
      ((address v a ++ residue v b) ++ products v) ++ records v fresh := by
  have hl := HoareLoop3InitCalls.lookup_layout v h
  have ha := HoareLookupWriters.state_address (lookupValues v) hl a b
  have hb := HoareLookupWriters.state_position (lookupValues v) hl a b
  have hz := HoareLookupWriters.state_above (lookupValues v) hl a b
  change ∀ j < 2 * v "w3", HoareLookupWriters.state (lookupValues v) a b
    (v "addrBase" + j) = a.testBit j at ha
  change ∀ j < v "ell" + 1, HoareLookupWriters.state (lookupValues v) a b
    (v "resBase" + 1 + 3 * j) = b.testBit j at hb
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  have one (base n : Nat) (hout : v "ppBase" ≤ base) :
      (strideWires base 1 n).map (fun q ↦ (q, HoareLookupWriters.state (lookupValues v) a b q)) =
        wordCells base 1 n 0 := by
    unfold strideWires wordCells
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply, Nat.one_mul, Nat.zero_testBit]
    rw [hz _ (by change v "ppBase" ≤ base + j; omega)]
  have ea : (strideWires (v "addrBase") 1 (2 * v "w3")).map
      (fun q ↦ (q, HoareLookupWriters.state (lookupValues v) a b q)) = address v a := by
    unfold strideWires address wordCells
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply, Nat.one_mul]
    rw [ha j (List.mem_range.mp hj)]
  have eb : (strideWires (v "resBase" + 1) 3 (v "ell" + 1)).map
      (fun q ↦ (q, HoareLookupWriters.state (lookupValues v) a b q)) = residue v b := by
    unfold strideWires residue wordCells
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply]
    rw [hb j (List.mem_range.mp hj)]
  cases fresh <;>
    simp only [HoareLookupCells.cells, HoareLookupContract.owned, Bool.false_eq_true,
      ite_false, ite_true, List.map_append, List.append_nil, records]
  all_goals simp only [show lookupValues v "addrBase" = v "addrBase" from rfl,
    show lookupValues v "a" = 2 * v "w3" from rfl,
    show lookupValues v "posBase" = v "resBase" + 1 from rfl,
    show lookupValues v "posStride" = 3 from rfl,
    show lookupValues v "W" = v "ell" + 1 from rfl,
    show lookupValues v "ppBase" = v "ppBase" from rfl,
    show lookupValues v "cb" = v "cb" from rfl]
  · rw [ea, eb, one _ _ (Nat.le_refl _)]; rfl
  · rw [ea, eb, one _ _ (Nat.le_refl _), one _ _ hpc]; rfl

theorem core_fit (v : String → Nat) (h : Layout v) (fresh : Bool) (x a b : Nat) :
    ∀ p ∈ core v fresh x a b, p.1 < v "dim" := by
  have hpp : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.product_fit
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have he : core v fresh x a b = exponent v x ++
      HoareLookupCells.cells (lookupValues v) fresh a b := by
    rw [lookup_cells v h]; simp only [core, List.append_assoc]
  rw [he]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hj := List.mem_range.mp hj
    change v "dlogBase" + 1 + 3 * j < v "dim"
    omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact HoareLookupContract.owned_lt _ (HoareLoop3InitCalls.lookup_layout v h) fresh q hq

theorem tail_avoids_copy (v : String → Nat) (h : Layout v) (fresh : Bool) (b : Nat)
    (p : Nat × Bool) (hp : p ∈ (residue v b ++ products v) ++ records v fresh) :
    ComAvoids p.1 (HoareCascadeContract.command (copyValues v)) := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  have hn := (Nat.mul_le_mul_right (v "w3") h.outer_count).trans h.dlog_windows
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  have hb : (v "resBase" ≤ p.1 ∧ p.1 < v "addrBase") ∨ v "ppBase" ≤ p.1 := by
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp <;>
        have hj := List.mem_range.mp hj
      · left; change v "resBase" ≤ v "resBase" + 1 + 3 * j ∧
          v "resBase" + 1 + 3 * j < v "addrBase"; omega
      · right; change v "ppBase" ≤ v "ppBase" + 1 * j; omega
    · cases fresh with
      | false => simp [records] at hp
      | true =>
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
        right; change v "ppBase" ≤ v "cb" + 1 * j; omega
  apply HoareCascadeContract.command_avoids <;> intro j hj <;>
    simp [copyValues] at hj ⊢ <;> omega

/-- Copy the low window, preserving the complete exponent and all lookup resources. -/
theorem copy_core (v : String → Nat) (h : Layout v) (fresh : Bool) (x a b : Nat)
    (hrow : CellStep (v "dim") (HoareCascadeContract.command (copyValues v))
      (HoareCascadeCells.cells (copyValues v) (low v x) a)
      (HoareCascadeCells.cells (copyValues v) (low v x) (xorNN (2 * v "w3") a (low v x)))) :
    CellStep (v "dim") (HoareCascadeContract.command (copyValues v))
      (core v fresh x a b) (core v fresh x (xorNN (2 * v "w3") a (low v x)) b) := by
  have hn := (Nat.mul_le_mul_right (v "w3") h.outer_count).trans h.dlog_windows
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  have ha := h.address_product
  apply extend_cells hrow (core_fit v h fresh x a b)
    (HoareCascadeCells.cells_fit _ (HoareLoop3InitCalls.copy_geometry v h) _ _)
  · intro p hp
    simp only [HoareCascadeCells.cells, copyValues, List.mem_append, List.mem_map,
      List.mem_range, Nat.one_mul] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), by
        simp [low, Nat.testBit_mod_two_pow, hj]⟩
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by simp⟩))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        have hj := List.mem_range.mp hj
        by_cases hc : j < 2 * v "w3"
        · left
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨j, List.mem_range.mpr hc, by
            simp [copyValues, low, Nat.testBit_mod_two_pow, hc]⟩
        · right
          refine ⟨List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)), ?_⟩
          apply HoareCascadeContract.command_avoids <;> intro k hk <;>
            simp [copyValues] at hk ⊢ <;> omega
      · left
        exact List.mem_append_right _ hp
    · exact Or.inr ⟨List.mem_append_right _ hp, tail_avoids_copy v h fresh b p hp⟩


#verify_clean lookup_cells
#verify_clean copy_core

end FormalRV.Audit.Gidney2025.HoareLoop3InitState
