import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CopyContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1LookupAgreement

/-!
# Address copy cells of the first loop

This module shows that the clipped copy calls establish and clear the actual lookup address while
preserving the whole exponent and any caller cells outside their two bands. `window_lt` fits the full
window into the clipped copy width, by the zero padding beyond the exponent; `parsed_cells` consumes the
source row for both parsed copy calls with their caller-derived guards; `toggle_registers` shows that a
clipped cascade toggles the complete padded address and keeps the exponent; and `parsed_registers` that
the first and last calls prepare and erase the full lookup address. No copy-input or copy-output handoff
is assumed. The strided word cells `wordCells` and the stride-3 data band `dataBand` are shared with the
third and fourth loops.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareLoop1CopyCells

open scoped Classical
open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop1CopyContract (values width copyStatement uncopyStatement)
open HoareLoop1LookupContract (LoopLayout callEnv loop_layout_of_requires)
open ResourceProof (gDefs gGadgets gL1Req)

def wordCells (base stride n x : Nat) : List (Nat × Bool) :=
  (List.range n).map (fun k ↦ (base + stride * k, x.testBit k))

/-- The stride-3 data band `q[base + 1, base + 3·len + 1)` in steps of 3 (the middle lane of an
adder rail); a word of `n = len` bits on it occupies `wordCells (base + 1) 3 n`. -/
def dataBand (base : String) (len : SExpr) : Band := .strided .q
  (.add (.var base) (.lit 1))
  (.add (.add (.var base) (.mul (.lit 3) len)) (.lit 1)) (.lit 3)

theorem mem_wordCells (base stride n x : Nat) (p : Nat × Bool) :
    p ∈ wordCells base stride n x ↔ ∃ k, k < n ∧ p = (base + stride * k, x.testBit k) := by
  simp only [wordCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

def window (v : String → Nat) (j y : Nat) := y / 2 ^ (j * v "w1") % 2 ^ v "w1"

def registers (v : String → Nat) (y a : Nat) : List (Nat × Bool) :=
  wordCells (v "expBase") 1 (v "m") y ++ wordCells (v "addrBase") 1 (v "w1") a

/-- Consequence and the existing cell frame rule retain precisely the untouched outputs. -/
theorem extend_cells {dim : Nat} {C : BaseCom dim} {L M I O : List (Nat × Bool)}
    (h : Triple (satCells dim L) C (satCells dim M))
    (hI : ∀ p ∈ I, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hin : ∀ p ∈ L, p ∈ I)
    (hout : ∀ p ∈ O, p ∈ M ∨ (p ∈ I ∧ ComAvoids p.1 C)) :
    Triple (satCells dim I) C (satCells dim O) := by
  let R := O.filter (fun p ↦ p ∉ M)
  have hr (p : Nat × Bool) (hp : p ∈ R) : p ∈ I ∧ ComAvoids p.1 C := by
    have hh := List.mem_filter.mp hp
    exact (hout p hh.1).resolve_left (of_decide_eq_true hh.2)
  intro ρ hρ
  have hm := h ρ (satCells_of_sub dim I L hI hin ρ hρ)
  have hf := satCells_frame_of_avoids R (fun p hp ↦ (hr p hp).2) ρ
    (satCells_of_sub dim I R hI (fun p hp ↦ (hr p hp).1) ρ hρ)
  apply satCells_of_sub dim (M ++ R) O ?_ ?_ _ (satCells_append hm hf)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hM p hp
    · exact hI p (hr p hp).1
  · intro p hp
    by_cases hm : p ∈ M
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa⟩)

theorem window_bit (v : String → Nat) (j y k : Nat) (hk : k < v "w1") :
    (window v j y).testBit k = y.testBit (j * v "w1" + k) := by
  simp [window, Nat.testBit_mod_two_pow, hk, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Zero padding beyond the exponent makes the full window fit the clipped copy width. -/
theorem window_lt (v : String → Nat) (j y : Nat) (hy : y < 2 ^ v "m") :
    window v j y < 2 ^ width v j := by
  have hw : window v j y < 2 ^ v "w1" := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases hn : v "w1" ≤ v "m" - j * v "w1"
  · simpa only [width, Nat.min_eq_left hn] using! hw
  · have he : window v j y % 2 ^ (v "m" - j * v "w1") = window v j y := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < v "m" - j * v "w1"
      · simp [Nat.testBit_mod_two_pow, hk]
      · have hb : (window v j y).testBit k = false := by
          by_cases hkw : k < v "w1"
          · rw [window_bit v j y k hkw]
            exact Nat.testBit_eq_false_of_lt (hy.trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))
          · exact Nat.testBit_eq_false_of_lt (hw.trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [Nat.testBit_mod_two_pow, hk, hb]
    rw [width, Nat.min_eq_right (by omega), ← he]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem registers_fit (v : String → Nat) (h : LoopLayout v) (y a : Nat) :
    ∀ p ∈ registers v y a, p.1 < v "dim" := by
  have := h.exponent_before_data
  have := h.data_before_address
  have := h.address_before_product
  have := h.product_before_records
  have := h.records_fit
  have hcb : v "cb" ≤ v "dim" := (Nat.le_add_right _ _).trans h.records_fit
  have hpp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_before_records
  intro p hp
  simp only [registers, wordCells, List.mem_append, List.mem_map, List.mem_range,
    Nat.one_mul] at hp
  rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega

/-- Both parsed copy calls consume the source row, including their caller-derived guards. -/
theorem parsed_cells (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (j : Nat) (hj : j < v "W1")
    (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 3) (callEnv v j) copyStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      (elabAt gGadgets aenv (G + 3) (callEnv v j) uncopyStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      ∀ x < 2 ^ width v j, ∀ y < 2 ^ width v j,
        Triple (satCells (v "dim") (HoareCascadeCells.cells (values v j) x y)) C
          (satCells (v "dim") (HoareCascadeCells.cells (values v j) x
            (xorNN (width v j) y x))) := by
  obtain ⟨_, C, hc, hu, rows⟩ := HoareLoop1CopyContract.copy_contract_at_iteration
    F G c v hv hr j hj aenv
  refine ⟨C, hc, hu, ?_⟩
  intro x hx y hy
  exact HoareCascadeCells.source_cells F c (values v j)
    (HoareLoop1CopyContract.geometry_at_iteration v (loop_layout_of_requires F c v hv hr) j hj)
    x y hx hy C rows

/-- A clipped cascade toggles the complete padded address and keeps the entire exponent. -/
theorem toggle_registers (v : String → Nat) (h : LoopLayout v)
    (j y a : Nat) (hj : j < v "W1") (hy : y < 2 ^ v "m")
    (C : BaseCom (v "dim")) (hC : C = HoareCascadeContract.command (values v j))
    (hrow : Triple (satCells (v "dim") (HoareCascadeCells.cells (values v j)
      (window v j y) (a % 2 ^ width v j))) C
      (satCells (v "dim") (HoareCascadeCells.cells (values v j) (window v j y)
        (xorNN (width v j) (a % 2 ^ width v j) (window v j y))))) :
    Triple (satCells (v "dim") (registers v y a)) C
      (satCells (v "dim") (registers v y (xorNN (v "w1") a (window v j y)))) := by
  have hg := HoareLoop1CopyContract.geometry_at_iteration v h j hj
  have hn := Nat.min_le_left (v "w1") (v "m" - j * v "w1")
  have hm := Nat.min_le_right (v "w1") (v "m" - j * v "w1")
  change width v j ≤ v "w1" at hn
  change width v j ≤ v "m" - j * v "w1" at hm
  have he := h.exponent_before_data
  have hd := h.data_before_address
  have ha := h.address_before_product
  apply extend_cells hrow (registers_fit v h y a) (HoareCascadeCells.cells_fit _ hg _ _)
  · intro p hp
    simp only [HoareCascadeCells.cells, values, List.mem_append, List.mem_map,
      List.mem_range, Nat.one_mul] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨j * v "w1" + k, List.mem_range.mpr (by omega), ?_⟩
      simp [Nat.add_assoc, window_bit v j y k (by omega)]
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
      simp [Nat.testBit_mod_two_pow, hk]
  · intro p hp
    simp only [registers, wordCells, List.mem_append, List.mem_map, List.mem_range,
      Nat.one_mul] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases hc : j * v "w1" ≤ k ∧ k < j * v "w1" + width v j
      · left
        apply List.mem_append_left
        apply List.mem_map.mpr
        refine ⟨k - j * v "w1", List.mem_range.mpr (by change _ < width v j; omega), ?_⟩
        simp [values, window_bit v j y (k - j * v "w1") (by omega),
          Nat.add_sub_of_le hc.1, Nat.add_assoc]
      · right
        refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp⟩), ?_⟩
        rw [hC]
        apply HoareCascadeContract.command_avoids <;> intro i hi <;>
          simp only [values, Nat.one_mul] at hi ⊢ <;> omega
    · by_cases hk' : k < width v j
      · left
        apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨k, List.mem_range.mpr hk', ?_⟩
        simp only [values, Nat.one_mul]
        congr 1
        rw [testBit_xorNN _ _ _ _ hk', testBit_xorNN _ _ _ _ hk,
          Nat.testBit_mod_two_pow, decide_eq_true hk', Bool.true_and]
      · right
        have hw : (window v j y).testBit k = false :=
          Nat.testBit_eq_false_of_lt ((window_lt v j y hy).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have hb : (xorNN (v "w1") a (window v j y)).testBit k = a.testBit k := by
          simp [testBit_xorNN _ _ _ _ hk, hw]
        refine ⟨?_, ?_⟩
        · rw [hb]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp⟩)
        · rw [hC]
          apply HoareCascadeContract.command_avoids <;> intro i hi <;>
            simp only [values, Nat.one_mul] at hi ⊢ <;> omega

theorem xor_self (n x : Nat) : xorNN n x x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simp [testBit_xorNN _ _ _ _ hk]
  · have hb : (xorNN n x x).testBit k = false :=
      Nat.testBit_eq_false_of_lt ((xorNN_lt n x x).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hb]

/-- The first and last actual calls respectively prepare and erase the full lookup address.
The whole exponent is retained; no copy-input or copy-output handoff is assumed. -/
theorem parsed_registers (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (j : Nat) (hj : j < v "W1")
    (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 3) (callEnv v j) copyStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      (elabAt gGadgets aenv (G + 3) (callEnv v j) uncopyStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      ∀ y < 2 ^ v "m",
        Triple (satCells (v "dim") (registers v y 0)) C
          (satCells (v "dim") (registers v y (window v j y))) ∧
        Triple (satCells (v "dim") (registers v y (window v j y))) C
          (satCells (v "dim") (registers v y 0)) := by
  obtain ⟨C, hc, hu, rows⟩ := parsed_cells F G c v hv hr j hj aenv
  have hl : (elabAt gGadgets aenv (G + 3) (callEnv v j) copyStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 =
        some (HoareCascadeContract.command (values v j)) := by
    rw [HoareLoop1CopyContract.parsed_copy]
    exact HoareCascadeContract.call_lower G (values v j) aenv (callEnv v j) _
      (HoareLoop1CopyContract.argument_values v j aenv)
  have he := Option.some.inj (hc.symm.trans hl)
  refine ⟨C, hc, hu, ?_⟩
  intro y hy
  have h := loop_layout_of_requires F c v hv hr
  have hw := window_lt v j y hy
  have ht (a : Nat) := toggle_registers v h j y a hj hy C he
    (rows _ hw _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
  have hfirst := ht 0
  rw [HoareLoop1LookupAgreement.xor_zero_bounded (v "w1") (window v j y)
    (Nat.mod_lt _ (Nat.two_pow_pos _))] at hfirst
  have hlast := ht (window v j y)
  rw [xor_self] at hlast
  exact ⟨hfirst, hlast⟩

#verify_clean extend_cells
#verify_clean window_lt
#verify_clean parsed_cells
#verify_clean toggle_registers
#verify_clean parsed_registers

end FormalRV.Audit.Gidney2025.HoareLoop1CopyCells
