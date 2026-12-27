import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StateCore
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Input

/-!
# Third-loop inner-loop state

The inner-loop state retains complete controls and residue padding, the arithmetic helper, and precisely the
still-fresh local and persistent records. `window`, `stable`, `future` and `inner` define the state's pieces;
`residue_window` shows that each fixed-width residue copy sees zero padding above the logical word, and
`stable_consistent` that the stable cells are consistent.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InnerState

open scoped Classical
open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail
open HoareLoop3Layout (Layout values stepBase slot localEnd stepSize)
open HoareLoop3InitState (core exponent residue address products)
open HoareLoop3InitFrame (padding zeros mem_zeros)
open HoareLoop1CopyCells (wordCells)

def window (w j x : Nat) := x / 2 ^ (j * w) % 2 ^ w
noncomputable def stable (v : String → Nat) (x r : Nat) := core v false x 0 r ++ padding v
def persistentEnd (v : String → Nat) := v "recBase" + (v "W3a" - 2) * v "W3b"
def future (v : String → Nat) (j k : Nat) :=
  zeros (stepBase v j k) (localEnd v) ++ zeros (slot v j k) (persistentEnd v)
noncomputable def inner (v : String → Nat) (j k x r b : Nat) :=
  (stable v x r ++ HoareLoop3State.data v b) ++ future v j k

theorem window_bit (w j x i : Nat) (hi : i < w) :
    (window w j x).testBit i = x.testBit (j * w + i) := by
  simp [window, Nat.testBit_mod_two_pow, hi, Nat.testBit_div_two_pow, Nat.add_comm]

theorem stable_shape (v : String → Nat) (x r : Nat) : stable v x r =
    ((exponent v x ++ address v 0) ++ (residue v r ++ products v)) ++ padding v := by
  simp only [stable, core, HoareLoop3InitState.records, Bool.false_eq_true,
    ite_false, List.append_nil]

theorem stable_fit (v : String → Nat) (h : Layout v) (x r : Nat) :
    ∀ p ∈ stable v x r, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact HoareLoop3InitState.core_fit v h false x 0 r p hp
  · have hm := (List.mem_filter.mp hp).1
    have hm := (mem_zeros _ _ _).mp hm
    have hh := h.helper_address; have ha := h.address_product
    have hf : v "ppBase" ≤ v "dim" := (Nat.le_add_right _ _).trans h.product_fit
    omega

theorem stable_geometry (v : String → Nat) (h : Layout v) (x r : Nat)
    (p : Nat × Bool) (hp : p ∈ stable v x r) :
    p.1 < v "cb" ∧ (p.1 < v "helpBase" ∨ v "addrBase" ≤ p.1) := by
  have hd := h.dlog_residue; have hr := h.residue_helper
  have hh := h.helper_address; have ha := h.address_product
  have hc := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hc
  rw [stable_shape] at hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_append, exponent, address, residue, products, wordCells,
      List.mem_map, List.mem_range, Nat.one_mul] at hp
    rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    all_goals dsimp; constructor <;> omega
  · have hz := (mem_zeros _ _ _).mp (List.mem_filter.mp hp).1
    exact ⟨by omega, Or.inl hz.2.1⟩

/-- Each fixed-width residue copy sees zero padding above the logical word. -/
theorem residue_window (v : String → Nat) (h : Layout v) (x r k : Nat)
    (hr : r < 2 ^ (v "ell" + 1)) (hk : k < v "W3b") :
    ∀ p ∈ wordCells (v "resBase" + 3 * (k * v "w3") + 1) 3 (v "w3")
      (window (v "w3") k r), p ∈ stable v x r := by
  have hpad := h.padded_residue
  have hki := Nat.mul_le_mul_right (v "w3") (Nat.succ_le_of_lt hk)
  simp only [Nat.succ_mul] at hki
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi := List.mem_range.mp hi
  rw [window_bit _ _ _ _ hi]
  by_cases hb : k * v "w3" + i < v "ell" + 1
  · rw [stable_shape]
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨k * v "w3" + i, List.mem_range.mpr hb, by
      simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]⟩
  · have hz : r.testBit (k * v "w3" + i) = false := Nat.testBit_eq_false_of_lt
      (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hz]
    apply List.mem_append_right
    apply List.mem_filter.mpr
    constructor
    · rw [mem_zeros]
      exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩
    · simp only [decide_eq_true_eq, strideWires, List.mem_map, List.mem_range,
        not_exists, not_and]
      intro q hq he
      omega

theorem exponent_window (v : String → Nat) (h : Layout v) (x r j : Nat)
    (hj : j < v "W3a") :
    ∀ p ∈ wordCells (v "dlogBase" + 3 * (j * v "w3") + 1) 3 (v "w3")
      (window (v "w3") j x), p ∈ stable v x r := by
  have hjw := (Nat.mul_le_mul_right (v "w3") (Nat.succ_le_of_lt hj)).trans h.dlog_windows
  simp only [Nat.succ_mul] at hjw
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi := List.mem_range.mp hi
  rw [window_bit _ _ _ _ hi, stable_shape]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨j * v "w3" + i, List.mem_range.mpr (by omega), by
    simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]⟩

theorem rider_subset (v : String → Nat) (h : Layout v) (j k x r : Nat)
    (hj : j < v "W3a") (hk : k < v "W3b") (hr : r < 2 ^ (v "ell" + 1)) :
    ∀ p ∈ HoareLoop3State.rider (values v j k)
      (window (v "w3") j x) (window (v "w3") k r) 0, p ∈ stable v x r := by
  intro p hp
  change p ∈ ((wordCells (v "dlogBase" + 3 * (j * v "w3") + 1) 3 (v "w3")
    (window (v "w3") j x) ++ wordCells (v "resBase" + 3 * (k * v "w3") + 1) 3 (v "w3")
      (window (v "w3") k r)) ++ address v 0) ++
      zeroBandCells (v "ppBase") (2 ^ (2 * v "w3")) at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact (List.mem_append.mp hp).elim (exponent_window v h x r j hj p)
        (residue_window v h x r k hr hk p)
    · rw [stable_shape]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
  · have hz : p ∈ products v := by
      simpa only [products, wordCells, zeroBandCells, Nat.one_mul, Nat.zero_testBit] using! hp
    rw [stable_shape]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hz))

theorem stable_consistent (v : String → Nat) (h : Layout v) (x r : Nat) :
    Consistent (stable v x r) := by
  have hd := h.dlog_residue; have hr := h.residue_helper
  have hh := h.helper_address; have ha := h.address_product
  let Z := address v 0 ++ products v ++ padding v
  have zbits (p : Nat × Bool) (hp : p ∈ Z) : p.2 = false := by
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp <;> exact Nat.zero_testBit i
    · exact ((mem_zeros _ _ _).mp (List.mem_filter.mp hp).1).2.2
  have zafter (p : Nat × Bool) (hp : p ∈ Z) : v "resBase" ≤ p.1 := by
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp <;> dsimp <;> omega
    · exact ((mem_zeros _ _ _).mp (List.mem_filter.mp hp).1).1
  have zoff (p : Nat × Bool) (hp : p ∈ Z) (i : Nat) (hi : i < v "ell" + 1) :
      p.1 ≠ v "resBase" + 1 + 3 * i := by
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp <;> dsimp <;> omega
    · have hn := of_decide_eq_true (List.mem_filter.mp hp).2
      exact fun he ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩)
  have classify (p : Nat × Bool) : p ∈ stable v x r ↔
      p ∈ exponent v x ∨ p ∈ residue v r ∨ p ∈ Z := by
    rw [stable_shape]
    simp only [Z, List.mem_append]
    tauto
  intro p hp q hq he
  rw [classify] at hp hq
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hij : i = j := by dsimp at he; omega
    rw [hij]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi; dsimp at he; omega
  · have hz := zafter q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi := List.mem_range.mp hi; dsimp at he; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj := List.mem_range.mp hj; dsimp at he; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hij : i = j := by dsimp at he; omega
    rw [hij]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact False.elim (zoff q hq i (List.mem_range.mp hi) he.symm)
  · have hz := zafter p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi; dsimp at he; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact False.elim (zoff p hp i (List.mem_range.mp hi) he)
  · exact (zbits p hp).trans (zbits q hq).symm

#verify_clean residue_window
#verify_clean rider_subset
#verify_clean stable_consistent

end FormalRV.Audit.Gidney2025.HoareLoop3InnerState
