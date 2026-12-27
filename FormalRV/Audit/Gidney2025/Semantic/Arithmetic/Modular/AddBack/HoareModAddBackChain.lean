import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCaller
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.FlagRelease

/-!
# Add-back chain: copy the wrap bit, conditional add, release

This module composes the add-back: it copies the wrap bit, consumes the conditional-adder source contract,
and releases the copied bit into its separate fresh persistent record. It states the `Layout`, data and
records, the input and output assertions and the wrap bit (`wrap`, `result`, with
`result_encoded_subtraction` and `result_encoded_subtraction_mod`), the steps `copy_cells` and
`release_cells`, and the composite `command` with `sequence`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackChain

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Examples.MeasAdder FormalRV.Examples.MeasAdder.Spec
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open HoareAddNoCarry
open ModAddBackRow (flagW releaseCell)

structure Layout (dim bits cb rOff : Nat) : Prop where
  width : 1 ≤ bits
  records_after : 3*(bits+2) ≤ cb
  persistent_after : bits ≤ rOff
  records_fit : cb+rOff+1 ≤ dim

theorem Layout.child {dim bits cb rOff : Nat} (h : Layout dim bits cb rOff) :
    HoareConstAddChain.Layout true dim (bits+1) cb (flagW bits) := by
  obtain ⟨hw, ha, hp, hf⟩ := h
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro _; unfold flagW; omega

def data (bits b : Nat) := dataCells (bits+1) 0 b
def records (bits cb rOff : Nat) := zeroBandCells cb bits ++ [(cb+rOff, false)]
def input (bits cb rOff b : Nat) := (flagW bits, false) :: (data bits b ++ records bits cb rOff)
def output (bits b : Nat) := (flagW bits, false) :: data bits b
def wrap (bits b : Nat) : Nat := if b.testBit bits then 1 else 0
def result (bits p b : Nat) := (b+wrap bits b*p)%2^(bits+1)

/-- Subtract the modular negative of a contribution, then add the modulus back
on underflow. The result is the unwrapped sum when the source budget admits it. -/
theorem result_encoded_subtraction (bits p acc x : Nat)
    (hp : p ≤ 2 ^ bits) (hx : acc + x < p) :
    result bits p
      ((acc + (if x = 0 then 0 else 2 ^ (bits + 1) - p + x)) % 2 ^ (bits + 1)) =
      acc + x := by
  unfold result wrap
  have hpow : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ]; omega
  by_cases hz : x = 0
  · subst x
    have ha : acc < 2 ^ bits := by omega
    have ha' : acc < 2 ^ (bits + 1) := by omega
    simp [Nat.mod_eq_of_lt ha', Nat.testBit_eq_false_of_lt ha]
  · have hraw : acc + (2 ^ (bits + 1) - p + x) < 2 ^ (bits + 1) := by omega
    have hh : 2 ^ bits ≤ acc + (2 ^ (bits + 1) - p + x) := by omega
    have hdiv : (acc + (2 ^ (bits + 1) - p + x)) / 2 ^ bits = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hbit : (acc + (2 ^ (bits + 1) - p + x)).testBit bits = true := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    simp only [hz, ite_false, Nat.mod_eq_of_lt hraw, hbit, ite_true, one_mul]
    have he : acc + (2 ^ (bits + 1) - p + x) + p = 2 ^ (bits + 1) + (acc + x) := by omega
    rw [he, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show acc + x < 2 ^ (bits + 1) by omega)]

#verify_clean result_encoded_subtraction

/-- The same subtraction and fixup implement modular addition, including wraparound. -/
theorem result_encoded_subtraction_mod (bits p acc x : Nat)
    (hp : p ≤ 2 ^ bits) (ha : acc < p) (hx : x < p) :
    result bits p
      ((acc + (if x = 0 then 0 else 2 ^ (bits + 1) - p + x)) % 2 ^ (bits + 1)) =
      (acc + x) % p := by
  by_cases hs : acc + x < p
  · simpa only [Nat.mod_eq_of_lt hs] using! result_encoded_subtraction bits p acc x hp hs
  · unfold result wrap
    have hn : x ≠ 0 := by omega
    have hpow : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ]; omega
    have hl : acc + x - p < p := by omega
    have hl' : acc + x - p < 2 ^ bits := by omega
    have hl'' : acc + x - p < 2 ^ (bits + 1) := by omega
    have he : acc + (2 ^ (bits + 1) - p + x) = 2 ^ (bits + 1) + (acc + x - p) := by omega
    have hb : (acc + (2 ^ (bits + 1) - p + x)) % 2 ^ (bits + 1) = acc + x - p := by
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt hl'']
    simp only [hn, ite_false, hb, Nat.testBit_eq_false_of_lt hl', Bool.false_eq_true, zero_mul, add_zero]
    rw [Nat.mod_eq_of_lt hl'', Nat.mod_eq_sub_mod (by omega : acc + x ≥ p),
      Nat.mod_eq_of_lt hl]

#verify_clean result_encoded_subtraction_mod


theorem data_fit (dim bits cb rOff b : Nat) (h : Layout dim bits cb rOff) :
    ∀ p ∈ data bits b, p.1 < dim := by
  intro p hp
  have := dataCells_bound _ _ _ p hp
  have := h.records_after; have := h.records_fit; omega

theorem input_fit (dim bits cb rOff b : Nat) (h : Layout dim bits cb rOff) :
    ∀ p ∈ input bits cb rOff b, p.1 < dim := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · have := h.records_after; have := h.records_fit; unfold flagW; dsimp; omega
  rcases List.mem_append.mp hp with hp | hp
  · exact data_fit _ _ _ _ _ h p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    have := h.persistent_after; have := h.records_fit; omega
  · have hp' : p = (cb+rOff, false) := by simpa using! hp
    subst p; have := h.records_fit; dsimp; omega

/-- A copied classical bit retains every other cell of the current caller assertion. -/
theorem copy_cells (dim q flag : Nat) (b : Bool) (L : List (Nat × Bool))
    (hq : q < dim) (hf : flag < dim) (hne : q ≠ flag)
    (hL : ∀ p ∈ L, p.1 < dim) (hflag : ∀ p ∈ L, p.1 ≠ flag) (hbit : (q,b) ∈ L) :
    CellStep dim (Com.embedU (BaseUCom.CNOT q flag))
      ((flag,false)::L) ((flag,b)::L) := by
  apply triple_of_basis_support
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hf
    · exact hL p hp
  intro f hmeet
  change satCells dim _ (c_eval _ (pureOf dim f))
  rw [ma_cx_chan dim q flag hq hf hne f]
  have hb := hmeet (q,b) (List.mem_cons_of_mem _ hbit)
  have hz := hmeet (flag,false) (List.mem_cons_self)
  have hout : ∀ p ∈ (flag,b)::L, cxA q flag f p.1 = p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · change update f flag (xor (f flag) (f q)) flag = b
      rw [update_eq, hz, hb, Bool.false_xor]
    · change update f flag (xor (f flag) (f q)) p.1 = p.2
      rw [update_neq _ _ _ _ (hflag p hp)]
      exact hmeet p (List.mem_cons_of_mem _ hp)
  exact satCells_outerOf _ (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hf
    · exact hL p hp) _ _ hout hout

/-- The existing release mixture proves cleanup while retaining the data assertion. -/
theorem release_cells (dim flag slot : Nat) (b : Bool) (L : List (Nat × Bool))
    (hf : flag < dim) (hs : slot < dim) (hfs : flag ≠ slot)
    (hL : ∀ p ∈ L, p.1 < dim)
    (hflag : ∀ p ∈ L, p.1 ≠ flag) (hslot : ∀ p ∈ L, p.1 ≠ slot) :
    CellStep dim (releaseCell dim flag slot) (((flag,b)::L) ++ [(slot,false)])
      ((flag,false)::L) := by
  apply triple_of_basis_support
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | hp) | rfl
    · exact hf
    · exact hL p hp
    · exact hs
  intro f hmeet
  change satCells dim _ (c_eval _ (pureOf dim f))
  rw [ModAddBackRow.MxLC_release dim flag slot hf hs hfs f (by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using! hmeet (slot,false) (List.mem_append_right _ (List.mem_cons_self)))]
  apply (FormalRV.QParamSpec.MeasFrame.satCells_bandMix_iff dim slot 1 _ (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hf
    · exact hL p hp) (by
      intro p hp i hi
      have hi0 : i = 0 := by omega
      subst i; simp only [Nat.add_zero]
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hfs
      · exact hslot p hp) _).mpr
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact update_eq _ _ _
  · change update f flag false p.1 = p.2
    rw [update_neq _ _ _ _ (hflag p hp)]
    exact hmeet p (List.mem_append_left _ (List.mem_cons_of_mem _ hp))

noncomputable def command (dim bits p cb rOff : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (3*bits+1) (flagW bits)))
    (Com.useq (HoareConstAddChain.command true dim (bits+1) cb p (flagW bits))
      (releaseCell dim (flagW bits) (cb+rOff)))

/-- Both intermediate state handoffs are supplied; the persistent record stays fresh until release. -/
theorem sequence (dim bits p cb rOff b : Nat) (c : Ctx) (h : Layout dim bits cb rOff)
    (hb : b < 2^(bits+1)) :
    CellStep dim (command dim bits p cb rOff) (input bits cb rOff b)
      (output bits (result bits p b)) := by
  have hd := h.records_after
  have hp := h.persistent_after
  have hr := h.records_fit
  have hf : flagW bits < cb := by unfold flagW; omega
  have hfit := input_fit dim bits cb rOff b h
  have hcopy := copy_cells dim (3*bits+1) (flagW bits) (b.testBit bits)
    (data bits b ++ records bits cb rOff) (by omega) (by omega)
    (by unfold flagW; omega)
    (by intro p hp; exact hfit p (List.mem_cons_of_mem _ hp)) (by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · have := dataCells_bound _ _ _ p hp; unfold flagW; omega
      · rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp; omega
        · have hp' : p = (cb+rOff,false) := by simpa using! hp
          subst p; dsimp; omega) (by
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨bits, List.mem_range.mpr (by omega), rfl⟩)
  have hw : (wrap bits b).testBit 0 = b.testBit bits := by
    unfold wrap; cases b.testBit bits <;> decide
  have hcall := HoareConstAddCaller.source_cells dim (bits+1) cb p (flagW bits)
    (wrap bits b) b c h.child (by unfold flagW; omega) (by unfold wrap; split <;> omega) hb
  simp only [HoareConstAddChain.state, HoareConstAddChain.tail, HoarePrepCallCells.flags,
    ite_true, Bool.false_eq_true, ite_false, List.append_nil, List.singleton_append,
    HoareConstAddChain.read_rail, hw, Nat.add_sub_cancel, List.append_assoc] at hcall
  have hcall' : CellStep dim (HoareConstAddChain.command true dim (bits+1) cb p (flagW bits))
      (((flagW bits,b.testBit bits)::data bits b) ++ zeroBandCells cb bits)
      ((flagW bits,b.testBit bits)::data bits (result bits p b)) := by
    simpa only [data, dataCells, result, List.cons_append, List.append_assoc] using! hcall
  have hframe := HoareConstAddCaller.frame dim (bits+1) cb p (flagW bits)
    [(cb+rOff,false)] h.child (by simpa using! (show cb+rOff < dim by omega))
    (by intro q hq; have hq' : q = (cb+rOff,false) := by simpa using! hq
        subst q; dsimp; omega)
    (by intro q hq i hi; have hq' : q = (cb+rOff,false) := by simpa using! hq
        subst q; dsimp; omega)
  simp only [Nat.add_sub_cancel] at hframe
  have hmid : CellStep dim (HoareConstAddChain.command true dim (bits+1) cb p (flagW bits))
      ((flagW bits,b.testBit bits)::(data bits b ++ records bits cb rOff))
      (((flagW bits,b.testBit bits)::data bits (result bits p b)) ++ [(cb+rOff,false)]) := by
    intro ρ hρ
    have hfit' : ∀ q ∈ (flagW bits,b.testBit bits)::(data bits b ++ records bits cb rOff),
        q.1 < dim := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lt_trans hf (by omega)
      · exact hfit q (List.mem_cons_of_mem _ hq)
    apply satCells_append
    · apply hcall' ρ
      apply satCells_of_sub _ _ _ hfit' _ ρ hρ
      intro q hq
      simpa only [records, List.mem_append, List.mem_cons, or_assoc] using!
        (Or.inl hq : q ∈ ((flagW bits,b.testBit bits)::data bits b) ++ zeroBandCells cb bits ∨
          q ∈ [(cb+rOff,false)])
    · apply hframe ρ
      apply satCells_of_sub _ _ _ hfit' _ ρ hρ
      intro q hq
      simp only [List.mem_append] at hq
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append.mpr hq.symm))
  have hrelease := release_cells dim (flagW bits) (cb+rOff) (b.testBit bits)
    (data bits (result bits p b)) (by omega) (by omega) (by omega)
    (data_fit _ _ _ _ _ h)
    (by intro q hq; have := dataCells_bound _ _ _ q hq; unfold flagW; omega)
    (by intro q hq; have := dataCells_bound _ _ _ q hq; omega)
  exact Triple.seq hcopy (Triple.seq hmid hrelease)

#verify_clean sequence

end FormalRV.Audit.Gidney2025.HoareModAddBackChain
