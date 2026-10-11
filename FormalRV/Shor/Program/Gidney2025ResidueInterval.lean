/-
  FormalRV.Shor.Program.Gidney2025ResidueInterval: cyclic intervals of residues, and how far two
  of them are apart as sets.

  `cycInterval T W a` is the set `{(s + a) mod T : s < W}`: the values a masked accumulator word
  takes when the mask value `s` runs over `[0, W)` and the rest of the word is `a`. An interval no
  longer than the modulus lists its points once (`cycInterval_injOn`, `card_cycInterval`). Two
  intervals of one length whose starts are at cyclic distance `devNum T a b`
  (`Gidney2025ResidueDistance`) differ in at most twice that many points
  (`card_symmDiff_cycInterval_le`); the length of the interval plays no part in that bound.

  Pure finite-set arithmetic: no program object and no state vector appears here. Used by the
  masked-state distance of the Gidney 2025 audit (finding S2, stage 6, theorem T5).
-/
import Mathlib.Tactic
import Mathlib.Data.Finset.SymmDiff
import FormalRV.Shor.Program.Gidney2025ResidueDistance
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.Program.Gidney2025Residue

open Finset
open scoped symmDiff

/-- The cyclic interval of `W` consecutive residues modulo `T` that starts at `a`. -/
def cycInterval (T W a : ℕ) : Finset ℕ := (range W).image fun s => (s + a) % T

theorem mem_cycInterval (T W a e : ℕ) :
    e ∈ cycInterval T W a ↔ ∃ s < W, (s + a) % T = e := by
  simp [cycInterval]

/-- An interval no longer than the modulus lists its points without repetition. -/
theorem cycInterval_injOn (T W a : ℕ) (hW : W ≤ T) :
    Set.InjOn (fun s => (s + a) % T) (range W : Set ℕ) := by
  intro s hs s' hs' h
  have hs1 : s < W := by simpa using hs
  have hs2 : s' < W := by simpa using hs'
  have h' : (s + a) % T = (s' + a) % T := h
  have hm : s % T = s' % T := Nat.ModEq.add_right_cancel' a h'
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm

theorem card_cycInterval (T W a : ℕ) (hW : W ≤ T) : (cycInterval T W a).card = W := by
  rw [cycInterval, card_image_of_injOn (cycInterval_injOn T W a hW), card_range]

/-- The images of two sets under one map differ in no more points than the sets do. -/
theorem card_image_symmDiff_le {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (s t : Finset α) : (s.image f ∆ t.image f).card ≤ (s ∆ t).card := by
  refine (card_le_card ?_).trans (card_image_le (s := s ∆ t) (f := f))
  intro y hy
  simp only [mem_symmDiff, mem_image] at hy ⊢
  rcases hy with ⟨⟨a, ha, rfl⟩, hn⟩ | ⟨⟨a, ha, rfl⟩, hn⟩
  · exact ⟨a, Or.inl ⟨ha, fun hb => hn ⟨a, hb, rfl⟩⟩, rfl⟩
  · exact ⟨a, Or.inr ⟨ha, fun hb => hn ⟨a, hb, rfl⟩⟩, rfl⟩

/-- An interval that starts `d` further is the image of the index window `[d, W + d)`. -/
theorem cycInterval_shift (T W a b d : ℕ) (h : a % T = (d + b) % T) :
    cycInterval T W a = (Ico d (W + d)).image fun s => (s + b) % T := by
  ext e
  simp only [cycInterval, mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + d, ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_assoc, Nat.add_mod, ← h, ← Nat.add_mod]
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨s - d, by omega, ?_⟩
    rw [Nat.add_mod, h, ← Nat.add_mod]
    congr 1
    omega

/-- Two intervals of one length whose starts differ by `d` modulo `T` differ in at most `2*d`
points. -/
theorem card_symmDiff_cycInterval_of_shift (T W a b d : ℕ) (h : a % T = (d + b) % T) :
    (cycInterval T W a ∆ cycInterval T W b).card ≤ 2 * d := by
  have hb : cycInterval T W b = (Ico 0 W).image fun s => (s + b) % T := by
    rw [cycInterval, range_eq_Ico]
  rw [cycInterval_shift T W a b d h, hb]
  refine (card_image_symmDiff_le _ _ _).trans ?_
  have hsub : Ico d (W + d) ∆ Ico 0 W ⊆ Ico 0 d ∪ Ico W (W + d) := by
    intro s hs
    simp only [mem_symmDiff, mem_Ico, mem_union] at hs ⊢
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  simp only [Nat.card_Ico]
  omega

/-- ★ **The cyclic-interval lemma.** Two cyclic intervals of the same length modulo `T` whose
starts are at cyclic distance `devNum T a b` differ in at most twice that many points. -/
theorem card_symmDiff_cycInterval_le (T W a b : ℕ) (hT : 0 < T) :
    (cycInterval T W a ∆ cycInterval T W b).card ≤ 2 * devNum T a b := by
  have key : ∀ x y : ℕ, x % T = ((x % T + T - y % T) % T + y) % T := by
    intro x y
    have hy : y % T < T := Nat.mod_lt y hT
    have hx : x % T < T := Nat.mod_lt x hT
    have e : x % T + T - y % T + y % T = x % T + T := by omega
    rw [← Nat.add_mod_mod ((x % T + T - y % T) % T) y T, Nat.mod_add_mod, e, Nat.add_mod_right,
      Nat.mod_mod]
  unfold devNum
  simp only
  rcases le_total ((a % T + T - b % T) % T) ((b % T + T - a % T) % T) with hle | hle
  · rw [min_eq_left hle]
    exact card_symmDiff_cycInterval_of_shift T W a b _ (key a b)
  · rw [min_eq_right hle, symmDiff_comm]
    exact card_symmDiff_cycInterval_of_shift T W b a _ (key b a)

#verify_clean cycInterval_injOn
#verify_clean card_cycInterval
#verify_clean card_image_symmDiff_le
#verify_clean card_symmDiff_cycInterval_of_shift
#verify_clean card_symmDiff_cycInterval_le

end FormalRV.Shor.Program.Gidney2025Residue
