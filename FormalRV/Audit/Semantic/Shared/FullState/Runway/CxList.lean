import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwMath

/-!
# CX gate lists with distinct targets, as word maps

This module models a list of CX gates with pairwise distinct targets that never hit a source as a
map on words: `cxStep` applies one CX and `cxList` applies a list left to right. `testBit_cxStep`
and `testBit_cxList` say that each target flips by its source while sources stay untouched, and
`cxList_append` splits a concatenated list.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Runway

/-- one CX, as a word map -/
def cxStep (s t w : Nat) : Nat := if w.testBit s then w ^^^ 2 ^ t else w

/-- the gates of a list, applied left to right -/
def cxList (gs : List (Nat × Nat)) (w : Nat) : Nat := gs.foldl (fun x g ↦ cxStep g.1 g.2 x) w

theorem testBit_cxStep (s t w q : Nat) :
    (cxStep s t w).testBit q = xor (w.testBit q) (decide (q = t) && w.testBit s) := by
  unfold cxStep
  by_cases hs : w.testBit s
  · rw [ite_eq_left hs, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hq : q = t
    · subst hq; simp [hs]
    · simp [hq, Ne.symm hq]
  · simp [hs]

/-- the list's word: each target flips by its source, sources untouched -/
theorem testBit_cxList : ∀ (gs : List (Nat × Nat)) (w : Nat),
    (∀ g ∈ gs, ∀ g' ∈ gs, g.1 ≠ g'.2) → (gs.map Prod.snd).Nodup → ∀ q,
      (cxList gs w).testBit q =
        xor (w.testBit q) (decide (∃ g ∈ gs, q = g.2 ∧ w.testBit g.1 = true))
  | [], w, _, _, q => by simp [cxList]
  | g :: gs, w, hsep, hnd, q => by
    have hnd' : (gs.map Prod.snd).Nodup := (List.nodup_cons.mp hnd).2
    have hnot : g.2 ∉ gs.map Prod.snd := (List.nodup_cons.mp hnd).1
    have hsep' : ∀ a ∈ gs, ∀ b ∈ gs, a.1 ≠ b.2 := fun a ha b hb ↦
      hsep a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have ih := testBit_cxList gs (cxStep g.1 g.2 w) hsep' hnd' q
    have hsrc : ∀ a ∈ gs, (cxStep g.1 g.2 w).testBit a.1 = w.testBit a.1 := fun a ha ↦ by
      rw [testBit_cxStep, decide_eq_false (hsep a (List.mem_cons_of_mem _ ha) g
        (List.mem_cons_self ..)), Bool.false_and, Bool.xor_false]
    show (cxList gs (cxStep g.1 g.2 w)).testBit q = _
    rw [ih, testBit_cxStep]
    have hex : (∃ a ∈ gs, q = a.2 ∧ (cxStep g.1 g.2 w).testBit a.1 = true) ↔
        (∃ a ∈ gs, q = a.2 ∧ w.testBit a.1 = true) := by
      constructor
      · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, ha, h1, by rwa [hsrc a ha] at h2⟩
      · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, ha, h1, by rwa [hsrc a ha]⟩
    rw [decide_eq_decide.mpr hex]
    by_cases hq : q = g.2
    · have hno : ¬ ∃ a ∈ gs, q = a.2 ∧ w.testBit a.1 = true := by
        rintro ⟨a, ha, h1, _⟩
        exact hnot (List.mem_map.mpr ⟨a, ha, by rw [← h1, hq]⟩)
      have hyes : (∃ a ∈ g :: gs, q = a.2 ∧ w.testBit a.1 = true) ↔ w.testBit g.1 = true := by
        constructor
        · rintro ⟨a, ha, h1, h2⟩
          rcases List.mem_cons.mp ha with rfl | ha
          · exact h2
          · exact absurd ⟨a, ha, h1, h2⟩ hno
        · intro h; exact ⟨g, List.mem_cons_self .., hq, h⟩
      have hd : decide (∃ a ∈ g :: gs, q = a.2 ∧ w.testBit a.1 = true) = w.testBit g.1 := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hyes
      rw [decide_eq_false hno, hd, decide_eq_true hq, Bool.true_and, Bool.xor_false]
    · have heq : (∃ a ∈ g :: gs, q = a.2 ∧ w.testBit a.1 = true) ↔
          (∃ a ∈ gs, q = a.2 ∧ w.testBit a.1 = true) := by
        constructor
        · rintro ⟨a, ha, h1, h2⟩
          rcases List.mem_cons.mp ha with rfl | ha
          · exact absurd h1 hq
          · exact ⟨a, ha, h1, h2⟩
        · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, List.mem_cons_of_mem _ ha, h1, h2⟩
      rw [decide_eq_decide.mpr heq, decide_eq_false hq, Bool.false_and, Bool.xor_false]

theorem cxList_append (gs hs : List (Nat × Nat)) (w : Nat) :
    cxList (gs ++ hs) w = cxList hs (cxList gs w) := by
  simp [cxList, List.foldl_append]

end FormalRV.Audit.Shared.Runway

#verify_clean FormalRV.Audit.Shared.Runway.testBit_cxList
