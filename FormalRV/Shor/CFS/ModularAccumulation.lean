/-
  FormalRV.Shor.CFS.ModularAccumulation — **the modular-accumulation law that loop1 and loop4 both
  are.**

  ## Why this is the right abstraction

  Two of the frozen Gidney-2025 program's four loops have the SAME shape: fold a list, adding a
  table lookup into an accumulator modulo a fixed modulus.

    * `pyLoop1` (`Gidney2025Direct.lean:2155`) — `(x + lookup1 …) % 2^D`, and `lookup1` (`:508`)
      is itself such a fold over the bits of a window;
    * `pyLoop4` (`:2196`) — `(acc + lookup4Val …) % trunc`, and `lookup4Val` (`:560`) likewise.

  So one lemma serves four folds.  `foldl_mod_add_congr` says the obvious thing — a chain of
  `(acc + f t) % M` steps is congruent mod `M` to the plain sum — and it is the step every value
  proof for those loops has to make first.

  ⚠ Note it is a CONGRUENCE, not an equality: the fold's result is reduced and the sum is not.  That
  is exactly right, and stating it as an equality would be false.
-/
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

/-! ## §1. The law -/

/-- **★★★ THE MODULAR-ACCUMULATION LAW.**  Folding `(acc + f t) % M` over a list is congruent,
    modulo `M`, to adding the plain sum.  This is the shape of `lookup1`, `pyLoop1`, `lookup4Val`
    and `pyLoop4`. -/
theorem foldl_mod_add_congr (M : Nat) (f : Nat → Nat) :
    ∀ (L : List Nat) (a : Nat),
      (L.foldl (fun acc t => (acc + f t) % M) a) ≡ a + (L.map f).sum [MOD M] := by
  intro L
  induction L with
  | nil => intro a; simpa using Nat.ModEq.refl a
  | cons t L' ih =>
      intro a
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      calc (L'.foldl (fun acc t => (acc + f t) % M) ((a + f t) % M))
          ≡ (a + f t) % M + (L'.map f).sum [MOD M] := ih _
        _ ≡ (a + f t) + (L'.map f).sum [MOD M] :=
              Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ = a + (f t + (L'.map f).sum) := by ring

/-- The GUARDED form — the accumulation only fires on selected indices, which is how both loops
    read a bit pattern. -/
theorem foldl_mod_add_congr_guarded (M : Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ∀ (L : List Nat) (a : Nat),
      (L.foldl (fun acc t => if p t then (acc + f t) % M else acc) a)
        ≡ a + (L.map (fun t => if p t then f t else 0)).sum [MOD M] := by
  intro L
  induction L with
  | nil => intro a; simpa using Nat.ModEq.refl a
  | cons t L' ih =>
      intro a
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h : p t
      · rw [if_pos h, if_pos h]
        calc (L'.foldl (fun acc t => if p t then (acc + f t) % M else acc) ((a + f t) % M))
            ≡ (a + f t) % M + (L'.map (fun t => if p t then f t else 0)).sum [MOD M] := ih _
          _ ≡ (a + f t) + (L'.map (fun t => if p t then f t else 0)).sum [MOD M] :=
                Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          _ = a + (f t + (L'.map (fun t => if p t then f t else 0)).sum) := by ring
      · rw [if_neg h, if_neg h]
        calc (L'.foldl (fun acc t => if p t then (acc + f t) % M else acc) a)
            ≡ a + (L'.map (fun t => if p t then f t else 0)).sum [MOD M] := ih _
          _ = a + (0 + (L'.map (fun t => if p t then f t else 0)).sum) := by ring

/-! ## §2. ★★ NON-VACUITY — a congruence, and NOT an equality

Without §2 a reader could take the law for an equality, which is false as soon as the accumulator
wraps.  These pin both directions. -/

-- ★ The fold really does reduce: mod 10, folding `+7` three times from 0 gives 1, not 21.
#guard ([0, 1, 2] : List Nat).foldl (fun acc _ => (acc + 7) % 10) 0 = 1
#guard (([0, 1, 2] : List Nat).map (fun _ => 7)).sum = 21

-- ★ ...and 1 ≡ 21 (mod 10), which is exactly what the law claims.
#guard (21 - 1) % 10 = 0

/-- ★ Stated as a theorem: the law CANNOT be strengthened to an equality — the two sides are `1`
    and `21`.  ⚠ Proved by `rfl` on the two values rather than by `decide` on the disequality: the
    repo bans `decide` in real theorems, and `rfl` pins the numbers, which is the more useful fact
    anyway. -/
theorem accumulation_is_not_an_equality :
    ([0, 1, 2] : List Nat).foldl (fun acc _ => (acc + 7) % 10) 0 = 1
  ∧ (([0, 1, 2] : List Nat).map (fun _ => 7)).sum = 21 :=
  ⟨rfl, rfl⟩

/-! ## §2b. ★★★★★ THE **INEQUALITY** COMPANION — the family's missing member

`accumulation_is_not_an_equality` shows the congruence cannot be an equality.  But one direction
IS unconditional: `(x + v) % M ≤ x + v` for every `M`, so the fold is bounded ABOVE by the plain
sum with no side condition at all.

★ Why it earns its place next to the congruence: the congruence needs the caller to reason modulo
`M`, while a value proof usually wants a plain bound (e.g. "the accumulated dlog is below the
register budget").  `foldl_mod_add_congr` cannot supply that and this can, so the family was
incomplete without it. -/

/-- **★★★ THE ACCUMULATION BOUND.**  No hypothesis on `M` — in particular no "the modulus never
    wraps" side condition, which is what makes this usable against `pyLoop1`'s `% 2^D` at every
    step. -/
theorem foldl_mod_add_le (M : Nat) (f : Nat → Nat) :
    ∀ (L : List Nat) (a : Nat),
      L.foldl (fun acc t => (acc + f t) % M) a ≤ a + (L.map f).sum := by
  intro L
  induction L with
  | nil => intro a; simp
  | cons t L' ih =>
      intro a
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      exact le_trans (ih ((a + f t) % M)) (by
        have h : (a + f t) % M ≤ a + f t := Nat.mod_le _ _
        omega)

/-- ⚠★★ **AND THE BOUND IS STRICT IN GENERAL** — at the same witness the congruence uses, the fold
    gives `1` while the sum gives `21`, so `foldl_mod_add_le` is not secretly an equality. -/
theorem accumulation_bound_is_strict :
    ([0, 1, 2] : List Nat).foldl (fun acc _ => (acc + 7) % 10) 0 = 1
  ∧ 0 + (([0, 1, 2] : List Nat).map (fun _ => 7)).sum = 21 :=
  ⟨rfl, rfl⟩

/-! ## §3. Verifier gate -/

#verify_clean foldl_mod_add_congr
#verify_clean foldl_mod_add_congr_guarded
#verify_clean accumulation_is_not_an_equality
#verify_clean foldl_mod_add_le
#verify_clean accumulation_bound_is_strict

end FormalRV.CFS
