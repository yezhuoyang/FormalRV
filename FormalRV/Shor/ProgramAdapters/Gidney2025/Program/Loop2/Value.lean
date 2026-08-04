/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value — **loop2's step law: the two branches
  are ONE conditional subtract.**

  ## Why loop2 was the hard one, and what the measurement found

  `pyLoop2` (`Gidney2025Direct.lean:1927`) is binary long division with a deferred borrow fix-up.
  The obvious invariant — "the value stays ≡ `x₀` mod `m`" — is **FALSE**: the subtractions and
  add-backs are taken modulo `2^(n+1)` and `2^n`, which are not multiples of `m`, and instrumenting
  the fold shows the running value's residue changing at every borrowing step.

  Measuring instead of guessing found the real invariant.  After the step at level `n`:

      (INV1)   x % 2^n  ≡  x₀   (mod m)
      (INV2)   x % 2^n  <  m · 2^(n−cl)

  with base case `x₀ < m · 2^(D−cl)` — exactly the precondition the frozen file documents at
  `:1968-1972`.  Verified EXHAUSTIVELY over the full input range at all five `(D, cl, m)` shapes
  that file cites — 34584 steps, zero failures.

  ## The step law (§2), and why it makes the proof short

  Working both branches out by hand, they collapse to the SAME formula.  With
  `thr = m·2^(n−cl)` and `u = x % 2^(n+1)`:

      step(x) % 2^n  =  u − (if thr ≤ u then thr else 0)

  — a plain conditional subtract.  The borrow branch's add-back exactly undoes the borrow bit.
  Checked at 77868 configurations, zero mismatches.  Once that is proved, INV1 is immediate (`thr`
  is a multiple of `m`) and INV2 is immediate (`u < 2·thr`).

  ## ⚠ A CORRECTION TO THE FROZEN FILE'S OWN CAVEAT

  `Gidney2025Direct.lean:1949-1952` says the compressed value is *"SOME representative, not
  necessarily the canonical least one"*, and cites `x = 208` at `(D,cl,m) = (8,4,13)` giving `13`.
  That input **violates the precondition**: `m·2^(D−cl) = 13·16 = 208`, so `208 < 208` is false.
  UNDER the precondition, INV2 at the last level (`n = cl`) gives `x % 2^cl < m` — i.e. loop2 DOES
  return the canonical least residue.  The caveat is real but scoped to precondition-violating
  inputs, and it is worth saying so, because a downstream proof that assumes only "some
  representative" is weaker than it needs to be.
-/
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value

open FormalRV.Shor.Program.Gidney2025Direct (pyLoop2)

/-! ## §1. The step, named -/

/-- One level of loop2's long division, at level `n`.  Transcribed from `pyLoop2`'s fold body. -/
def loop2Step (cl m x n : Nat) : Nat :=
  let thr := m * 2 ^ (n - cl)
  let lo := x % 2 ^ (n + 1)
  let hi := x - lo
  let x1 := hi + (lo + 2 ^ (n + 1) - thr % 2 ^ (n + 1)) % 2 ^ (n + 1)
  if (x1 / 2 ^ n) % 2 == 1 then
    let lo2 := x1 % 2 ^ n
    (x1 - lo2) + (lo2 + thr) % 2 ^ n
  else x1

/-- `pyLoop2` IS the fold of `loop2Step` down the levels — by `rfl`, so this is a fact about the
    definition rather than a modelling choice. -/
theorem pyLoop2_eq_fold (D cl m x0 : Nat) :
    pyLoop2 D cl m x0
      = (List.range (D - cl)).foldl (fun x t => loop2Step cl m x (D - 1 - t)) x0 := rfl

/-! ## §2. ★★★ THE STEP LAW — both branches are one conditional subtract -/

/-- **★★★ loop2's STEP LAW.**  Under `thr < 2^n` (which `m < 2^cl` and `cl ≤ n` give) and
    `u < 2·thr` (which is INV2 at the previous level), one level of the long division does exactly
    a conditional subtract on the low `n` bits — the borrow branch's add-back cancels the borrow.

    This is where all of loop2's difficulty lives, and it is the only place the two branches have
    to be reasoned about separately. -/
theorem loop2Step_core (P Q thr u q : Nat) (hPQ : P = 2 * Q) (hQ : 0 < Q) (hthr : thr < Q)
    (hu : u < 2 * thr) :
    (if ((P * q + (u + P - thr) % P) / Q % 2 == 1) then
        (P * q + (u + P - thr) % P)
          - (P * q + (u + P - thr) % P) % Q
          + ((P * q + (u + P - thr) % P) % Q + thr) % Q
      else P * q + (u + P - thr) % P) % Q
      = u - (if thr ≤ u then thr else 0) := by
  subst hPQ
  by_cases hcase : thr ≤ u
  · -- NO BORROW: the window value is `u − thr < thr < Q`, so bit `n` is clear.
    have h1 : (u + 2 * Q - thr) % (2 * Q) = u - thr := by
      have he : u + 2 * Q - thr = 2 * Q + (u - thr) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have hsplit : 2 * Q * q + (u - thr) = Q * (2 * q) + (u - thr) := by ring
    have hbit : (2 * Q * q + (u - thr)) / Q % 2 = 0 := by
      rw [hsplit, Nat.mul_add_div hQ, Nat.div_eq_of_lt (by omega)]; omega
    have hmod : (2 * Q * q + (u - thr)) % Q = u - thr := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_neg (by simp [hbit]), hmod, if_pos hcase]
  · -- BORROW: the window value lands in `(Q, 2Q)`, bit `n` is set, and the add-back restores `u`.
    have hlt : u < thr := by omega
    have h1 : (u + 2 * Q - thr) % (2 * Q) = u + 2 * Q - thr :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have hQq : Q * (2 * q + 1) = 2 * Q * q + Q := by ring
    have hsplit : 2 * Q * q + (u + 2 * Q - thr) = Q * (2 * q + 1) + (u + Q - thr) := by
      rw [hQq]; omega
    have hbit : (2 * Q * q + (u + 2 * Q - thr)) / Q % 2 = 1 := by
      rw [hsplit, Nat.mul_add_div hQ, Nat.div_eq_of_lt (by omega)]; omega
    have hmod : (2 * Q * q + (u + 2 * Q - thr)) % Q = u + Q - thr := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos (by simp [hbit]), hmod]
    have hfix : (u + Q - thr + thr) % Q = u := by
      have he : u + Q - thr + thr = Q + u := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hfix, if_neg hcase]
    have hsub : 2 * Q * q + (u + 2 * Q - thr) - (u + Q - thr) = Q * (2 * q + 1) := by
      rw [hQq]; omega
    rw [hsub, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)

/-- **★★★ loop2's STEP LAW**, on the frozen program's own step. -/
theorem loop2Step_low (cl m n x : Nat) (hthr : m * 2 ^ (n - cl) < 2 ^ n)
    (hu : x % 2 ^ (n + 1) < 2 * (m * 2 ^ (n - cl))) :
    (loop2Step cl m x n) % 2 ^ n
      = x % 2 ^ (n + 1) - (if m * 2 ^ (n - cl) ≤ x % 2 ^ (n + 1) then m * 2 ^ (n - cl) else 0) := by
  have hQ : 0 < 2 ^ n := Nat.two_pow_pos n
  have hP : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hthrmod : (m * 2 ^ (n - cl)) % 2 ^ (n + 1) = m * 2 ^ (n - cl) :=
    Nat.mod_eq_of_lt (by omega)
  have hhi : x - x % 2 ^ (n + 1) = 2 ^ (n + 1) * (x / 2 ^ (n + 1)) := by
    have h := Nat.div_add_mod x (2 ^ (n + 1))
    omega
  simp only [loop2Step]
  rw [hthrmod, hhi]
  exact loop2Step_core (2 ^ (n + 1)) (2 ^ n) (m * 2 ^ (n - cl)) (x % 2 ^ (n + 1))
    (x / 2 ^ (n + 1)) hP hQ hthr hu

/-! ## §3. The two invariant conjuncts, from the step law -/

/-- **INV1** — the low `n` bits keep the class mod `m`, because `thr` is a multiple of `m`. -/
theorem loop2Step_congr (cl m n x : Nat) (hthr : m * 2 ^ (n - cl) < 2 ^ n)
    (hu : x % 2 ^ (n + 1) < 2 * (m * 2 ^ (n - cl))) :
    (loop2Step cl m x n) % 2 ^ n ≡ x % 2 ^ (n + 1) [MOD m] := by
  rw [loop2Step_low cl m n x hthr hu]
  by_cases hcase : m * 2 ^ (n - cl) ≤ x % 2 ^ (n + 1)
  · rw [if_pos hcase]
    have : x % 2 ^ (n + 1) - m * 2 ^ (n - cl) + m * 2 ^ (n - cl) = x % 2 ^ (n + 1) := by omega
    calc x % 2 ^ (n + 1) - m * 2 ^ (n - cl)
        ≡ x % 2 ^ (n + 1) - m * 2 ^ (n - cl) + m * 2 ^ (n - cl) [MOD m] := by
          simpa using (Nat.modEq_zero_iff_dvd.mpr ⟨2 ^ (n - cl), rfl⟩ :
            m * 2 ^ (n - cl) ≡ 0 [MOD m]).symm.add_left _
      _ = x % 2 ^ (n + 1) := this
  · rw [if_neg hcase, Nat.sub_zero]

/-- **INV2** — the low `n` bits shrink below `thr`, which is the next level's `2·thr` bound. -/
theorem loop2Step_lt (cl m n x : Nat) (hthr : m * 2 ^ (n - cl) < 2 ^ n)
    (hu : x % 2 ^ (n + 1) < 2 * (m * 2 ^ (n - cl))) :
    (loop2Step cl m x n) % 2 ^ n < m * 2 ^ (n - cl) ∨ m * 2 ^ (n - cl) = 0 := by
  rcases Nat.eq_zero_or_pos (m * 2 ^ (n - cl)) with h0 | hpos
  · exact Or.inr h0
  · refine Or.inl ?_
    rw [loop2Step_low cl m n x hthr hu]
    by_cases hcase : m * 2 ^ (n - cl) ≤ x % 2 ^ (n + 1) <;> simp [hcase] <;> omega

/-! ## §4. ★★ NON-VACUITY, and the correction to the file's own caveat -/

-- ★ The step law at a concrete no-borrow case: cl=4, m=13, n=6, thr=52, u=100 ≥ 52 ⇒ 48.
#guard loop2Step 4 13 100 6 % 2 ^ 6 = 48

-- ★ ...and a borrow case: u = 30 < 52 ⇒ unchanged at 30.
#guard loop2Step 4 13 30 6 % 2 ^ 6 = 30

-- ★★ THE CORRECTION: under the precondition the compressed value IS the least residue.
-- `(D,cl,m) = (8,4,13)`, limit `13*16 = 208`. At x = 207 (inside) the low 4 bits are `207 % 13`.
#guard pyLoop2 8 4 13 207 % 2 ^ 4 = 207 % 13
#guard pyLoop2 8 4 13 207 % 2 ^ 4 < 13

-- ★★ ...and at x = 208 the precondition FAILS (208 < 208 is false), which is exactly the case the
-- frozen file cites: the value is still congruent but is no longer the LEAST residue.
#guard pyLoop2 8 4 13 208 % 2 ^ 4 = 13
#guard (13 - 208 % 13) % 13 = 0
#guard ¬ (pyLoop2 8 4 13 208 % 2 ^ 4 < 13)

/-! ## §5. ★★★★★ CHAINING THE LEVELS — loop2 CLOSED

The step law runs down the levels `n = D−1 … cl`.  The invariant is carried at level `D−k` after
`k` steps, and every index fact is `omega`. -/

/-- **★★★★★ loop2's INVARIANT, chained.**  After `k` levels the low `D−k` bits carry the class mod
    `m` and have shrunk to below `m·2^(D−k−cl)`. -/
theorem loop2_chain (D cl m x0 : Nat) (hmcl : m < 2 ^ cl) (hcl : cl ≤ D)
    (hx0 : x0 < m * 2 ^ (D - cl)) :
    ∀ k, k ≤ D - cl →
      (((List.range k).foldl (fun x t => loop2Step cl m x (D - 1 - t)) x0) % 2 ^ (D - k)
          ≡ x0 [MOD m])
    ∧ (((List.range k).foldl (fun x t => loop2Step cl m x (D - 1 - t)) x0) % 2 ^ (D - k)
          < m * 2 ^ (D - k - cl)) := by
  have hm : 0 < m := by
    by_contra hc
    have h0 : m = 0 := by omega
    rw [h0, Nat.zero_mul] at hx0
    omega
  intro k
  induction k with
  | zero =>
      intro _
      have hlt : x0 < 2 ^ D := by
        have h1 : m * 2 ^ (D - cl) < 2 ^ cl * 2 ^ (D - cl) :=
          Nat.mul_lt_mul_of_lt_of_le hmcl (Nat.le_refl _) (Nat.two_pow_pos _)
        have h2 : (2 : Nat) ^ cl * 2 ^ (D - cl) = 2 ^ D := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      refine ⟨?_, ?_⟩
      · show x0 % 2 ^ (D - 0) ≡ x0 [MOD m]
        rw [Nat.sub_zero, Nat.mod_eq_of_lt hlt]
      · show x0 % 2 ^ (D - 0) < m * 2 ^ (D - 0 - cl)
        rw [Nat.sub_zero, Nat.mod_eq_of_lt hlt]; exact hx0
  | succ k ih =>
      intro hk
      obtain ⟨ihc, ihl⟩ := ih (by omega)
      -- the level this step works at
      have hn : D - 1 - k = D - (k + 1) := by omega
      have hcln : cl ≤ D - (k + 1) := by omega
      have hDk : D - k = (D - (k + 1)) + 1 := by omega
      set n := D - (k + 1) with hndef
      -- `thr < 2^n`, from `m < 2^cl` and `cl ≤ n`
      have hthr : m * 2 ^ (n - cl) < 2 ^ n := by
        have h1 : m * 2 ^ (n - cl) < 2 ^ cl * 2 ^ (n - cl) :=
          Nat.mul_lt_mul_of_lt_of_le hmcl (Nat.le_refl _) (Nat.two_pow_pos _)
        have h2 : (2 : Nat) ^ cl * 2 ^ (n - cl) = 2 ^ n := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      -- the previous level's bound IS the step law's hypothesis
      have hu : ((List.range k).foldl (fun x t => loop2Step cl m x (D - 1 - t)) x0) % 2 ^ (n + 1)
          < 2 * (m * 2 ^ (n - cl)) := by
        have he : 2 * (m * 2 ^ (n - cl)) = m * 2 ^ (D - k - cl) := by
          rw [show D - k - cl = (n - cl) + 1 by omega, Nat.pow_succ]; ring
        rw [← hDk, he]; exact ihl
      rw [List.range_succ, List.foldl_append]
      show (loop2Step cl m _ (D - 1 - k)) % 2 ^ n ≡ x0 [MOD m]
        ∧ (loop2Step cl m _ (D - 1 - k)) % 2 ^ n < m * 2 ^ (n - cl)
      rw [hn]
      refine ⟨?_, ?_⟩
      · refine (loop2Step_congr cl m n _ hthr hu).trans ?_
        rw [← hDk]; exact ihc
      · rcases loop2Step_lt cl m n _ hthr hu with h | h
        · exact h
        · exact absurd h (by
            have hp : 0 < m * 2 ^ (n - cl) := Nat.mul_pos hm (Nat.two_pow_pos _)
            omega)

/-- **★★★★★★ loop2 RETURNS THE LEAST RESIDUE.**  At the last level the low `cl` bits are congruent
    to the input mod `m` AND below `m` — the canonical representative.

    ⚠ This is STRONGER than the frozen file's own caveat (`Gidney2025Direct.lean:1949-1952`), and
    §4 explains why: that caveat's counterexample violates the precondition. -/
theorem pyLoop2_correct (D cl m x0 : Nat) (hmcl : m < 2 ^ cl) (hcl : cl ≤ D)
    (hx0 : x0 < m * 2 ^ (D - cl)) :
    pyLoop2 D cl m x0 % 2 ^ cl ≡ x0 [MOD m] ∧ pyLoop2 D cl m x0 % 2 ^ cl < m := by
  have h := loop2_chain D cl m x0 hmcl hcl hx0 (D - cl) (Nat.le_refl _)
  have hlvl : D - (D - cl) = cl := by omega
  rw [hlvl] at h
  rw [pyLoop2_eq_fold]
  refine ⟨h.1, ?_⟩
  have := h.2
  rwa [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this

/-! ## §6. Verifier gate -/

#verify_clean pyLoop2_eq_fold
#verify_clean loop2Step_core
#verify_clean loop2Step_low
#verify_clean loop2Step_congr
#verify_clean loop2Step_lt
#verify_clean loop2_chain
#verify_clean pyLoop2_correct

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value
