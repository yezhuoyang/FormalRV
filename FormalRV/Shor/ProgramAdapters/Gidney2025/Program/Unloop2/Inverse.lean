/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2Inverse — **`pyUnloop2` INVERTS `pyLoop2`,
  unconditionally.**

  ## Why this is load-bearing, and why it is not obvious

  `pyApproxModexp` (`Gidney2025Direct.lean:2981-2989`) carries a RUNNING dlog accumulator `st.1`
  across the prime loop.  At prime `i` it reduces that accumulator mod `p_i − 1` with `pyLoop2`,
  reads the low `cl` bits, and then calls `pyUnloop2` with the SAME modulus to put the accumulator
  back before prime `i+1` telescopes onto it (`:2988`).

  So loop1's telescoping theorem (`Loop1Value.delta1_telescopes`) is about a chain that only exists
  if `pyUnloop2 ∘ pyLoop2 = id`.  Without this file, the composition in `ApproxModexpValue` would
  have to ASSUME the accumulator is restored — an assumption about the program, which is exactly the
  kind that must never be assumed.

  ## What is proved, and the shape of the argument

  `unloop2Step_inverse` is a per-level algebraic identity with NO hypotheses at all: `unloop2Step`
  at level `n` undoes `loop2Step` at level `n` for every `x`, `m`, `cl`.  That is stronger than the
  fold-level statement needs, and it is what makes the fold-level proof a two-line induction.

  ⚠ The reason it holds unconditionally is worth stating: both steps are compositions of the SAME
  primitive — replace the low `M` bits of `x` by `(x % M + c) % M`, for a modulus `M` that is a
  power of two and an additive constant `c` — and that primitive composes additively in `c`
  (`splice_comp`).  `loop2Step` applies `c = −thr` at width `n+1` then `c = +thr` at width `n`;
  `unloop2Step` applies `c = −thr` at width `n` then `c = +thr` at width `n+1`.  The middle pair
  cancels because `splice` at width `n` does not move bit `n` (`splice_div`), so the two `if`
  conditions see the SAME bit.  That last point is the whole content — a naive attempt would need
  the branches to agree and would have no reason for them to.

  ## The fold-level induction

  Peeling `pyLoop2` from the FRONT and `pyUnloop2` from the BACK makes the two partial folds nest:
  loop2's first step is level `D−1`, unloop2's LAST step is level `cl + (D−cl−1) = D−1`, and the
  remainders are the same two folds at `D−1`.  So the induction is on the number of levels, and no
  list-reversal lemma is needed.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.Value
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2Inverse

open FormalRV.Shor.Program.Gidney2025Direct (pyLoop2 pyUnloop2)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value (loop2Step pyLoop2_eq_fold)

/-! ## §1. `splice` — the one primitive both steps are built from -/

/-- Replace the low `M` of `x` by `(x % M + c) % M`, keeping everything above `M` untouched. -/
def splice (x c M : Nat) : Nat := (x - x % M) + (x % M + c) % M

theorem splice_mod (x c M : Nat) (hM : 0 < M) : splice x c M % M = (x % M + c) % M := by
  have hd : x - x % M = M * (x / M) := by
    have := Nat.div_add_mod x M
    omega
  rw [splice, hd, Nat.mul_add_mod, Nat.mod_mod_of_dvd _ dvd_rfl]

/-- **★★★ `splice` at width `M` does not move anything at or above `M`.**  This is the fact that
    makes the two `if` conditions in `loop2Step` and `unloop2Step` agree. -/
theorem splice_div (x c M : Nat) (hM : 0 < M) : splice x c M / M = x / M := by
  have hd : x - x % M = M * (x / M) := by
    have := Nat.div_add_mod x M
    omega
  rw [splice, hd, Nat.mul_add_div hM, Nat.div_eq_of_lt (Nat.mod_lt _ hM), Nat.add_zero]

theorem splice_high (x c M : Nat) (hM : 0 < M) :
    splice x c M - splice x c M % M = x - x % M := by
  have h1 := splice_mod x c M hM
  have h2 : (x % M + c) % M < M := Nat.mod_lt _ hM
  have h3 : x % M ≤ x := Nat.mod_le _ _
  rw [splice] at h1 ⊢
  omega

/-- **★★★ `splice` COMPOSES ADDITIVELY in the constant.**  Two successive splices at the same width
    are one splice with the constants added — which is why the middle pair of `unloop2Step ∘
    loop2Step` cancels. -/
theorem splice_comp (x c c' M : Nat) (hM : 0 < M) :
    splice (splice x c M) c' M = splice x (c + c') M := by
  have h1 : splice (splice x c M) c' M = (x - x % M) + ((x % M + c) % M + c') % M := by
    rw [splice, splice_high x c M hM, splice_mod x c M hM]
  rw [h1, Nat.mod_add_mod, splice, Nat.add_assoc]

/-- `M` divides the additive constant that cancels `c` at width `M`. -/
theorem cancel_dvd (c M : Nat) (hM : 0 < M) : M ∣ (M - c % M) + c := by
  obtain ⟨q, r, hr, hc⟩ : ∃ q r, r < M ∧ c = M * q + r :=
    ⟨c / M, c % M, Nat.mod_lt _ hM, (Nat.div_add_mod c M).symm⟩
  have hcr : c % M = r := by rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  refine ⟨q + 1, ?_⟩
  have h2 : M * (q + 1) = M * q + M := by ring
  rw [hcr, hc]
  omega

/-- Splicing by a multiple of `M` is the identity. -/
theorem splice_of_dvd (x c M : Nat) (hM : 0 < M) (h : M ∣ c) : splice x c M = x := by
  obtain ⟨k, hk⟩ := h
  have h3 : x % M ≤ x := Nat.mod_le _ _
  rw [splice, hk, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ dvd_rfl]
  omega

/-! ## §2. The two steps, in `splice` form -/

/-- `pyUnloop2`'s fold body, transcribed from `Gidney2025Direct.lean:2093-2104`. -/
def unloop2Step (cl m x n : Nat) : Nat :=
  let thr := m * 2 ^ (n - cl)
  let x1 :=
    if (x / 2 ^ n) % 2 == 1 then
      let lo := x % 2 ^ n
      (x - lo) + (lo + 2 ^ n - thr % 2 ^ n) % 2 ^ n
    else x
  let lo2 := x1 % 2 ^ (n + 1)
  (x1 - lo2) + (lo2 + thr) % 2 ^ (n + 1)

/-- `pyUnloop2` IS the fold of `unloop2Step` UP the levels — by `rfl`. -/
theorem pyUnloop2_eq_fold (D cl m x0 : Nat) :
    pyUnloop2 D cl m x0
      = (List.range (D - cl)).foldl (fun x t => unloop2Step cl m x (cl + t)) x0 := rfl

theorem loop2Step_splice (cl m x n : Nat) :
    loop2Step cl m x n
      = (if (splice x (2 ^ (n + 1) - (m * 2 ^ (n - cl)) % 2 ^ (n + 1)) (2 ^ (n + 1)) / 2 ^ n) % 2 = 1
         then splice (splice x (2 ^ (n + 1) - (m * 2 ^ (n - cl)) % 2 ^ (n + 1)) (2 ^ (n + 1)))
                (m * 2 ^ (n - cl)) (2 ^ n)
         else splice x (2 ^ (n + 1) - (m * 2 ^ (n - cl)) % 2 ^ (n + 1)) (2 ^ (n + 1))) := by
  have key : ∀ a : Nat,
      a + 2 ^ (n + 1) - (m * 2 ^ (n - cl)) % 2 ^ (n + 1)
        = a + (2 ^ (n + 1) - (m * 2 ^ (n - cl)) % 2 ^ (n + 1)) := by
    intro a
    have := Nat.mod_lt (m * 2 ^ (n - cl)) (Nat.two_pow_pos (n + 1))
    omega
  simp only [loop2Step, splice, key, beq_iff_eq]

theorem unloop2Step_splice (cl m x n : Nat) :
    unloop2Step cl m x n
      = (if (x / 2 ^ n) % 2 = 1
         then splice (splice x (2 ^ n - (m * 2 ^ (n - cl)) % 2 ^ n) (2 ^ n))
                (m * 2 ^ (n - cl)) (2 ^ (n + 1))
         else splice x (m * 2 ^ (n - cl)) (2 ^ (n + 1))) := by
  have key : ∀ a : Nat,
      a + 2 ^ n - (m * 2 ^ (n - cl)) % 2 ^ n = a + (2 ^ n - (m * 2 ^ (n - cl)) % 2 ^ n) := by
    intro a
    have := Nat.mod_lt (m * 2 ^ (n - cl)) (Nat.two_pow_pos n)
    omega
  simp only [unloop2Step, splice, key, beq_iff_eq]
  by_cases h : (x / 2 ^ n) % 2 = 1 <;> simp [h]

/-! ## §3. ★★★★★ THE PER-LEVEL INVERSE — no hypotheses -/

/-- **★★★★★ `unloop2Step` UNDOES `loop2Step`, at every level, for every input.**

    ⚠ The `else` branches are NOT symmetric-looking (`loop2Step` splices at width `n+1` and skips;
    `unloop2Step` skips and splices at width `n+1`), and the `then` branches test DIFFERENT
    expressions.  They agree because `splice · · (2^n)` leaves bit `n` alone (`splice_div`). -/
theorem unloop2Step_inverse (cl m x n : Nat) : unloop2Step cl m (loop2Step cl m x n) n = x := by
  have hM1 : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have hM0 : 0 < (2 : Nat) ^ n := Nat.two_pow_pos _
  set thr := m * 2 ^ (n - cl) with hthr
  set X1 := splice x (2 ^ (n + 1) - thr % 2 ^ (n + 1)) (2 ^ (n + 1)) with hX1
  -- the outer splice always cancels, in both branches
  have houter : ∀ y : Nat, y = X1 → splice y thr (2 ^ (n + 1)) = x := by
    intro y hy
    rw [hy, hX1, splice_comp _ _ _ _ hM1]
    exact splice_of_dvd _ _ _ hM1 (cancel_dvd thr (2 ^ (n + 1)) hM1)
  rw [loop2Step_splice, unloop2Step_splice, ← hthr, ← hX1]
  by_cases hb : (X1 / 2 ^ n) % 2 = 1
  · rw [if_pos hb]
    -- the inner splice at width `2^n` does not move bit `n`, so the second test reads `hb` again
    rw [splice_div _ _ _ hM0, if_pos hb, splice_comp _ _ _ _ hM0]
    refine houter _ ?_
    exact splice_of_dvd _ _ _ hM0 (by
      rw [Nat.add_comm]
      exact cancel_dvd thr (2 ^ n) hM0)
  · rw [if_neg hb, if_neg hb]
    exact houter _ rfl

/-! ## §4. Lifting to the folds -/

/-- Two folds over `List.range k` agree when their bodies agree on the indices actually visited. -/
theorem foldl_range_congr (F G : Nat → Nat → Nat) :
    ∀ (k : Nat), (∀ t, t < k → ∀ x, F x t = G x t) → ∀ x0,
      (List.range k).foldl F x0 = (List.range k).foldl G x0 := by
  intro k
  induction k with
  | zero => intro _ x0; simp
  | succ k ih =>
      intro h x0
      rw [List.range_succ, List.foldl_append, List.foldl_append,
        ih (fun t ht => h t (by omega)) x0]
      simp [h k (by omega)]

/-- **★★★★★ THE FOLDS COMPOSE TO THE IDENTITY.**  Induction on the number of levels: `pyLoop2`
    peels from the front (its first step is the TOP level `cl+d`), `pyUnloop2` peels from the back
    (its last step is also `cl+d`), so the remainders nest exactly. -/
theorem unloop2_undoes_loop2 (cl m : Nat) : ∀ (d x0 : Nat),
    (List.range d).foldl (fun x t => unloop2Step cl m x (cl + t))
        ((List.range d).foldl (fun x t => loop2Step cl m x (cl + d - 1 - t)) x0) = x0 := by
  intro d
  induction d with
  | zero => intro x0; simp
  | succ d ih =>
      intro x0
      -- FRONT-peel the loop2 fold: its first step is at level `cl + d`
      have hL : (List.range (d + 1)).foldl (fun x t => loop2Step cl m x (cl + (d + 1) - 1 - t)) x0
          = (List.range d).foldl (fun x t => loop2Step cl m x (cl + d - 1 - t))
              (loop2Step cl m x0 (cl + d)) := by
        have hseed : cl + (d + 1) - 1 - 0 = cl + d := by omega
        have hbody : ∀ t, t < d → ∀ x,
            loop2Step cl m x (cl + (d + 1) - 1 - Nat.succ t)
              = loop2Step cl m x (cl + d - 1 - t) := by
          intro t _ x
          congr 1
          omega
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, hseed]
        exact foldl_range_congr _ (fun x t => loop2Step cl m x (cl + d - 1 - t)) d hbody _
      -- BACK-peel the unloop2 fold: its last step is at level `cl + d`
      have hU : ∀ y : Nat,
          (List.range (d + 1)).foldl (fun x t => unloop2Step cl m x (cl + t)) y
            = unloop2Step cl m ((List.range d).foldl (fun x t => unloop2Step cl m x (cl + t)) y)
                (cl + d) := by
        intro y
        rw [List.range_succ, List.foldl_append]
        simp
      rw [hL, hU, ih (loop2Step cl m x0 (cl + d)), unloop2Step_inverse]

/-- **★★★★★★ THE PROGRAM'S ACCUMULATOR IS RESTORED.**  `pyUnloop2 D cl m` inverts `pyLoop2 D cl m`
    for every input — no bound on `x0`, no relation between `m` and `2^cl`.

    This is what licenses `pyApproxModexp`'s reuse of `Q_dlog` across primes (`:2988`), and hence
    what makes `Loop1Value.delta1_telescopes` apply at prime `i+1`. -/
theorem pyUnloop2_pyLoop2 (D cl m x0 : Nat) (hcl : cl ≤ D) :
    pyUnloop2 D cl m (pyLoop2 D cl m x0) = x0 := by
  rw [pyLoop2_eq_fold, pyUnloop2_eq_fold]
  have h := unloop2_undoes_loop2 cl m (D - cl) x0
  have he : cl + (D - cl) = D := by omega
  rw [he] at h
  exact h

/-! ## §5. ★★ NON-VACUITY — the inverse is not the identity map

Without §5 a reader could suspect `pyLoop2` itself is a no-op, which would make §4 empty. -/

-- ★ `pyLoop2` genuinely MOVES its input: at D=8, cl=4, m=13, x=200 it returns 5, not 200 — and
-- 5 IS `200 % 13`, so the same witness pins `Loop2Value.pyLoop2_correct` too (200 < 13·16 = 208).
#guard pyLoop2 8 4 13 200 = 5
#guard pyUnloop2 8 4 13 5 = 200
#guard 200 % 13 = 5

-- ★ ...and the round trip holds at inputs where `pyLoop2_correct`'s precondition FAILS, which is
-- the extra strength this file's theorem has over `Loop2Value`'s: 255 ≥ 13·16, `pyLoop2` returns a
-- value whose low 4 bits are 15 ≠ 255 % 13 = 8, and `pyUnloop2` still restores it exactly.
#guard pyLoop2 8 4 13 255 % 2 ^ 4 = 15
#guard 255 % 13 = 8
#guard pyUnloop2 8 4 13 (pyLoop2 8 4 13 255) = 255

/-- ★ Stated as a theorem: `pyLoop2` is NOT the identity at the point §4 sends round the loop, so
    `pyUnloop2_pyLoop2` is not a statement about a no-op.  ⚠ Two `rfl` value equations rather than a
    `decide` on the disequality — the repo bans `decide` in real theorems. -/
theorem loop2_is_not_the_identity : pyLoop2 8 4 13 200 = 5 ∧ pyUnloop2 8 4 13 5 = 200 :=
  ⟨rfl, rfl⟩

/-- ★★ **THE INVERSE IS STRICTLY STRONGER THAN `Loop2Value`'s REACH.**  At `x = 255` the reduction
    theorem's precondition `x < m·2^(D−cl)` fails and its conclusion is FALSE (the low `cl` bits are
    `15`, while `255 % 13 = 8`), yet the round trip is still exact.  So this file is not a corollary
    of `pyLoop2_correct`, and its lack of hypotheses is real rather than an oversight. -/
theorem inverse_holds_where_reduction_fails :
    pyLoop2 8 4 13 255 % 2 ^ 4 = 15 ∧ 255 % 13 = 8
  ∧ pyUnloop2 8 4 13 (pyLoop2 8 4 13 255) = 255 :=
  ⟨rfl, rfl, rfl⟩

/-- ★ And the round trip is not vacuous by the fold being empty: at `cl = D` both folds are `nil`
    and the theorem IS trivial, so this pins a case where they are not. -/
theorem round_trip_at_a_nonempty_fold : (List.range (8 - 4)).length = 4 := rfl

/-! ## §6. Verifier gate -/

#verify_clean splice_mod
#verify_clean splice_div
#verify_clean splice_high
#verify_clean splice_comp
#verify_clean cancel_dvd
#verify_clean splice_of_dvd
#verify_clean pyUnloop2_eq_fold
#verify_clean loop2Step_splice
#verify_clean unloop2Step_splice
#verify_clean unloop2Step_inverse
#verify_clean foldl_range_congr
#verify_clean unloop2_undoes_loop2
#verify_clean pyUnloop2_pyLoop2
#verify_clean loop2_is_not_the_identity
#verify_clean inverse_holds_where_reduction_fails
#verify_clean round_trip_at_a_nonempty_fold

end FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2Inverse
