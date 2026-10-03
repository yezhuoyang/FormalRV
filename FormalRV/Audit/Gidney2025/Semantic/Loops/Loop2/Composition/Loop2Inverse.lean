/-
  FormalRV.Audit.Gidney2025.Semantic.Loop2Inverse —
  ★★★★★★★★ **`unloop2Step` INVERTS `loop2Step` — UNCONDITIONALLY.**

  `gUnloop2`'s spec is NOT the mirror of `gLoop2`'s.  Its `assumes` is `pyLoop2(D, cl, modulus, x0)`
  and its `ensures` is `x0`, so the row does not merely transport the forward lane — it needs the
  INVERSE property, which is real arithmetic and was not in this tree.

  ★ AND IT NEEDS NO HYPOTHESES.  Measured before it was stated: over every `cl ∈ [2,5]`, every
  `modulus` INCLUDING values `≥ 2^cl` (i.e. where the forward lane's `thr < 2^n` FAILS), every
  `n ∈ [cl,8)` and every `x < 2^(n+3)` (i.e. BEYOND the block's own register width), the step
  inverse holds with zero exceptions.  So `thr < 2^n` — load-bearing TWICE in the forward direction
  — is spare here, and the statements below take neither it nor any bound on `x`.

  ★ WHY, IN ONE LINE.  All four `define`s are the SAME operation: keep the bits at and above `M`,
  replace the ones below by a shift of themselves mod `M`.  The two shifts are exact inverses mod
  `M`, and the conditional halves (`l2fix` / `u2borrow`) both test bit `n`, which neither can move
  because both write only bits `< n`.  That is why this is one pair of lemmas and not four.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Arith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2Inverse

open FormalRV.Audit.Gidney2025.Loop2Arith

/-! ## §1 THE ONE OPERATION BOTH LANES ARE MADE OF -/

/-- replace the low `M`-part of `y` by `v`. -/
def lowRepl (M y v : Nat) : Nat := (y - y % M) + v

theorem lowRepl_self (M y : Nat) : lowRepl M y (y % M) = y :=
  Nat.sub_add_cancel (Nat.mod_le y M)

/-- ★ the high part is `M * (y / M)` — what makes every fact below plain arithmetic. -/
theorem lowRepl_high (M y : Nat) : y - y % M = M * (y / M) := by
  have := Nat.div_add_mod y M
  omega

theorem lowRepl_mod (M y v : Nat) (hv : v < M) : lowRepl M y v % M = v := by
  rw [lowRepl, lowRepl_high, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem lowRepl_lowRepl (M y v w : Nat) (hv : v < M) :
    lowRepl M (lowRepl M y v) w = lowRepl M y w := by
  have h := lowRepl_mod M y v hv
  show (lowRepl M y v - lowRepl M y v % M) + w = (y - y % M) + w
  rw [h]
  show (y - y % M + v - v) + w = _
  rw [Nat.add_sub_cancel]

/-- ★★ **THE BIT AT THE MODULUS IS UNTOUCHED** — what lets `u2borrow`'s guard see exactly what
`l2fix`'s guard saw. -/
theorem lowRepl_testBit (n y v : Nat) (hv : v < 2 ^ n) :
    Nat.testBit (lowRepl (2 ^ n) y v) n = Nat.testBit y n := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, lowRepl, lowRepl_high,
    Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt hv, Nat.add_zero]

/-! ## §2 THE TWO SHIFTS ARE INVERSE MOD `M` -/

theorem add_mod_inner (M a t : Nat) : (a + t) % M = (a + t % M) % M := by
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl M), ← Nat.add_mod]

/-- add `t`, then subtract it: the pair `l2fix` / `u2borrow` runs. -/
theorem add_sub_mod (M a t : Nat) (hM : 0 < M) (ha : a < M) :
    ((a + t) % M + M - t % M) % M = a := by
  have ht : t % M < M := Nat.mod_lt _ hM
  rw [add_mod_inner]
  rcases Nat.lt_or_ge (a + t % M) M with h | h
  · rw [Nat.mod_eq_of_lt h, show a + t % M + M - t % M = a + M from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : a + t % M - M < M),
      show a + t % M - M + M - t % M = a from by omega, Nat.mod_eq_of_lt ha]

/-- subtract `t`, then add it: the pair `l2sub` / `u2add` runs. -/
theorem sub_add_mod (M a t : Nat) (hM : 0 < M) (ha : a < M) :
    ((a + M - t % M) % M + t) % M = a := by
  have ht : t % M < M := Nat.mod_lt _ hM
  rw [add_mod_inner]
  rcases Nat.lt_or_ge a (t % M) with h | h
  · rw [Nat.mod_eq_of_lt (by omega : a + M - t % M < M),
      show a + M - t % M + t % M = a + M from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ a + M - t % M),
      Nat.mod_eq_of_lt (by omega : a + M - t % M - M < M),
      show a + M - t % M - M + t % M = a from by omega, Nat.mod_eq_of_lt ha]

/-! ## §3 THE FOUR `define`s IN `lowRepl` FORM

⚠ Stated as lemmas rather than unfolded inline: the two conditional ones need their guard as a
hypothesis, and reading them off makes the shared shape visible. -/

theorem l2fix_pos (cl md y n : Nat) (hb : Nat.testBit y n = true) :
    l2fixNat cl md y n = lowRepl (2 ^ n) y ((y % 2 ^ n + l2thrNat cl md n) % 2 ^ n) := by
  simp only [l2fixNat, hb, if_true]
  rfl

theorem l2fix_neg (cl md y n : Nat) (hb : Nat.testBit y n = false) :
    l2fixNat cl md y n = y := by
  simp only [l2fixNat, hb, Bool.false_eq_true, if_false]

theorem u2borrow_pos (cl md x n : Nat) (hb : Nat.testBit x n = true) :
    u2borrowNat cl md x n
      = lowRepl (2 ^ n) x ((x % 2 ^ n + 2 ^ n - l2thrNat cl md n % 2 ^ n) % 2 ^ n) := by
  simp only [u2borrowNat, hb, if_true]
  rfl

theorem u2borrow_neg (cl md x n : Nat) (hb : Nat.testBit x n = false) :
    u2borrowNat cl md x n = x := by
  simp only [u2borrowNat, hb, Bool.false_eq_true, if_false]

theorem l2sub_lowRepl (cl md x n : Nat) :
    l2subNat cl md x n
      = lowRepl (2 ^ (n + 1)) x
          ((x % 2 ^ (n + 1) + 2 ^ (n + 1) - l2thrNat cl md n % 2 ^ (n + 1)) % 2 ^ (n + 1)) := rfl

theorem u2add_lowRepl (cl md y n : Nat) :
    u2addNat cl md y n
      = lowRepl (2 ^ (n + 1)) y ((y % 2 ^ (n + 1) + l2thrNat cl md n) % 2 ^ (n + 1)) := rfl

/-! ## §4 THE TWO HALVES, INVERTED -/

/-- ★★★★★★ **`u2borrow` UNDOES `l2fix`.**  ⚠ NO hypotheses: not `thr < 2^n`, not a bound on `y`. -/
theorem u2borrow_inverts_l2fix (cl md y n : Nat) :
    u2borrowNat cl md (l2fixNat cl md y n) n = y := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  cases hb : Nat.testBit y n with
  | false => rw [l2fix_neg cl md y n hb, u2borrow_neg cl md y n hb]
  | true =>
      have hv : (y % 2 ^ n + l2thrNat cl md n) % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpos
      have hz : Nat.testBit
          (lowRepl (2 ^ n) y ((y % 2 ^ n + l2thrNat cl md n) % 2 ^ n)) n = true := by
        rw [lowRepl_testBit n y _ hv]; exact hb
      rw [l2fix_pos cl md y n hb, u2borrow_pos cl md _ n hz,
        lowRepl_mod (2 ^ n) y _ hv,
        lowRepl_lowRepl (2 ^ n) y _ _ hv,
        add_sub_mod (2 ^ n) (y % 2 ^ n) (l2thrNat cl md n) hpos (Nat.mod_lt _ hpos),
        lowRepl_self]

/-- ★★★★★★ **`u2add` UNDOES `l2sub`.**  Same, at the wider modulus and with no guard. -/
theorem u2add_inverts_l2sub (cl md x n : Nat) :
    u2addNat cl md (l2subNat cl md x n) n = x := by
  have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
  have hw : (x % 2 ^ (n + 1) + 2 ^ (n + 1) - l2thrNat cl md n % 2 ^ (n + 1)) % 2 ^ (n + 1)
      < 2 ^ (n + 1) := Nat.mod_lt _ hpos
  rw [l2sub_lowRepl, u2add_lowRepl,
    lowRepl_mod (2 ^ (n + 1)) x _ hw,
    lowRepl_lowRepl (2 ^ (n + 1)) x _ _ hw,
    sub_add_mod (2 ^ (n + 1)) (x % 2 ^ (n + 1)) (l2thrNat cl md n) hpos (Nat.mod_lt _ hpos),
    lowRepl_self]

/-! ## §5 ★★★★★★★★ THE STEP INVERSE -/

/-- ★★★★★★★★ **`unloop2Step` INVERTS `loop2Step`, AT EVERY `x` AND EVERY `modulus`.**

`unloop2Step = u2add ∘ u2borrow` and `loop2Step = l2fix ∘ l2sub`, so the composite peels from the
middle: `u2borrow` undoes `l2fix`, then `u2add` undoes `l2sub`. -/
theorem unloop2Step_inverts_loop2Step (cl md x n : Nat) :
    unloop2StepNat cl md (loop2StepNat cl md x n) n = x := by
  show u2addNat cl md (u2borrowNat cl md (l2fixNat cl md (l2subNat cl md x n) n) n) n = x
  rw [u2borrow_inverts_l2fix cl md (l2subNat cl md x n) n, u2add_inverts_l2sub]


/-! ## §6 ★★★★★★★★ THE WHOLE LOOP INVERTS THE WHOLE LOOP

⚠ THE TWO FOLDS RUN THEIR INDICES IN OPPOSITE ORDERS, AND THAT IS THE POINT.  `pyLoop2` applies
`loop2Step` at `D-1, D-2, …, cl`; `pyUnloop2` applies `unloop2Step` at `cl, cl+1, …, D-1`.  So the
composite is perfectly nested, and the pair that cancels FIRST is the loop's LAST trip against the
unloop's FIRST — both at index `cl`.

★ THAT is why the induction peels the forward fold at its TAIL and the inverse fold at its HEAD.
Peeling both at the same end would never bring a cancelling pair together. -/

/-- ★★★★★★★★ **`unloop2Step`'s ASCENDING FOLD INVERTS `loop2Step`'s DESCENDING FOLD.**

Stated over an arbitrary window `[a, a+n)` because that is what the induction needs: stripping one
trip from each end leaves the SAME statement one index further in. -/
theorem useq_inverts_lseq (cl md : Nat) :
    ∀ (n a x : Nat),
      (List.range n).foldl (fun y t => unloop2StepNat cl md y (a + t))
        ((List.range n).foldl (fun y t => loop2StepNat cl md y (a + n - 1 - t)) x) = x := by
  intro n
  induction n with
  | zero => intro a x; rfl
  | succ n ih =>
      intro a x
      have hf : (fun (y : Nat) (t : Nat) => loop2StepNat cl md y (a + (n + 1) - 1 - t))
              = (fun y t => loop2StepNat cl md y (a + n - t)) := by
        funext y t; congr 1
      have hf2 : (fun (y : Nat) (t : Nat) => loop2StepNat cl md y (a + n - t))
              = (fun y t => loop2StepNat cl md y ((a + 1) + n - 1 - t)) := by
        funext y t; congr 1; omega
      have hg : (fun (y : Nat) (t : Nat) => unloop2StepNat cl md y (a + (t + 1)))
              = (fun y t => unloop2StepNat cl md y ((a + 1) + t)) := by
        funext y t; congr 1; omega
      -- the two folds are BOTH over `List.range (n+1)`, so one `rw [List.range_succ]` peels both
      -- -- and the inverse one at the wrong end.  Each peel is isolated in its own `have`.
      have hfwd : (List.range (n + 1)).foldl
            (fun y t => loop2StepNat cl md y (a + (n + 1) - 1 - t)) x
          = loop2StepNat cl md
              ((List.range n).foldl
                (fun y t => loop2StepNat cl md y ((a + 1) + n - 1 - t)) x) a := by
        rw [hf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          show a + n - n = a from by omega, hf2]
      have hinv : forall z, (List.range (n + 1)).foldl
            (fun y t => unloop2StepNat cl md y (a + t)) z
          = (List.range n).foldl (fun y t => unloop2StepNat cl md y ((a + 1) + t))
              (unloop2StepNat cl md z a) := by
        intro z
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.add_zero]
        simp only [Nat.succ_eq_add_one]
        rw [hg]
      rw [hfwd, hinv, unloop2Step_inverts_loop2Step]
      exact ih (a + 1) x

/-- ★★★★★★★★ **`pyUnloop2` INVERTS `pyLoop2`** — the artifact's own trip counts and indices.

This is the arithmetic `gUnloop2`'s row rests on: its `assumes` is the forward fold and its
`ensures` is the input, so without this the block says nothing recoverable. -/
theorem pyUnloop2_inverts_pyLoop2 (D cl md x0 : Nat) (hclD : cl ≤ D) :
    (List.range (D - cl)).foldl (fun y t => unloop2StepNat cl md y (cl + t))
      ((List.range (D - cl)).foldl (fun y t => loop2StepNat cl md y (D - 1 - t)) x0) = x0 := by
  have hidx : (fun (y : Nat) (t : Nat) => loop2StepNat cl md y (D - 1 - t))
            = (fun y t => loop2StepNat cl md y (cl + (D - cl) - 1 - t)) := by
    funext y t; congr 1; omega
  rw [hidx]
  exact useq_inverts_lseq cl md (D - cl) cl x0

/-! ## §V ANTI-VACUITY

⚠ The theorem above has NO hypotheses, so the usual "is the bundle satisfiable" check is empty.
What is worth pinning instead is that it is not vacuous in the OTHER direction — that `loop2Step`
is not the identity, so "inverts" is a claim about a map that actually moves. -/

/-- ⚠ CONTROL — **`loop2Step` IS NOT THE IDENTITY.**  At `cl=2, modulus=3, n=3`, `0 ↦ 8`. -/
theorem loop2Step_moves : loop2StepNat 2 3 0 3 = 8 := by decide

/-- ⚠ CONTROL — …and the inverse really returns it. -/
theorem inverse_returns_it : unloop2StepNat 2 3 (loop2StepNat 2 3 0 3) 3 = 0 :=
  unloop2Step_inverts_loop2Step 2 3 0 3

/-- ⚠ CONTROL — **THE FORWARD LANE'S THRESHOLD HYPOTHESIS IS GENUINELY SPARE HERE.**  At
`cl=2, modulus=7, n=3` the forward `modulus * 2^(n-cl) < 2^n` is FALSE (`14 ≥ 8`), and the inverse
still holds.  So this is not the forward lemma in disguise. -/
theorem inverse_holds_where_the_forward_threshold_fails :
    ¬ (l2thrNat 2 7 3 < 2 ^ 3) ∧ unloop2StepNat 2 7 (loop2StepNat 2 7 5 3) 3 = 5 :=
  ⟨by decide, unloop2Step_inverts_loop2Step 2 7 5 3⟩

end FormalRV.Audit.Gidney2025.Loop2Inverse
