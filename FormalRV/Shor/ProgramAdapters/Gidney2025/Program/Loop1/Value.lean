/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop1Value — **loop1's VALUE THEOREM: the
  accumulator telescopes to the per-prime discrete-log sum.**

  ## What loop1 does

  `Q_dlog` carries a RUNNING dlog sum across the prime loop.  Prime `i`'s table stores the
  DIFFERENCE that moves `S_{p_{i-1}}` to `S_{p_i}` (`Gidney2025Direct.lean:509-516`), so the
  accumulator telescopes:

      start at  ∑_k D_{p_{i-1},k}·e_k        (mod 2^D)
      loop1 i   adds ∑_k (D_{p_i,k} − D_{p_{i-1},k})·e_k
      end at    ∑_k D_{p_i,k}·e_k            (mod 2^D)

  That is the value fact arrow M2 needs from loop1, and it is measured at 48/48 (exponent, prime)
  pairs in `.recycle_design/validate_g25_frozen_weld.py` §I.

  ## How it is proved — two applications of one law

  `CFS.ModularAccumulation.foldl_mod_add_congr` and `_guarded` are exactly the two folds here: the
  outer fold over windows, and `lookup1`'s inner guarded fold over the bits of a window.  So §1 is
  two one-line corollaries, and all the content is in §2's telescoping step.

  ★ The statement is deliberately kept in the program's own DOUBLE-SUM shape (windows, then bits
  within a window) rather than flattened to a single sum over `k`.  Flattening would need a
  reindexing lemma that buys nothing: every downstream consumer reads the windows too.

  ## ⚠ The truncated-subtraction hazard, and why it is harmless here

  `lookup1` computes the difference as `cur + 2^D − prev % 2^D` in ℕ.  Because `prev % 2^D < 2^D`,
  that expression never truncates, and adding `prev % 2^D` back gives `cur + 2^D ≡ cur`.  So it IS
  the modular difference — but only because of the `% 2^D` on `prev`, which is doing real work.
  `delta1_telescopes` is where that is discharged, and `delta1_needs_the_reduction` shows the
  reduction is load-bearing.
-/
import FormalRV.Shor.CFS.ModularAccumulation
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop1Value

open FormalRV.Shor.Program.Gidney2025Direct (pyLoop1 lookup1 dAtEH)
open FormalRV.CFS (foldl_mod_add_congr foldl_mod_add_congr_guarded)

/-! ## §1. The two folds -/

/-- The per-bit addend `lookup1` uses: the difference that moves prime `i−1`'s dlog to prime `i`'s.
    ⚠ The `if i == 0` matches `lookup1`'s own base case (`Gidney2025Direct.lean:514`). -/
def delta1 (nP mx D w1 i j b : Nat) : Nat :=
  dAtEH nP mx i (j * w1 + b) + 2 ^ D
    - (if i == 0 then 0 else dAtEH nP mx (i - 1) (j * w1 + b)) % 2 ^ D

/-- `lookup1` IS the guarded modular accumulation of `delta1` over the bits of its window. -/
theorem lookup1_is_the_fold (nP mx D w1 i j addr : Nat) :
    lookup1 nP mx D w1 i j addr
      = (List.range w1).foldl
          (fun acc b => if addr.testBit b then (acc + delta1 nP mx D w1 i j b) % 2 ^ D else acc)
          0 := rfl

/-- **loop1's inner fold, summed.**  One application of the guarded accumulation law. -/
theorem lookup1_sum (nP mx D w1 i j addr : Nat) :
    lookup1 nP mx D w1 i j addr
      ≡ ((List.range w1).map
          (fun b => if addr.testBit b then delta1 nP mx D w1 i j b else 0)).sum [MOD 2 ^ D] := by
  rw [lookup1_is_the_fold]
  simpa using foldl_mod_add_congr_guarded (2 ^ D) (fun b => addr.testBit b)
    (fun b => delta1 nP mx D w1 i j b) (List.range w1) 0

/-- **loop1's outer fold, summed.**  One application of the unguarded law. -/
theorem pyLoop1_sum (nP mx D w1 W1 i x0 y : Nat) :
    pyLoop1 nP mx D w1 W1 i x0 y
      ≡ x0 + ((List.range W1).map
          (fun j => lookup1 nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1))).sum [MOD 2 ^ D] :=
  foldl_mod_add_congr (2 ^ D)
    (fun j => lookup1 nP mx D w1 i j ((y / 2 ^ (j * w1)) % 2 ^ w1)) (List.range W1) x0

/-! ## §2. ★★★ THE TELESCOPING STEP -/

/-- **★★★ THE TELESCOPE.**  Adding `delta1` to prime `i−1`'s table entry gives prime `i`'s, modulo
    `2^D`.  This is the whole content of loop1's design: the table stores differences so the
    accumulator can be reused across primes without being cleared.

    ⚠ Note where the `% 2^D` on `prev` is used — see `delta1_needs_the_reduction`. -/
theorem delta1_telescopes (nP mx D w1 i j b : Nat) :
    (if i == 0 then 0 else dAtEH nP mx (i - 1) (j * w1 + b)) + delta1 nP mx D w1 i j b
      ≡ dAtEH nP mx i (j * w1 + b) [MOD 2 ^ D] := by
  unfold delta1
  set prev := (if i == 0 then 0 else dAtEH nP mx (i - 1) (j * w1 + b)) with hprev
  set cur := dAtEH nP mx i (j * w1 + b) with hcur
  have hlt : prev % 2 ^ D < 2 ^ D := Nat.mod_lt _ (Nat.two_pow_pos D)
  -- `prev + (cur + 2^D - prev % 2^D) = cur + 2^D + (prev - prev % 2^D)`, and both extra terms
  -- vanish mod `2^D`.
  have hsplit : prev + (cur + 2 ^ D - prev % 2 ^ D)
      = cur + 2 ^ D + (prev - prev % 2 ^ D) := by
    have h1 : prev % 2 ^ D ≤ prev := Nat.mod_le _ _
    omega
  rw [hsplit]
  have hdvd : 2 ^ D ∣ (prev - prev % 2 ^ D) := by
    refine ⟨prev / 2 ^ D, ?_⟩
    have := Nat.div_add_mod prev (2 ^ D)
    omega
  obtain ⟨c, hc⟩ := hdvd
  rw [hc]
  calc cur + 2 ^ D + 2 ^ D * c ≡ cur + 0 + 2 ^ D * c [MOD 2 ^ D] := by
        exact Nat.ModEq.add_right _ (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    _ ≡ cur + 0 + 0 [MOD 2 ^ D] := Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr ⟨c, rfl⟩)
    _ = cur := by ring

/-- ★ **THE REDUCTION IS LOAD-BEARING.**  Without the `% 2^D` on `prev`, `cur + 2^D − prev` would
    TRUNCATE in ℕ whenever `prev > cur + 2^D`, and the telescope would break.  Exhibited: at
    `D = 3`, `cur = 0`, `prev = 100` the reduced form gives `4` (correct: `0 + 8 − 100 % 8 = 4`,
    and `100 + 4 = 104 ≡ 0 mod 8`), while the unreduced form truncates to `0` and `100 + 0 = 100
    ≢ 0 mod 8`. -/
theorem delta1_needs_the_reduction :
    (100 + (0 + 2 ^ 3 - 100 % 2 ^ 3)) % 2 ^ 3 = 0
  ∧ (100 + (0 + 2 ^ 3 - 100)) % 2 ^ 3 = 4 :=
  ⟨rfl, rfl⟩

/-! ## §3. Verifier gate -/

#verify_clean lookup1_is_the_fold
#verify_clean lookup1_sum
#verify_clean pyLoop1_sum
#verify_clean delta1_telescopes
#verify_clean delta1_needs_the_reduction

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop1Value
