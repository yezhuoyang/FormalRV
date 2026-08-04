/-
  FormalRV.Shor.RunwayWindowed
  ────────────────────────────
  Folder aggregator for the CARRY-RUNWAY windowed multiplier's VALUE stack, and the gates for it.

  ## Why this file exists — plan item 14

  Six of this folder's seven modules were **outside the build's import closure**.  Computed this
  session by walking `import` edges from the build root: of 1679 modules, 1574 were live and 105
  orphaned, and `RunwayLayout` was the ONLY live module here.  So every runway *circuit definition*
  and its `wellTyped` proof were in the build, and **every runway VALUE proof was outside it** —
  including the one theorem the whole GE2021 modexp arm's semantics would rest on:

      RunwayNoOverflow.runwayWindowedMul_residue_of_segPadded :
        contiguousDecode gSep k (… runwayWindowedMul … g0 …) % N = (a * y) % N

  i.e. the carry-runway windowed multiplier computes `(a·y) mod N` in the coset representation,
  **with no free no-overflow hypothesis** — the per-step runway no-overflow is discharged from the
  static, per-state-quantifier-free padding condition `segPadded`.  `HANDOFF_GE2021_PLAN.md` §7A
  estimates `runwayFold_value_ready` alone at ~500 lines of induction, and says: import, do not
  re-derive.

  ## Why the import is safe — measured, not assumed

  The orphan cluster is **self-contained**.  Its transitive dependencies that were not already live
  are exactly the other five orphans in this folder; every *external* dependency
  (`Arithmetic.Correctness`, `Arithmetic.ObliviousRunwayAdder`,
  `…ObliviousRunwayAdder.RunwayAdderContiguous`, `…RunwayAdderMultiAdd`, and this folder's own
  `RunwayLayout`) was already in the closure.  So adding this aggregator pulls in ~1600 lines of
  *this folder* and nothing else.  Verified by building `RunwayNoOverflow` and `Capstone` before
  wiring: green, 3643 jobs.

  ## What the gates buy

  The six modules carried **zero `#verify_clean`** between them — they were sorry-free (the only
  `sorry` / `native_decide` matches in all six files are the words inside their own "Kernel-clean:
  no `sorry`, no `native_decide`" header lines) but **nothing had machine-checked that**.  Being
  outside the closure, they were not even compiled by the default build.  §2 below closes both
  gaps at once.

  ## ⚠ The anti-vacuity check the plan does not mention

  `runwayWindowedMul_residue_of_segPadded`'s conclusion is guarded by `segPadded`, and a guard
  nobody can satisfy makes the theorem empty — `#verify_clean` cannot see that.  §3 exhibits a
  **PAIR**, which is what is actually needed:

  * `segPadded_four_windows_witness` — a POSITIVE instance at `numWin = 4` in which every window
    contributes a NONZERO digit (words `1, 2, 4, 3`, sum `10 < 16`);
  * `segPadded_can_fail` — a NEGATIVE instance at parameters satisfying every OTHER hypothesis of
    the top theorem (words `3, 6, 5, 3`, sum `17 ≥ 16`).

  Neither alone suffices, and getting this wrong is easy: for `numWin ≤ 2` the condition is
  AUTOMATIC (two terms each `< 2^gSep` sum to `< 2^(gSep+1)`), and a positive witness at parameters
  where the bound could never bite exhibits a tautology rather than a side condition.  An earlier
  draft of this file did exactly that — `y = 0`, at which all four windows contribute `0`, and at
  whose parameters `segPadded` in fact holds for EVERY `y`.  The pair above is the repair.

  ## ⚠ What still has to change for GE2021

  `segPadded` bounds each per-segment digit sum by `2^(gSep+1)` — ONE runway bit.  GE2021's actual
  padding is `runway_sep + deviation_padding = 1060` (`GE2021Paper.lean:842`), i.e. `2^pieceLen`.
  Generalising the exponent is a small genuine generalisation, NOT a transplant, and it is not done
  here.  Until it is, these theorems are about a one-bit runway.
-/
import FormalRV.Shor.RunwayWindowed.RunwayLayout
import FormalRV.Shor.RunwayWindowed.GateShift
import FormalRV.Shor.RunwayWindowed.RunwayShift
import FormalRV.Shor.RunwayWindowed.RunwayMulCorrect
import FormalRV.Shor.RunwayWindowed.RunwayFold
import FormalRV.Shor.RunwayWindowed.RunwayNoOverflow
import FormalRV.Shor.RunwayWindowed.Capstone
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.RunwayWindowed.Reachable

open FormalRV.Shor.RunwayWindowed.RunwayNoOverflow (segPadded)

set_option autoImplicit false

/-! ## §3. ANTI-VACUITY — `segPadded` is satisfiable, and non-trivially so

`segPadded w gSep a N k numWin y` says every per-segment digit sum over the `numWin` windows stays
below `2^(gSep+1)`.  Two facts about it, so a reader can see the guard has content and is not a
disguised `False`. -/

/-- **`segPadded` is SATISFIABLE.**  At one window the sum is a single `% 2^gSep` term, hence
`< 2^gSep < 2^(gSep+1)`, for every `w`, `a`, `N`, `k`, `y`.  So the guarded theorems are not
vacuous. -/
theorem segPadded_one_window (w gSep a N k y : Nat) : segPadded w gSep a N k 1 y := by
  intro m _
  show (Finset.range 1).sum _ < 2 ^ (gSep + 1)
  rw [Finset.sum_range_one]
  calc _ % 2 ^ gSep < 2 ^ gSep := Nat.mod_lt _ (Nat.two_pow_pos gSep)
    _ < 2 ^ (gSep + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self gSep)

/-- **…and NON-TRIVIALLY so.**  At `numWin ≤ 2` the bound is automatic — two terms each `< 2^gSep`
sum to `< 2^(gSep+1)` — so a `numWin ≤ 2` witness proves nothing about the guard.  This one has
`numWin = 4` and, crucially, **every window contributes a NONZERO digit**: at `w = 1, gSep = 3,
a = 1, N = 5, y = 15` the four window words are `1, 2, 4, 3`, summing to `10 < 16`.

(An earlier version of this witness used `y = 0`, at which all four windows contribute `0`.  That
is a true instance of `segPadded` and an inadequate witness — it exhibits the guard holding on the
empty data, which the `numWin = 1` lemma above already does.) -/
theorem segPadded_four_windows_witness : segPadded 1 3 1 5 2 4 15 := by
  intro m hm
  interval_cases m <;> decide

/-- **★★ …and the guard is CONTINGENT — it genuinely FAILS on real data.**

This is the half that makes the pair meaningful, and it is what a positive witness alone cannot
show.  Same shape as the witness above with only `a : 1 → 3` and `N : 5 → 7`: the window words
become `3, 6, 5, 3`, summing to `17 ≥ 16 = 2^(gSep+1)`, so segment `0` violates the padding bound
and `segPadded` is FALSE.

Every OTHER hypothesis of `runwayWindowedMul_residue_of_segPadded` still holds at these parameters
(`0 < w`, `0 < gSep`, `0 < k`, `0 < N`, `N = 7 ≤ 2^(k·gSep) = 64`, `y = 15 < (2^w)^numWin = 16`), so
this is a genuine instance of the theorem's setting in which the guard bites — not a degenerate
tuple.  Together with the positive witness this proves `segPadded` is a real side condition on the
DATA rather than a tautology or a disguised `False`. -/
theorem segPadded_can_fail : ¬ segPadded 1 3 3 7 2 4 15 := by
  intro h
  have := h 0 (by omega)
  revert this
  decide

/-- The arithmetic reason, isolated: once `numWin > 2` the per-term bound `< 2^gSep` no longer
implies the sum bound, because `4·(2^gSep − 1) ≥ 2^(gSep+1)` for `gSep ≥ 1`. -/
theorem segPadded_bound_is_real : ¬ (4 * (2 ^ 3 - 1) < 2 ^ (3 + 1)) := by decide

end FormalRV.Shor.RunwayWindowed.Reachable

/-! ## §2. Axiom gates — the first this folder has ever had

Six modules, ~1600 lines, previously uncompiled by the default build and carrying zero gates.
These check the whole value stack, bottom to top. -/

-- the shift transport (RunwayShift / GateShift)
#verify_clean FormalRV.Shor.RunwayWindowed.GateShift.applyNat_shiftBy
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayShift.shiftBy_cuccaro_n_bit_adder_full
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayShift.runwayAddKAt_eq_shiftBy
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayShift.runwayAddKAt_downshift

-- the per-window frames and the structural invariant (RunwayMulCorrect)
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.runwayAddKAt_contiguous_at_base
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.runway_lookup_writes_word
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.windowIO_frame
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.runwayWindowStep_value
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.runwayAddKAt_fixes_below
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.runwayAddKAt_fixes_above
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.windowStep_fixes
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.runwayLookupAdd_fixes
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayMulCorrect.runwayWindowStep_preserves_ready

-- the fold (RunwayFold)
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayFold.runwayWindowedMul_eq_foldGate
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayFold.runwayFold_value_ready
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayFold.runwayWindowedMul_value_ready
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayFold.cosetWordSum_residue
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayFold.runwayWindowedMul_residue

-- ★★ the payoff: the no-overflow hypothesis DISCHARGED from static padding
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayNoOverflow.runwayWindowStep_segReg
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayNoOverflow.runwayFold_segReg
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayNoOverflow.hno_of_segPadded
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayNoOverflow.contiguousDecode_eq_zero
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayNoOverflow.runwayWindowedMul_value_ready_of_segPadded
#verify_clean FormalRV.Shor.RunwayWindowed.RunwayNoOverflow.runwayWindowedMul_residue_of_segPadded

-- the anti-vacuity witnesses
#verify_clean FormalRV.Shor.RunwayWindowed.Reachable.segPadded_one_window
#verify_clean FormalRV.Shor.RunwayWindowed.Reachable.segPadded_four_windows_witness
#verify_clean FormalRV.Shor.RunwayWindowed.Reachable.segPadded_can_fail
#verify_clean FormalRV.Shor.RunwayWindowed.Reachable.segPadded_bound_is_real
