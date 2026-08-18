/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Witness
  ═════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **`WindowInv` IS INHABITED AT THE SHIPPED PARAMETERS** — the joint witness
  the repo's own standing rule demands, and the regression test for a defect that shipped without it.

  ## Why this module exists

  The standing rule is *"audit dischargeability, not just axioms — an axiom-clean carried residual
  can still be VACUOUS; require a non-degenerate joint witness."*  `Capstone/GE2021JointWitness.lean`
  is the exemplar: eleven hypothesis bundles satisfied simultaneously at
  `N = 3599 = 59·61`, with explicit `nd_*` non-degeneracy theorems.  `WindowInv` had no analogue.

  It cost something immediately.  On 2026-07-29 a field `ctrl_below : ctrl < addrBase 0` was added to
  the bundle and gated.  It is FALSE at every configuration the program ships: `addrBase 0 = 19`
  while every `ctrl` binding in `GE2021Paper.lean` is `900`, `5000` or `9000`.  Nothing in this repo
  could see it —

  * the structure had no consumer, so no proof failed;
  * the field is satisfiable in the abstract (`ctrl := 0`), so it is not vacuous;
  * `#verify_clean` gates AXIOMS, not instantiability.

  It was found only by asking for a witness at the shipped numbers.  §3's `nd_old_ctrl_field_fails`
  records the defect permanently, so the same field cannot come back.

  ## The lesson, stated once

  > **Adding a field to an obligation bundle must be paired with re-checking that the SHIPPED
  > configuration still satisfies the bundle.**

  A bundle without a witness is a bundle whose fields have never been tested against reality.  Nine
  named, individually-dischargeable obligations are still nine obligations about nothing until some
  concrete assignment satisfies them all at once.

  ## The layout, and where each number comes from

  | parameter | value | source |
  |---|---|---|
  | `w, W, bits, gSep, pieceLen, qStart, numWin` | `3, 5, 6, 3, 4, 0, 2` | `GE2021Paper.lean:1129-1133` (`fullEnvG`) |
  | `d` | `3` | `QROM/Live/Config.lean:54` (`liveEnv`) |
  | `ctrl` | `900` | `GE2021Paper.lean:1141` — the value `ge2021FullShor` uses |
  | `windowStride` | `2w + 2^⌊w/2⌋ + 2^⌈w/2⌉ = 12` | `RunwayChain/Bodies.lean:77-79` |
  | `addrBase n` | `19 + 12n` | `RunwayChain/Bodies.lean:82-84`, `rfl`-anchored to `gLaRwAt` |
  | `ancBase n` | `22 + 12n` | `= addrBase + w` |
  | `ppTop` | `31` | `Unlookup/WorkspaceAt.ppTop` at window 0 |
  | `accTop` | `18` | `= q + pieceCount·(2·pieceLen+1) = 0 + 2·9`, `rwAdder_frame`'s bound |
  | `pos` | `{2,4,6,11,13}` | `Unlookup/Workspace.shipped_word_positions` |
  | `pcg` | `6` | forced by `pcg / gSep = pieceCount bits gSep = 2` |

  ⚠ The accumulator ends at `18` and the address zone starts at `19`, so **wire `18` is the only
  free wire between them**.  That single-wire gap is what made the old `ctrl_below` satisfiable in
  principle while being wrong in practice — see §3.

  ## Scope

  ⚠ **UPDATED — the paragraph here said "it does NOT say any window body preserves it:
  `windowE_preserves_WindowInv` still does not exist".  That is now stale in both halves.**  The
  preservation theorem exists (`Fold/Preservation.windowBody_preserves_WindowInv`), §4 below gives the
  witness at the LOADED layout the shipped chain actually runs, and §4c COMPOSES the two: the concrete
  fold, run on the witness state, still satisfies all nine fields.

  So this module now carries three distinct things, and it is worth keeping them apart:

  | § | statement | strength |
  |---|---|---|
  | §2 | the bundle is satisfiable at the `gLaRwAt` layout | satisfiability |
  | §4 | …and at the LOADED layout `ge2021FullShor` runs | satisfiability, at the right point |
  | §4c | …and the loaded window fold PRESERVES it there | preservation with a discharged antecedent |

  §4c is the one worth citing: its antecedent is constructed rather than assumed, so it is not an
  implication that could be true for want of an instance.

  What none of it says: nothing about a PHASE — `Circ.denote` sends `.H`/`.Rz` to the identity — and
  nothing about the two-pass trade or the modexp fold above the window layer.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Invariant
-- §4's LOADED witness needs the loaded layout family and §11e's preservation step.  This is a
-- DOWNWARD import (COMPOSITION ← CERTIFICATE); the reverse was tried once and `check_layering`'s R10
-- correctly rejected it.
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.TwoPass
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.PassValue
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.RunwayHeadroom
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldWitness

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant (WindowInv)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. THE SHIPPED ASSIGNMENT -/

/-- Window `n`'s address block base — `RunwayChain/Bodies.rwAddrBaseE` at `w = 3`. -/
def wAddrBase : Nat → Nat := fun n => 19 + 12 * n

/-- Window `n`'s AND-tree ancilla base — `addrBase + w`. -/
def wAncBase : Nat → Nat := fun n => 22 + 12 * n

/-- The shared output word's five wire positions.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT**: was `[2, 4, 6, 11, 13]`, the interleaved family.  The
shipped read writes `posSeg 8 5 1 3`, i.e. `[8, 9, 10, 13, 14]` — piece 0's three addend payload
wires at `8,9,10` and piece 1's at `13,14` (`Preservation.shipped_dict_pins_the_seam`). -/
def wPos : Nat → Nat := fun j => [8, 9, 10, 13, 14].getD j 0

/-- The witness state: every wire `false` except the sub-tree control, which `ctrl_high` needs high.

Deliberately the SPARSEST state that can work.  A denser one would satisfy the bundle just as well
and would prove less: the point of a witness is to show the constraints are jointly satisfiable, and
the minimal satisfying assignment makes visible exactly which wires are forced. -/
def wState : (Nat → Bool) × (Nat → Bool) := (fun p => decide (p = 900), fun _ => false)

/-! ## §2. ★★★ THE JOINT WITNESS -/

/-- **★★★ All nine obligations hold simultaneously at the shipped parameters.**

`W = 5`, `d = 3`, `numWin = 2`, `pcg = 6`, `gSep = 3`, `q = 0`, `accTop = 18`, `ppTop = 31`,
`ctrl = 900`.  Every field is discharged by evaluation; nothing is assumed. -/
theorem shipped_WindowInv :
    WindowInv 5 3 2 6 3 0 18 31 900 wPos wAddrBase wAncBase (fun _ _ => false) wState where
  ctrl_high := by decide
  ctrl_off_pp := by decide
  ctrl_off_acc := by decide
  addr_pinned := by
    intro n i hn hi
    exact decide_eq_false (by simp only [wAddrBase]; omega)
  anc_clean := by
    intro n i hn hi
    exact decide_eq_false (by simp only [wAncBase]; omega)
  word_clean := by decide
  high_clean := by decide
  iter_ready := by
    rw [FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_iff]
    intro m hm
    have h2 : m = 0 ∨ m = 1 := by omega
    rcases h2 with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  no_overflow := by decide

/-! ## §3. ★★★ NON-DEGENERACY

A witness at degenerate parameters proves nothing — `numWin = 0` would make two fields empty, `d = 0`
two more.  Each `nd_*` below rules out one way of being trivially satisfied, on the pattern of
`Capstone/GE2021JointWitness.lean`'s `nd_N_odd` / `nd_N_not_pow_two`. -/

/-- The fold really runs more than one window, so `addr_pinned` and `anc_clean` are not empty. -/
theorem nd_numWin_ge_two : (2 : Nat) ≥ 2 := by decide

/-- The address register really has width, so the per-window `i < d` conjunctions are not empty. -/
theorem nd_d_pos : (0 : Nat) < 3 := by decide

/-- The word register really has width, so `word_clean` is not empty. -/
theorem nd_W_pos : (0 : Nat) < 5 := by decide

/-- `high_clean`'s range `W ≤ x < pcg` is INHABITED — at `x = 5`.  Without this the field would be
an empty conjunction, which is the way it would most plausibly go vacuous. -/
theorem nd_high_clean_range_inhabited : ∃ x, 5 ≤ x ∧ x < 6 := ⟨5, by decide, by decide⟩

/-- The windows really are DISJOINT and simultaneously live: window 0's blocks end at `31`, which is
exactly where window 1's addresses begin.  This is the fact that made a one-sided write frame
insufficient. -/
theorem nd_windows_disjoint_and_adjacent :
    wAddrBase 0 = 19 ∧ wAddrBase 1 = 31 ∧ wAncBase 0 = 22 ∧ wAncBase 1 = 34 := by decide

/-- ★★★ **THE REGRESSION TEST.**  The field this bundle carried until 2026-07-29 —
`ctrl_below : ctrl < addrBase 0` — is FALSE at the shipped control wire.

Recorded as a theorem so the field cannot silently return.  `ctrl = 900` is `GE2021Paper.lean:1141`,
the binding `ge2021FullShor` itself uses; `wAddrBase 0 = 19` is `rfl`-anchored to `gLaRwAt`. -/
theorem nd_old_ctrl_field_fails : ¬ (900 < wAddrBase 0) := by decide

/-- …and the REPLACEMENT field holds, via its upper disjunct.  The control sits far above the window
blocks, so `unlkAt_frame_above` — not `unlkAt_frame_at` — is the frame that reaches it. -/
theorem nd_new_ctrl_field_holds : (900 < wAddrBase 0) ∨ 31 ≤ 900 := by decide

/-- ★ **The witness state is not the all-false state.**  `ctrl_high` genuinely forces a wire high, so
the assignment is not the trivial "nothing is set" one, and `word_clean`/`anc_clean`/`addr_pinned`
are constraints rather than restatements of the state's definition. -/
theorem nd_state_is_not_all_false : wState.1 900 = true ∧ wState.1 0 = false := by decide

/-- ⚠★ **The satisfiability is TIGHT in `ctrl`'s lower option.**  `ctrl_off_acc`'s left disjunct
`ctrl < q` is unsatisfiable at `q = 0`, so the accumulator-side obligation rests entirely on
`accTop ≤ ctrl`.  Recorded because it means a future layout that moved `q` above `0` would need this
field re-checked, not merely re-typed. -/
theorem nd_ctrl_lower_option_is_dead : ¬ ∃ c : Nat, c < 0 := by
  rintro ⟨c, hc⟩
  exact absurd hc (Nat.not_lt_zero c)

/-! ## §4. ★★★★★ THE **LOADED** WITNESS — and why §11e needed it or was about nothing

`Fold/TwoPass.ldWindowBody_preserves_WindowInv` (§11e) is stated at the LOADED layout:
`addrBase n = 40 + 12n`, `ancBase n = 43 + 12n`, `ppTop = 64`.  §2's witness is at the `gLaRwAt`
family's `19`/`22`/`31`.  **A preservation theorem whose hypothesis class is empty is a theorem about
nothing**, and `#verify_clean` cannot tell the difference — this module's own opening paragraph is the
record of that exact failure mode costing a field.  So the loaded assignment gets its own witness.

★★ **Two of the nine fields are REUSED verbatim.**  `iter_ready` and `no_overflow` mention only
`gSep`, `q`, `pcg` and the STATE — never the address zone — so they are literally `shipped_WindowInv`'s
proofs, cited.  That is the layout/state split showing up one more time: the loaded chain moves the
address zone and nothing else, so exactly the fields that name the address zone need new work.

⚠ Also worth stating: `ppTop = 64` is `ldAddrBase 2`, the top of the LAST window's workspace, not any
one window's.  `nd_ld_ppTop_is_tight` shows window 1's own `ppTop` is exactly 64, so the number is the
tight global bound rather than a pad — a padded `ppTop` would still satisfy `ctrl_off_pp` and would
quietly weaken every frame keyed on it. -/

/-- **★★★★★ ALL NINE OBLIGATIONS HOLD AT THE LOADED LAYOUT TOO.**

Same state as §2 — the sparsest one that can work — because the loaded chain does not change which
wires are live, only where the address zone sits.  `ctrl = 900` is still the program's own control
(`GE2021Paper.lean:1141`) and `accTop = 18` is still `rwAdder_frame`'s bound.

⇒ §11e's hypothesis class is INHABITED, so its conclusion is about something. -/
theorem loaded_WindowInv :
    WindowInv 5 3 2 6 3 0 18 64 900
      FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
      (fun _ _ => false) wState where
  ctrl_high := by decide
  ctrl_off_pp := by decide
  ctrl_off_acc := by decide
  addr_pinned := by
    intro n i hn hi
    interval_cases n <;> interval_cases i <;> decide
  anc_clean := by
    intro n i hn hi
    interval_cases n <;> interval_cases i <;> decide
  word_clean := by decide
  high_clean := by decide
  -- ★ REUSED: neither field mentions the address zone, so the shipped proofs are the loaded proofs.
  iter_ready := shipped_WindowInv.iter_ready
  no_overflow := shipped_WindowInv.no_overflow

/-! ### §4b. NON-DEGENERACY OF THE LOADED WITNESS -/

/-- The loaded windows are disjoint and adjacent, as the shipped ones are — `ppTop k = addrBase (k+1)`
with no wire unaccounted for. -/
theorem nd_ld_windows_disjoint_and_adjacent :
    FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase 0 = 40
    ∧ FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase 1 = 52
    ∧ FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase 0 = 43
    ∧ FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase 1 = 55 := by decide

/-- ★★ **`ppTop = 64` is TIGHT** — it is window 1's own workspace top and window 2's address base, so
the bound `ctrl_off_pp` rests on is the smallest one that covers both live windows.  A larger value
would satisfy the field just as well and would be a silent weakening. -/
theorem nd_ld_ppTop_is_tight :
    (64 : Nat) = FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase 2
    ∧ FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt.ppTop
        (("k", 1) :: FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf 6 3 4 0)
        (.lit 3) FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBaseE
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpLowE
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpHighE = 64 := by
  refine ⟨by decide, ?_⟩
  rw [FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpTop_at]

/-- ⚠★★★ **THE LOADED LAYOUT'S POINT, as a theorem.**  The `gLaRwAt` family's address zone at `19`
leaves the SECOND pass's accumulator `[20, 38)` overlapping it; the loaded `40` clears both
accumulators.  This is why a second witness was needed rather than a re-typing of the first, and it is
the same fact `TwoPass.ldLayout_second_pass_slack_is_two` states from the layout side. -/
theorem nd_ld_clears_both_accumulators :
    18 < FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase 0
    ∧ 38 < FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase 0
    ∧ ¬ (38 < wAddrBase 0) := by
  refine ⟨by decide, by decide, by decide⟩

/-- ⚠★ **The loaded witness is not the shipped one relabelled** — the two address families are
disjoint on the live range, so `loaded_WindowInv` genuinely constrains different wires. -/
theorem nd_ld_witness_is_a_different_assignment :
    (∀ n, n < 2 → ∀ i, i < 3 →
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase n + i ≠ wAddrBase n + i)
    ∧ FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase 0 ≠ wAddrBase 0 := by
  refine ⟨?_, by decide⟩
  intro n hn i hi
  interval_cases n <;> interval_cases i <;> decide

/-! ### §4c. ★★★★★ §11e IS NOT VACUOUS — the step applied to the witness

The composition, at both windows the program runs.  This is the theorem that makes §11e's
`WindowInv → WindowInv` a statement about a reachable state rather than an implication with no
antecedent. -/

/-- **★★★★★ ONE LOADED WINDOW BODY, RUN ON THE WITNESS STATE, STILL SATISFIES ALL NINE.**

∀ `j < numWin`.  `#verify_clean` on this is the strongest single check available at this layer: it is
axiom-free, its hypothesis is a CONSTRUCTED witness rather than an assumption, and it names the
concrete circuit the loaded chain builds. -/
theorem loaded_window_body_preserves_the_witness (j : Nat) (hj : j < 2) (aenv : ArrEnv) :
    WindowInv 5 3 2 6 3 0 18 64 900
      FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
      (fun _ _ => false)
      (Circ.denote (("k", j) ::
          FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf 6 3 (3 + 1) 0) aenv
        (FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBodyC FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosBase
          FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldTOffE) wState) :=
  FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBody_step_available_at_every_shipped_window
    j hj aenv (fun _ _ => false) wState loaded_WindowInv

/-- **★★★★★ AND THE WHOLE TWO-WINDOW FOLD DOES, RUN ON THE WITNESS STATE.**

§11g composed with §4's witness.  This is the strongest single statement the window layer supports:
axiom-free, hypothesis-free (the antecedent is DISCHARGED by `loaded_WindowInv`, not assumed), on the
`Circ.denote` rail, naming the concrete circuit the loaded chain builds at the program's own control
wire AND its own table offset (`ldTOffE`, which `ldTOffE_is_the_program_offset` proves is the frozen
program's subterm by `rfl`), at EVERY `ArrEnv` — and the fold's trip count is pinned at `2` by
`ldFold_really_runs_twice`, so it is not the empty fold.

⚠ What it does NOT say: nothing about a PHASE (`Circ.denote` sends `.H`/`.Rz` to the identity), nothing
about the two-pass register trade above it, and nothing about the modexp fold above that. -/
theorem loaded_fold_preserves_the_witness (aenv : ArrEnv) :
    WindowInv 5 3 2 6 3 0 18 64 900
      FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
      (fun _ _ => false)
      (Circ.denote (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf 6 3 (3 + 1) 0)
        aenv
        (FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddFold (.lit 2)
          (FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBodyC FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosBase
            FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldTOffE)) wState) :=
  FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldMulAddFold_preserves_WindowInv
    aenv (fun _ _ => false) wState loaded_WindowInv

/-! ## §5. ★★★★★ THE SECOND PASS — the witness at the OTHER accumulator

§4 is at `q = 0`.  The loaded chain runs `gMultiplyAddRwLoaded` twice and the two passes trade
registers (`TwoPass.two_pass_trades_registers`), so pass 1 accumulates at `wBase = 20` with
`accTop = 38` and a word register at `{22,24,26,31,33}`.  `TwoPass.ldWindowGeom20` is the geometry
there; this is the state.

★ **The state is the SAME `wState`.**  The loaded chain moves which wires the arithmetic uses, not
which wires are set — and `wState` sets exactly one, the control.  So the sparsest witness serves both
passes, and the only per-pass work is `iter_ready`/`no_overflow`, which read the accumulator at its own
base. -/

/-- **★★★★★ ALL NINE OBLIGATIONS AT PASS 1.**  `q = 20`, `accTop = 38`, `pos = ldPos20`. -/
theorem loaded_WindowInv20 :
    WindowInv 5 3 2 6 3 20 38 64 900
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPos20
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
      (fun _ _ => false) wState where
  ctrl_high := by decide
  ctrl_off_pp := by decide
  ctrl_off_acc := by decide
  addr_pinned := by
    intro n i hn hi
    interval_cases n <;> interval_cases i <;> decide
  anc_clean := by
    intro n i hn hi
    interval_cases n <;> interval_cases i <;> decide
  word_clean := by decide
  high_clean := by decide
  iter_ready := by
    rw [FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_iff]
    intro m hm
    have h2 : m = 0 ∨ m = 1 := by omega
    rcases h2 with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  no_overflow := by decide

/-- ⚠★★ **The two witnesses constrain DIFFERENT wires** — pass 1's word register is disjoint from
pass 0's, so §5 is not §4 relabelled.  `TwoPass.ld_two_passes_are_distinct` states the same thing from
the layout side. -/
theorem nd_ld_two_witnesses_differ :
    (∀ j, j < 5 → 20 ≤ FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPos20 j)
    ∧ (∀ j, j < 5 → FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos j < 20)
    ∧ 20 + 18 = 38 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★★★★★ AND THE WHOLE FOLD PRESERVES IT AT PASS 1 TOO.**

With §4c this covers BOTH accumulators of the two-pass multiplication on the `Circ.denote` rail, at the
program's own control wire and table offset, with both trip counts pinned.  ⚠ It still says nothing
about a PHASE, and nothing about the two passes COMPOSING — that is the value column
(`two_pass_trades_registers`, `onePass_accumulates_of_windowInv`), not this one. -/
theorem loaded_fold20_preserves_the_witness (aenv : ArrEnv) :
    WindowInv 5 3 2 6 3 20 38 64 900
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPos20
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
      (fun _ _ => false)
      (Circ.denote
        (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf 6 3 (3 + 1) 20) aenv
        (FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddFold (.lit 2)
          (FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBodyC FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPosBase20
            FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldTOffE)) wState) :=
  FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldMulAddFold20_preserves_WindowInv
    aenv (fun _ _ => false) wState loaded_WindowInv20

/-! ## §6. ★★★★★ THE PASS-VALUE MILESTONE IS NOT VACUOUS

`PassValue.ldOnePass_accumulates` says: for every state satisfying
`WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal`, the loaded window fold adds
`Σ_{k<2} word k` to the accumulator.  A universally quantified hypothesis whose class is EMPTY makes
that conclusion about nothing, and `#verify_clean` cannot see the difference — this module's own
opening paragraph is the record of that failure mode costing a field.

§6 closes it in three steps, because inhabitation alone is not enough:

1. the hypothesis class is INHABITED (`§4`'s witness, at `addrVal := fun _ _ => false`);
2. at that witness the ENTRY accumulator is `0`, so the conclusion reads
   `decode(after) = Σ_{k<2} word k` — an equation about the sum, not `x = x + 0`;
3. and the milestone, instantiated there, still concludes exactly that.

⚠ What §6 does NOT establish — and §7 below shows is actually FALSE as stated: that `hstep` is
satisfiable at a NON-ZERO `word`.  That is the per-window
value step, it is carried by `ldOnePass_accumulates` rather than supplied, and `PassValue.ldWindow_adds`
is its intended supplier under its own carried hypotheses.  §6 is about the OUTER quantifier only. -/

/-- **★★★ THE MILESTONE'S HYPOTHESIS CLASS IS INHABITED**, at exactly its numerals.

A citation of §4: `ldOnePass_accumulates` quantifies `addrVal` universally, so the witness at
`addrVal := fun _ _ => false` is an instance of the class the milestone ranges over. -/
theorem ldOnePass_hypothesis_class_is_inhabited :
    WindowInv 5 3 2 6 3 0 18 64 900
      FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
      FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
      (fun _ _ => false) wState :=
  loaded_WindowInv

/-- ⚠★★ **AND THE ENTRY ACCUMULATOR IS ZERO AT THAT WITNESS.**

`wState.1 p = decide (p = 900)`, and the accumulator occupies wires `< segBase 3 2 = 18`, so every
one of them is `false`.  ⇒ At the witness the milestone's conclusion is
`decode(after the fold) = Σ_{k<2} word k`, with no entry term absorbing it.

★ This is the step that separates "inhabited" from "informative": a witness whose entry accumulator
were unconstrained would satisfy the hypothesis and still leave the conclusion an identity in
disguise. -/
theorem ldOnePass_witness_accumulator_is_zero :
    FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 (6 / 3)
      (wState.1) = 0 := rfl

/-- **★★★★★ THE MILESTONE, AT THE WITNESS.**

`ldOnePass_accumulates` instantiated at the concrete state of §4.  The conclusion is the bare sum:
the loaded window fold leaves the accumulator holding `Σ_{k<2} word k`.

`hstep` is still carried — it is the per-window value step and its supplier is
`PassValue.ldWindow_adds` under that lemma's own hypotheses.  What §6 removes is the OTHER way this
could have been empty: the outer `∀ s, WindowInv … s → …`. -/
theorem ldOnePass_at_the_witness (aenv : ArrEnv) (tOffE : GExpr)
    (hjt : "j" ∉ tOffE.freeVars []) (word : Nat → Nat)
    (hstep : ∀ (t : FormalRV.Contract.CircIR.DState) (k : Nat), k < 2 →
      WindowInv 5 3 2 6 3 0 18 64 900
        FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase (fun _ _ => false) t →
      FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 (6 / 3)
          ((Circ.denote (("k", 0 + k) ::
            FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf 6 3 (3 + 1) 0) aenv
            (FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt.windowBody
              (FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.qromXE 5 FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosBase
                FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosStride FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegLen FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegStride
                FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBaseE
                FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBaseE tOffE 3 (.lit 900) 0)
              (.lit 5) (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosBase) (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosStride)
              (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegLen) (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegStride) (.lit 3)
              FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBaseE
              FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpLowE
              FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpHighE tOffE) t).1)
        = FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 (6 / 3)
            (t.1) + word k) :
    FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 (6 / 3)
        ((Circ.denote
          (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwEnvOf 6 3 (3 + 1) 0) aenv
          (FormalRV.Shor.ProgramAdapters.GE2021FoldBodies.mulAddFold (.lit 2)
            (FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt.windowBody
              (FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.qromXE 5 FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosBase
                FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosStride FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegLen FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegStride
                FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBaseE
                FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBaseE tOffE 3 (.lit 900) 0)
              (.lit 5) (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosBase) (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPosStride)
              (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegLen) (.lit FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipSegStride) (.lit 3)
              FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBaseE
              FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpLowE
              FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpHighE tOffE)) wState).1)
      = (((List.range 2).map word).sum) := by
  have h := FormalRV.Shor.ProgramAdapters.GE2021FoldPassValue.ldOnePass_accumulates
    aenv tOffE hjt word (fun _ _ => false) hstep wState loaded_WindowInv
  rw [h, ldOnePass_witness_accumulator_is_zero, Nat.zero_add]

/-! ## §7. ⚠★★★★★ THE DEFECT §6 DOES NOT COVER — `WindowInv` DOES NOT BOUND THE ACCUMULATOR

§6 shows the milestone's hypothesis class is inhabited.  That is the *outer* quantifier.  §7 is the
finding an adversarial audit returned about the *inner* one, reproduced here as Lean rather than left
as prose, because it is the difference between a rung and a rung-shaped statement.

**The finding.**  `PassValue.ldOnePass_accumulates` takes

    hstep : ∀ t k, k < 2 → WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal t →
              decode(body t) = decode(t) + word k

whose ONLY antecedent about the state is `WindowInv`.  Enumerate what `WindowInv`'s nine fields
constrain at these numerals: wire `900` (`ctrl_high`), `40-42`/`52-54` (`addr_pinned`), `43-45`/`55-57`
(`anc_clean`), the word positions `{8,9,10,13,14}` (`word_clean`), wire `15` (`high_clean`), and the
carry-in/pad wires `{11,12,16,17}` (`iter_ready`).  The ACCUMULATOR's own register wires —
`rwAccBase 4 0 m + i`, i.e. `[0,8)`, which are exactly what `relocContigDecode 4 0 2` reads — appear
in NO field.  (⚠ All four wire sets RE-KEYED by the contiguous relayout; the ARGUMENT is unchanged,
which is the point — the gap is structural, not a numerology accident.)  The ninth field, `no_overflow`, would have been the bound, and the repo already proves it
contentless (`Preservation.no_overflow_is_implied`: at the entry state the addend is provably `0`, so
the inequality is never tested).

**Why that is fatal to a nonzero increment, not merely untidy.**  `hstep` is universally quantified
over the admitted states.  §7 exhibits an admitted state whose segment-`0` accumulator is FULL, and
shows that at it the carry-runway adder's own no-overflow precondition — `segReg + addend < 2^(gSep+1)`,
the `hno` of `Runway/ValueFold.gRunwayAdd_accumulates` — fails for EVERY addend `≥ 1`.  So no `word`
that is nonzero in the low `gSep` bits can satisfy `hstep` at every admitted `t`.

⇒ `ldOnePass_accumulates` is a true conditional, and §6 shows its outer hypothesis is inhabited, but
its `hstep` is not satisfiable at a generic nonzero increment.  **The repair is not in `PassValue`:
the fold-level invariant needs a genuine accumulator bound** — the paper's carry-runway deviation
condition, at the post-read state, which `Preservation.PostReadNoOverflow` already names and
`Preservation.postReadNoOverflow_is_refutable` already shows is a real constraint at exactly these
numbers.  That is the next obligation, and it is analytic, not clerical. -/

/-- The witness state of §2/§4, with piece `0`'s four accumulator wires additionally SET.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT**: piece `0`'s register is `rwAccBase 4 0 0 + i = i` for
`i < 4`, i.e. wires `0,1,2,3` — CONTIGUOUS.  It was `cuccaroAdder.augendIdx (segBase 3 0) i`, the
interleaved `1,3,5,7`.  `900` is the control, as before.  The counterexample survives the relayout
because it is about the register being FULL, not about which wires carry it. -/
def wStateFullAcc : (Nat → Bool) × (Nat → Bool) :=
  (fun p => decide (p = 900 ∨ p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3), fun _ => false)

/-- **⚠★★★★★ `WindowInv` ADMITS A FULL ACCUMULATOR.**

All nine fields hold at `wStateFullAcc`, at exactly the milestone's numerals, while segment `0`'s
accumulator register is at its maximum `15 = 2^(gSep+1) - 1`.

★ Note which field does NOT fire: `no_overflow` is satisfied here precisely because the entry-state
addend is `0` — the degeneracy `Preservation.no_overflow_is_implied` proves in general, made concrete. -/
theorem windowInv_admits_a_full_accumulator :
    WindowInv 5 3 2 6 3 0 18 64 900
        FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
        (fun _ _ => false) wStateFullAcc
    ∧ FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSegRegAt (3 + 1) 0 0
        wStateFullAcc.1 = 15 := by
  refine ⟨?_, by decide⟩
  exact
    { ctrl_high := by decide
      ctrl_off_pp := by decide
      ctrl_off_acc := by decide
      addr_pinned := by
        intro n i hn hi
        interval_cases n <;> interval_cases i <;> decide
      anc_clean := by
        intro n i hn hi
        interval_cases n <;> interval_cases i <;> decide
      word_clean := by decide
      high_clean := by decide
      iter_ready := by
        rw [FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_iff]
        intro m hm
        have h2 : m = 0 ∨ m = 1 := by omega
        rcases h2 with rfl | rfl
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
      no_overflow := by decide }

/-- **⚠★★★★★ AND AT THAT STATE THE ADDER'S PRECONDITION FAILS FOR EVERY NONZERO ADDEND.**

`segReg 3 0 + a < 2^(3+1)` is the `hno` that `Runway/ValueFold.gRunwayAdd_accumulates` requires of the
state the adder receives.  At the admitted full accumulator it is `15 + a < 16`, false for all `a ≥ 1`.

⇒ Together with `windowInv_admits_a_full_accumulator`: a `word` whose low `gSep` bits are nonzero
cannot satisfy `PassValue.ldOnePass_accumulates`'s `hstep` at every state the hypothesis admits. -/
theorem full_accumulator_breaks_the_adder_precondition (a : Nat) (ha : 1 ≤ a) :
    ¬ (FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSegRegAt (3 + 1) 0 0
        wStateFullAcc.1 + a < 2 ^ (3 + 1)) := by
  have h : FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSegRegAt (3 + 1) 0 0
      wStateFullAcc.1 = 15 := by decide
  rw [h]
  intro hlt
  have : (2 : Nat) ^ (3 + 1) = 16 := by norm_num
  omega

/-- ⚠★★ **The two admitted states differ in what the pass is adding to.**  `wState` decodes to `0`
(§6), `wStateFullAcc` does not — so `WindowInv` does not determine the accumulator, which is the
property a fold-level value invariant would have to have. -/
theorem windowInv_does_not_determine_the_accumulator :
    FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 (6 / 3)
        (wState.1)
      ≠ FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode (3 + 1) 0 (6 / 3)
        (wStateFullAcc.1) := by decide

/-! ## §8. ★★★★★ THE REPAIR, AND ITS ATTRIBUTABLE CONTROL

§7 exhibits the state that breaks the per-window value step.  `Fold/RunwayHeadroom` names the missing
condition — `RunwayClear`, the top (runway) bit of each segment's augend register — and discharges the
adder's whole `PostReadNoOverflow` precondition from it.

★★ §8 is the pair that makes the repair ATTRIBUTABLE rather than merely plausible:

* the strengthened bundle is JOINTLY satisfiable at the shipped state (`wState`);
* and `RunwayClear` FAILS at exactly the state §7 uses to break the step.

A strengthening that did not fail on the counterexample would be decoration; one that failed on the
witness too would be unusable.  This is a negative control that names its own target — the standing
rule after two spec defects were certified by controls that did not.

⚠ What §8 does NOT claim: that `RunwayClear` is preserved.  `RunwayHeadroom.one_add_can_consume_the_runway`
proves it is not, so it cannot become a tenth `WindowInv` field.  The accumulated-deviation bound over
the whole fold is the paper's own analysis and remains open. -/

/-- **★★★ THE STRENGTHENED BUNDLE IS JOINTLY SATISFIABLE** at the shipped witness state. -/
theorem shipped_WindowInv_and_RunwayClear :
    WindowInv 5 3 2 6 3 0 18 64 900
        FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.shipPos
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase
        FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBase
        (fun _ _ => false) wState
    ∧ FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom.RunwayClear 3 0 2 wState.1 := by
  refine ⟨loaded_WindowInv, ?_⟩
  intro m hm
  have h2 : m = 0 ∨ m = 1 := by omega
  rcases h2 with rfl | rfl
  · decide
  · decide

/-- **⚠★★★★★ THE CONTROL: `RunwayClear` FAILS AT §7's COUNTEREXAMPLE.**

`wStateFullAcc` is the state that satisfies all nine `WindowInv` fields while leaving the adder's
precondition broken.  Piece `0`'s runway is `rwAccBase 4 0 0 + 3 = 3` — ⚠ RE-KEYED; it was the
interleaved `cuccaroAdder.augendIdx (segBase 3 0) 3 = 7` — which that state sets, so the new field
excludes it, and excludes it for the right reason.

⇒ Paired with `shipped_WindowInv_and_RunwayClear`, this is the evidence that `RunwayClear` is the
condition the bundle was missing, rather than an arbitrary extra hypothesis that happens to help. -/
theorem runwayClear_rejects_the_full_accumulator :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom.RunwayClear 3 0 2
        wStateFullAcc.1 := by
  intro h
  have h0 := h 0 (by decide)
  revert h0
  decide

/-- **★★★★★ AND THE REPAIR DELIVERS THE ADDER'S PRECONDITION AT THE WITNESS.**

`PostReadNoOverflow 3 2` — the `hno` of `Runway/ValueFold.gRunwayAdd_accumulates` — at the shipped
state, obtained from the runway field rather than assumed.  Contrast
`Preservation.postReadNoOverflow_is_refutable`: the same predicate is FALSE at the all-high state, so
this is a real constraint being met, not a tautology. -/
theorem shipped_PostReadNoOverflow :
    FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation.PostReadNoOverflow (3 + 1) 0
      (0 + FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount 6 3 * (3 + 1)) 2 wState.1 :=
  FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom.postReadNoOverflow_of_runwayClear
    3 0 (0 + FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceCount 6 3 * (3 + 1)) 2 wState.1
    shipped_WindowInv_and_RunwayClear.2

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.shipped_WindowInv_and_RunwayClear
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.runwayClear_rejects_the_full_accumulator
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.shipped_PostReadNoOverflow
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.windowInv_admits_a_full_accumulator
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.full_accumulator_breaks_the_adder_precondition
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.windowInv_does_not_determine_the_accumulator
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.ldOnePass_hypothesis_class_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.ldOnePass_witness_accumulator_is_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.ldOnePass_at_the_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.loaded_WindowInv20
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_ld_two_witnesses_differ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.loaded_fold20_preserves_the_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.loaded_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_ld_windows_disjoint_and_adjacent
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_ld_ppTop_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_ld_clears_both_accumulators
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_ld_witness_is_a_different_assignment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.loaded_window_body_preserves_the_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.loaded_fold_preserves_the_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.shipped_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_numWin_ge_two
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_d_pos
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_W_pos
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_high_clean_range_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_windows_disjoint_and_adjacent
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_old_ctrl_field_fails
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_new_ctrl_field_holds
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_state_is_not_all_false
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldWitness.nd_ctrl_lower_option_is_dead

end FormalRV.Shor.ProgramAdapters.GE2021FoldWitness
