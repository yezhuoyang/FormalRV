# INC-3 stage-2b — Option Y implementation spec (verified plan)

**File:** `FormalRV/Audit/GidneyEkera2021/Recycled/Interleaved/RecycledEHInterleavedDeferral.lean`
**Namespace:** `FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral` (path-independent).

## The finding (principle 1, numerics `validate_stage2b_record_measfixed.py`)
`recordResetBody = CNOT(window→record) ; X(window)` is a **pure unitary**. The current `perWindowBodyCoh`
read is `Com.embedU(map_qubits (+windowBase) (IQFT wEmax))` — **coherent, no measurement**. So CNOT-copying a
still-coherent window bit onto the fresh record **entangles** it ⇒ `hnew` (record `MeasFixed` after the coherent
body) is **FALSE** (numeric T2 = 0.49). With a **measuring** read it is **0.00**. `hdiag` holds either way.

## The fix — Option Y
Redefine `perWindowBodyCoh`'s read from the coherent IQFT to the **measuring** `scIQFTAt` (identical to
`perWindowBody`'s read). Then `perWindowBody` and `perWindowBodyCoh` differ **only** in `crossWindowFF`
vs `crossWindowFFCoh`. Consequences:
- **hdiag** = full **channel** equality (T1a `perWindowBody_crossWindow_coherent` gives `crossWindowFF ≡
  crossWindowFFCoh` on the prefix density; lift through the **identical** `scIQFTAt ; windowRecyclePerBit`
  tail by congruence). Diagonal equality is then immediate.
- **hnew** = `scIQFTAt` MEASURES every window bit ⇒ each `windowBase+i` is `MeasFixed` ⇒ `recordResetBody`
  copies a measured control onto the fresh record ⇒ record `MeasFixed`.
Read-coherentization (`scIQFTAt → coherent IQFT`) is NOT done here; it defers to Tier 4 via `scIQFTAt_diag`.

## Work items (each ends `#verify_clean`, kernel-clean)
1. **Redef `perWindowBodyCoh`** (~L369): replace the read `Com.embedU (map_qubits (fun r => windowBase+r)
   (IQFT wEmax))` with `scIQFTAt (interleavedDimFF …) (windowBase …) wEmax`. Update its docstring
   (Coh = cross-window-FF coherentized; the read stays the faithful measuring `scIQFTAt`).
2. **`scIQFTAt_all_measFixed`** (GENERAL, promotable to `SemiClassicalTwoRegIQFT`): `∀ jj < w,
   MeasFixed (base+jj) (c_eval (scIQFTAt dim base w) σ)`, side cond `base+w ≤ dim`.
   Tools: `scStageAt = scLadderAt ; measure(base+k)` ⇒ `measFixed_of_measure` gives `MeasFixed(base+k)`
   after one stage (UNCONDITIONAL). Carry an already-measured high wire `base+jj` (jj>k') through the raw
   countdown: prove a helper `semiClassicalCountdownAt_carries_high : MeasFixed(base+jj) τ → k ≤ jj →
   MeasFixed(base+jj)(c_eval (semiClassicalCountdownAt dim base w k) τ)` by induction on k using
   `scStageAt_carries_measFixed` in raw-form (may need a small `scStageAt` disjoint-wire preservation:
   `scLadderAt` = H(base+k)+scCPhase-fold, all on wires ≠ base+jj or measuring base+jj which preserves its
   MeasFixed; then measure(base+k) preserves via `measFixed_measure_other`). Leading `bit_reversal_swaps` is
   a unitary permutation over the window; a wire `base+jj` inside the window is permuted — handle by noting
   the countdown measures ALL of base+0..base+(w-1) so every window wire ends measured regardless.
3. **`measFixed_recWireFF_scRead`** (replaces `measFixed_recWireFF_coherentRead`): a record wire `recWireFF j' i'`
   survives `scIQFTAt`: it is `≥ windowBase+wEmax` (above the window). `scIQFTAt = embedU(bitrev) ; countdown`.
   bitrev is a window-local unitary ⇒ record fresh ⇒ `measFixed_of_fresh`. countdown only measures window
   wires (disjoint) ⇒ fold `measFixed_measure_other`. Keep a `_coherentRead` alias ONLY if still used by Tier 4;
   otherwise remove to avoid dead code.
4. **Re-prove** `earlierRecords_survive_coherentTail` + `earlierRecords_survive_perWindowBodyCoh` with the
   `scIQFTAt` read (swap the coherent-read step for `measFixed_recWireFF_scRead`; the `crossWindowFFCoh` and
   `windowRecyclePerBit` steps are unchanged).
5. **`perWindowStage_hnew`**: `∀ i < wEmax, MeasFixed (recWireFF … j i) (c_eval perWindowBodyCoh σ)`. Unfold
   `perWindowBodyCoh` to `… ; scIQFTAt ; windowRecyclePerBit`. From (2), each `windowBase+i` is `MeasFixed`
   after the `… ; scIQFTAt` prefix; the record `recWireFF j i` is fresh/`MeasFixed` there (records untouched by
   prep/mul/crossFFCoh/scIQFTAt). Fold `measFixed_target_recordResetBody`-style over the recycle: for the
   target record, `measFixed_target_recordResetBody` (control+target both MeasFixed ⇒ target stays); the
   window controls stay MeasFixed across earlier recycle blocks (`X` on disjoint window wires). Deliver a fold
   lemma `measFixed_newRecord_windowRecyclePerBit`.
6. **`perWindowStage_hdiag`**: `∀ idx, c_eval perWindowBody σ idx idx = c_eval perWindowBodyCoh σ idx idx`,
   under `hprefix` (records MeasFixed after prep;mul — from `perWindowPrefix_preserves_records`). Prove the
   STRONGER full-channel `c_eval perWindowBody σ = c_eval perWindowBodyCoh σ` by rewriting both to
   `c_eval (scIQFTAt ; recycle) (c_eval crossWindowFF/Coh (prefix))` and applying T1a
   (`perWindowBody_crossWindow_coherent`) via `congrArg`. Diagonal follows.
7. **`perWindowStage_deferral_and_diag`** (drop `_readDiag` + `hReadTail`): the hypothesis-free per-window stage:
   `hdiag ∧ RecordsMeasFixed … (j+1) (c_eval perWindowBodyCoh σ)`. Assemble from (5)+(6) + the earlier-record
   half (`earlierRecords_survive_perWindowBodyCoh`) exactly as the old `_readDiag` did, but with `hReadTail`
   now PROVEN, not assumed. Keep the old `_of_readDiag` only if some downstream needs it.

## ★ ALREADY BUILT in the file — REUSE, do NOT rebuild (principle 3)
The previous work built the "scIQFTAt measures every bit" machinery (for the OLD coherent-read body it
couldn't connect; Option Y makes it apply directly). These EXIST and compile in the file:
- `scIQFTAt_leaves_bits_measFixed` (~L846): `MeasFixed (base+i) (c_eval (scIQFTAt dim base w) σ)` for `i<w`.
  ← this IS work-item (2); do NOT re-derive it. Just apply it (perWindowBodyCoh's read is now scIQFTAt).
- `countdownAt_leaves_measFixed_aux` (~L804), `scStageAt_density_coherent` (~L785) — its internals.
- `measFixed_target_recordResetBody` (~L1018): control+target both MeasFixed ⇒ target stays after
  `recordResetBody`. ← the CNOT-copies-measured-control step for `hnew`'s fold.
- `measFixed_target_cnot_of_measFixed_ctrl` (~L958), `cnot_eq_X_on_ctrl_true`/`cnot_eq_id_on_ctrl_false`,
  `measFixed_proj_conj_other`, `measFixed_X_other_wire`, `measFixed_of_measure`, `measFixed_measure_other`.
So REMAINING = only: (A) redef read; (B) `scIQFTAt` preserves MeasFixed of a record wire `≥ base+w`
(NEW small lemma — bit_reversal is fresh via `measFixed_of_fresh`, countdown carries a high wire via
`scStageAt_carries_measFixed`/`measFixed_measure_other`); (C) swap read in the 3 coherent-read lemmas;
(D) `hnew` fold over `windowRecyclePerBit` using `scIQFTAt_leaves_bits_measFixed`+`measFixed_target_recordResetBody`;
(E) `hdiag` full-channel via T1a; (F) assemble, drop `hReadTail`.

## Hard constraints
- Verify each theorem: `export PATH="/c/Users/yezhu/.elan/bin:$PATH"; lake env lean <file>` exit 0, then
  `#print axioms <name>` ⊆ {propext, Classical.choice, Quot.sound}. NO `sorry`/`admit`/`native_decide`/new axiom.
- REUSE existing lemmas (listed above); do NOT rebuild. Modular, general where possible (scIQFTAt_all_measFixed).
- Do NOT touch `Audit/Gidney2025/` or `.autoresearch/`. Stay on branch `audit/ge2021-eh-oracle-m1`. Do NOT commit.
- `#verify_clean <fqn>` for every new/changed theorem at the bottom block.
