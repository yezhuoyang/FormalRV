/-
  FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
  ════════════════════════════════════════════════════════════════════════════
  TRACK B, LADDER REDO — the CORRECT recycled semi-classical QFT object.

  ── WHY THIS FILE EXISTS ──  `RecycledOutcomeRecord.lean` (R1–R3.5) built genuine recording /
  factorization / endianness machinery, but on the WRONG stage: `recycledStageRec` applies exactly ONE
  `scCPhase` per stage, while the Griffiths–Niu QFT ladder `SemiClassicalTwoRegIQFT.scStageAt` applies a
  LADDER of `w−1−k` `scCPhase` gates per stage.  `RecycledOutcomeRecord.recycled_ne_ladder_phaseCount`
  PROVED the two circuits diverge in `scCPhase` count already at `a+b = 4` (`4 ≠ 6`), so the recycled
  circuit as it was defined CANNOT reproduce the full-width channel — R4's `R4PerTermMatch … scTwoRegIQFT …`
  was FALSE for the old object.  §5k of that file named the corrected object precisely.

  ── THE CORRECTED OBJECT (this file) ──  `recycledLadderStageRec dim w k ang rec` — a stage `k` that
  applies a PER-STAGE SUB-FOLD of `scCPhase` from the ALREADY-RECORDED wires `rec (k+1) … rec (w−1)` INTO
  the reused control wire `0`, then `H 0`, then measure-record-reset onto `rec k`:

      [ FOLD over jc ∈ [k+1, w) : scCPhase (rec jc) 0 (ang k jc) ]   -- ladder FROM recorded bits INTO wire 0
      ; embedU (H 0)
      ; Com.meas 0 (recordResetBody 0 (rec k)) cskip                 -- record outcome to rec k, reset wire 0

  This matches `scStageAt` EXACTLY at the phase-ladder level: `scStageAt`'s ladder is a fold of
  `scCPhase jc (base+k)` from the higher ALREADY-MEASURED wires `jc` into the wire `base+k` about to be
  measured; here the "higher already-measured wires" are the RECORD wires `rec jc` (holding the collapsed
  outcomes of stages `> k`, written by the R1–R3 recording machinery), the "wire about to be measured" is the
  reused control `0`, and `H` is applied LAST — same shape, same phase count.

  ── STEP 0 (the make-or-break gate, delivered here) ──
    (1) `recycledLadderPhaseCount w = countdownPhaseCount w` (= `w(w−1)/2`) — the phase-count MATCHES by
        construction (both fold over `range' (·+1) (w-(·+1))`, length `w−1−k` per stage).  The old object
        had `w`; this one has `w(w−1)/2`, killing the `recycled_ne_ladder_phaseCount` obstruction.
    (2) `recycledLadderRec_coherent` — under the invariant that every record wire `rec jc` (`k < jc < w`) is
        already measured (`MeasFixed (rec jc) σ`), one recycled ladder acts EXACTLY as the coherent
        `H 0 · [fold of controlled_Rz (rec jc) 0 (ang k jc)]`.  Reuses the GENERAL engine lemmas
        `scCPhase_fold_coherent` + `c_eval_fold_crz_eq` (the SAME lemmas `scLadderAt_coherent` uses) on the
        target wire `0` and the RECORD-wire control list.  So the recycled ladder's coherent form is the
        record-wire relabeling of `scStageAt`'s coherent form (`scLadderAt_coherent`): SAME `H · crzFold`
        shape, with `rec jc ↔ base+jc`, `0 ↔ base+k`.  This is the per-stage structural correspondence.

  No `sorry` / `native_decide` / `admit` / new axiom; kernel-clean, `#verify_clean` each lemma.  Reuses
  `RecycledOutcomeRecord` (recording tail), `SemiClassicalQFT` (`scCPhase`), the engine
  (`scCPhase_fold_coherent`, `c_eval_fold_crz_eq`, `MeasFixed`).  The R1'–R4' chain re-runs atop this.
-/
import FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone

open FormalRV.Framework
open FormalRV.Resource (BaseComWellTyped)
open FormalRV.SQIRPort (controlled_Rz)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase scCPhase_wellTyped)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
  (MeasFixed scCPhase_fold_coherent c_eval_fold_crz_eq)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody recordResetBody_wellTyped
  ladderStagePhaseCount countdownPhaseCount recycledPhaseCount)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (crzFoldMatAt ladderAngleAt scLadderAt scLadderAt_coherent)

/-! ### §1 — the CORRECTED recycled ladder stage (a per-stage SUB-FOLD, not one gate). -/

/-- ⚠️⚠️⚠️ **ABANDONED — DEGENERATE (2026-07-20).** ⚠️⚠️⚠️  This fold feeds a controlled-PHASE *INTO the reused
    control wire 0* — but wire 0 enters each stage as a fresh |0⟩, and a QFT controlled-phase on a |0⟩ TARGET is
    the IDENTITY.  So the whole fold does NOTHING to the diagonal ⇒ the recycled record-marginal carries NO QFT
    phase (angle-independent), kernel-proven via `RecMarginalScratch.recCrzFold_id_of_wire0_support` on the
    coherent twin `recCohStageMat` (RecycledTwoRegCapstone).  A faithful semiclassical recycled QFT must LOAD the
    phase/input onto the wire (controlled-U / SWAP) BEFORE the feed-forward — this object is missing that.
    Consequence: `RecMarginalIdentitySingle` / the recycled-two-register crux is FALSE for a ≥ 2 (see banners
    there + `.autoresearch/full_bridge_check.py`).  ABANDONED as a FALSE goal.  — (original prose below) —

    **The recycled ladder-stage phase FOLD.**  For stage `k` (width `w`), fold `scCPhase (rec jc) 0
    (ang k jc)` over the ABSOLUTE record-wire controls `jc ∈ [k+1, w)` — i.e. feed a classically-controlled
    phase FROM each already-recorded higher-stage bit `rec jc` INTO the reused control wire `0`.  The fold
    ranges over `List.range' (k+1) (w-(k+1))` (length `w−1−k`), so its element `jc` is the raw fold control,
    aligning with the GENERAL `scCPhase_fold_coherent` / `c_eval_fold_crz_eq` (whose fold uses the element as
    control).  This is the LADDER `RecycledOutcomeRecord`'s single-`scCPhase` stage was MISSING. -/
noncomputable def recycledLadderFold {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) : BaseCom dim :=
  (List.range' (k + 1) (w - (k + 1))).foldl
    (fun c jc => Com.useq c (scCPhase (rec jc) 0 (ang k jc))) Com.cskip

/-- **One CORRECTED recycled ladder stage.**  The per-stage ladder `recycledLadderFold` (a fold of
    `w−1−k` `scCPhase` gates from the recorded bits into wire `0`), then `H 0`, then measure-and-RECORD wire
    `0`'s collapsed outcome onto `rec k` and reset wire `0` to `|0⟩` (`recordResetBody`, the R1–R3 recording
    tail — identical layout).  Reproduces `SemiClassicalTwoRegIQFT.scStageAt … k`'s LADDER (`scLadderAt` = a
    `(w−1−k)`-gate fold then `H`) with the recorded bits as the "already-measured higher wires". -/
noncomputable def recycledLadderStageRec {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) : BaseCom dim :=
  Com.useq (recycledLadderFold w k ang rec)
    (Com.useq (Com.embedU (BaseUCom.H 0))
      (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip))

/-- **The `w`-stage CORRECTED recycled ladder circuit** — reuses the single control wire `0` for every stage
    (the width linchpin), processing stages in COUNTDOWN order `k = w−1 … 0` (so `rec jc` for `jc > k` are
    already written when stage `k` runs).  Recursion mirrors `SemiClassicalTwoRegIQFT.semiClassicalCountdownAt`
    (countdown), NOT the `List.range` LEFT-fold of the old `recycledIterMeasRec` — the corrected object
    genuinely processes highest stage first. -/
noncomputable def recycledLadderCountdown {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) : Nat → BaseCom dim
  | 0 => Com.cskip
  | k + 1 => Com.useq (recycledLadderStageRec w k ang rec)
      (recycledLadderCountdown w ang rec k)

/-! ### §2 — STEP 0, PART 1: THE PHASE-COUNT MATCH (the obstruction, removed by construction).

`RecycledOutcomeRecord.recycled_ne_ladder_phaseCount` proved the OLD object's `scCPhase` count (`w`) `≠` the
full-width ladder's (`w(w−1)/2`).  The corrected recycled ladder folds `w−1−k` `scCPhase` gates per stage —
EXACTLY `SemiClassicalTwoRegIQFT`'s `ladderStagePhaseCount w k = w − 1 − k` — so the countdown total MATCHES
`countdownPhaseCount w`.  The count functions below are the LITERAL `scCPhase`-counts of the corrected circuit
(recursion mirrors the real folds), so the match is a fact ABOUT the objects, not a toy model. -/

/-- **The literal `scCPhase` count of one corrected recycled ladder stage** `recycledLadderStageRec … w k`:
    the fold `recycledLadderFold` ranges over `range' (k+1) (w-(k+1))`, whose length is `w−(k+1) = w−1−k`.
    (Only the fold contributes `scCPhase`; the `H` and record-reset carry none.)  Matches
    `SemiClassicalTwoRegIQFT.ladderStagePhaseCount w k` by construction. -/
def recycledLadderStagePhaseCount (w k : Nat) : Nat := (List.range' (k + 1) (w - (k + 1))).length

/-- **The literal `scCPhase` count of the corrected recycled countdown** `recycledLadderCountdown … w`: sum of
    the per-stage ladder counts over `k = 0 … w−1`.  Mirrors the countdown recursion. -/
def recycledLadderPhaseCount (w : Nat) : Nat :=
  (List.range w).foldl (fun acc k => acc + recycledLadderStagePhaseCount w k) 0

/-- **★ Per-stage count match.**  The corrected recycled ladder stage's `scCPhase` count equals the full-width
    ladder stage's: `recycledLadderStagePhaseCount w k = ladderStagePhaseCount w k = w − 1 − k`.  Direct from
    `List.length_range'` (`w − (k+1) = w − 1 − k`). -/
theorem recycledLadderStagePhaseCount_eq (w k : Nat) :
    recycledLadderStagePhaseCount w k = ladderStagePhaseCount w k := by
  unfold recycledLadderStagePhaseCount ladderStagePhaseCount
  rw [List.length_range']
  omega

/-- **★★★ THE STEP-0 PHASE-COUNT MATCH (the wall, REMOVED).**  The corrected recycled ladder countdown has
    EXACTLY `countdownPhaseCount w = w(w−1)/2` `scCPhase` gates — the SAME as the full-width semi-classical
    ladder `SemiClassicalTwoRegIQFT.semiClassicalCountdownAt`.  So the `RecycledOutcomeRecord.recycled_ne_ladder_phaseCount`
    obstruction (old: `w` phases `≠` `w(w−1)/2`) is GONE: the corrected object matches the ladder's phase count
    by construction.  Proven from the per-stage match `recycledLadderStagePhaseCount_eq` folded over the stages
    (the two `foldl`s are pointwise-equal `List.foldl_congr`-style, so equal seeds ⇒ equal sums). -/
theorem recycledLadderPhaseCount_eq_countdown (w : Nat) :
    recycledLadderPhaseCount w = countdownPhaseCount w := by
  unfold recycledLadderPhaseCount countdownPhaseCount
  -- the two fold step functions are pointwise EQUAL (per-stage count match), so the folds coincide.
  simp only [recycledLadderStagePhaseCount_eq]

/-- **★ The corrected recycled ladder at width 4 has `6` `scCPhase` gates** (`3+2+1+0`) — the SAME as the
    full-width `countdownPhaseCount 4 = 6`, whereas the OLD `recycledPhaseCount 4 = 4`.  A CONCRETE witness
    that the corrected object CLOSES the `4 ≠ 6` gap at the smallest GE2021-regime width. -/
theorem recycledLadderPhaseCount_four : recycledLadderPhaseCount 4 = 6 := by decide

/-- **★★ The STEP-0 wall is CLOSED at the witness width.**  At `a+b = 4` (where the old object failed,
    `recycled_ne_ladder_phaseCount : 4 ≠ 6`), the corrected recycled ladder's `scCPhase` count EQUALS the
    full-width ladder's: `recycledLadderPhaseCount 4 = countdownPhaseCount 4` (both `6`).  The strict
    inequality that blocked R4 is now an EQUALITY. -/
theorem recycledLadder_eq_ladder_phaseCount :
    recycledLadderPhaseCount 4 = countdownPhaseCount 4 := by decide

/-! ### §3 — well-typedness of the corrected object. -/

/-- The recycled ladder fold is well-typed: every `scCPhase (rec jc) 0 (ang k jc)` needs `rec jc < dim`,
    `0 < dim` (fold controls in range, target wire `0` in range). -/
theorem recycledLadderFold_wellTyped {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (hdim : 0 < dim) (hrec : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim) :
    BaseComWellTyped (recycledLadderFold (dim := dim) w k ang rec) := by
  unfold recycledLadderFold
  -- generalise over an arbitrary sub-list of the control range, carrying the membership bounds.
  have hgen : ∀ (l : List Nat), (∀ jc ∈ l, k + 1 ≤ jc ∧ jc < w) →
      BaseComWellTyped ((l.foldl
        (fun c jc => Com.useq c (scCPhase (rec jc) 0 (ang k jc))) Com.cskip : BaseCom dim)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; exact trivial
    | append_singleton l x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hx := hmem x (by simp)
      exact ⟨ih (fun jc hjc => hmem jc (by simp [hjc])),
        scCPhase_wellTyped (rec x) 0 (ang k x) (hrec x hx.1 hx.2) hdim⟩
  exact hgen (List.range' (k + 1) (w - (k + 1)))
    (fun jc hjc => by rw [List.mem_range'] at hjc; obtain ⟨i, hi, hje⟩ := hjc; exact ⟨by omega, by omega⟩)

/-! ### §4 — STEP 0, PART 2: THE PER-STAGE COHERENCE — the recycled ladder acts as `H 0 · [crz fold]`.

The full-width `scLadderAt_coherent` (SemiClassicalTwoRegIQFT) proves: under `MeasFixed` on the higher controls,
`scLadderAt dim base w k` acts as `H (base+k) · crzFoldMatAt` (a fold of `controlled_Rz jc (base+k)` from the
higher wires).  Here we prove the RECYCLED analog: under `MeasFixed` on the RECORD wires `rec jc`, the recycled
ladder fold `recycledLadderFold` acts as `[fold of controlled_Rz (rec jc) 0]`.  Because the recycled fold's
CONTROL is `rec jc` (NOT the raw fold element `jc`, as in `scLadderAt`), we cannot reuse `scCPhase_fold_coherent`
/ `c_eval_fold_crz_eq` verbatim — those fold with the element AS control.  So we prove the two GENERALISED fold
lemmas (control MAP `g`, fixed target `tgt`), mirroring the engine's proofs step-for-step (`measFixed_conj` +
`scCPhase_coherent_on_measfixed` + `proj_comm_controlled_Rz`), and instantiate `g := rec`, `tgt := 0`.  These
are strictly MORE general than the engine (which is the `g = id`, `tgt = k` special case). -/

open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify (measFixed_conj proj_comm_controlled_Rz
  scCPhase_coherent_on_measfixed)

/-- **The recycled coherent phase FOLD (matrix).**  Left-multiplying fold of `controlled_Rz (g jc) tgt (a jc)`
    over the fold element `jc ∈ js`, seeded with `1` — the coherent replacement of `recycledLadderFold`'s
    `scCPhase (g jc) tgt` gates.  Generalises `crzFoldMatAt`: here the CONTROL is `g jc` (a map of the fold
    element), not the raw element. -/
noncomputable def recCrzFold {dim : Nat} (g : Nat → Nat) (tgt : Nat) (a : Nat → ℝ)
    (js : List Nat) : Square dim :=
  js.foldl (fun (M : Square dim) jc => uc_eval (controlled_Rz (g jc) tgt (a jc)) * M) 1

/-- **`MeasFixed x` is preserved through a `controlled_Rz (g jc) tgt`-fold** (each factor is diagonal,
    commuting with `proj x` whenever the fold's TARGET `tgt ≠ x`).  Fold induction on `measFixed_conj` —
    the generalised (control-map) analog of `measFixed_fold_crz`.  Requires `tgt ≠ x` (so `x` is never the
    target-collision) and every control `g jc < dim`. -/
theorem measFixed_recFold {dim : Nat} (x tgt : Nat) (hx : x < dim) (ht : tgt < dim)
    (g : Nat → Nat) (a : Nat → ℝ) (js : List Nat) (hg : ∀ jc ∈ js, g jc < dim ∧ g jc ≠ tgt)
    (σ : DensityMat dim) (h : MeasFixed x σ) :
    MeasFixed x (BaseCom.c_eval
      (js.foldl (fun c jc => Com.useq c (Com.embedU (controlled_Rz (g jc) tgt (a jc)))) Com.cskip) σ) := by
  induction js using List.reverseRecOn with
  | nil => exact h
  | append_singleton l y ih =>
    have hgy := hg y (by simp)
    have hl := ih (fun jc hjc => hg jc (by simp [hjc]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact measFixed_conj x (controlled_Rz (g y) tgt (a y)) _ hl
      (proj_comm_controlled_Rz x (g y) tgt hx hgy.1 ht hgy.2 false (a y))
      (proj_comm_controlled_Rz x (g y) tgt hx hgy.1 ht hgy.2 true (a y))

/-- **The `scCPhase (g jc) tgt`-fold acts coherently under the MeasFixed invariant.**  If every CONTROL `g jc`
    (`jc ∈ js`) is already measured (`MeasFixed (g jc) σ`) and distinct from the target `tgt`, the fold of
    `scCPhase (g jc) tgt` has the same density action as the fold of coherent `controlled_Rz (g jc) tgt`.
    Fold induction: each step uses `scCPhase_coherent_on_measfixed` (the control `g y` is still MeasFixed after
    the earlier coherent factors, by `measFixed_recFold`).  Generalised (control-map) analog of
    `scCPhase_fold_coherent`. -/
theorem scCPhase_recFold_coherent {dim : Nat} (tgt : Nat) (ht : tgt < dim) (g : Nat → Nat) (a : Nat → ℝ)
    (js : List Nat) (hg : ∀ jc ∈ js, g jc < dim ∧ g jc ≠ tgt) (σ : DensityMat dim)
    (h : ∀ jc ∈ js, MeasFixed (g jc) σ) :
    BaseCom.c_eval (js.foldl (fun c jc => Com.useq c (scCPhase (g jc) tgt (a jc))) Com.cskip) σ
      = BaseCom.c_eval
          (js.foldl (fun c jc => Com.useq c (Com.embedU (controlled_Rz (g jc) tgt (a jc)))) Com.cskip) σ := by
  induction js using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    have hgy := hg y (by simp)
    have hl := ih (fun jc hjc => hg jc (by simp [hjc])) (fun jc hjc => h jc (by simp [hjc]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    show BaseCom.c_eval (scCPhase (g y) tgt (a y))
        (BaseCom.c_eval (l.foldl (fun c jc => Com.useq c (scCPhase (g jc) tgt (a jc))) Com.cskip) σ)
      = BaseCom.c_eval (Com.embedU (controlled_Rz (g y) tgt (a y)))
        (BaseCom.c_eval
          (l.foldl (fun c jc => Com.useq c (Com.embedU (controlled_Rz (g jc) tgt (a jc)))) Com.cskip) σ)
    rw [hl]
    exact scCPhase_coherent_on_measfixed (g y) tgt hgy.1 ht hgy.2 (a y) _
      (measFixed_recFold (g y) tgt hgy.1 ht g a l
        (fun jc hjc => hg jc (by simp [hjc])) σ (h y (by simp)))

/-- **The `controlled_Rz (g jc) tgt`-fold's density action is `M ρ M†`** with `M := recCrzFold g tgt a js`
    the left-multiplying matrix fold.  Fold induction (embedU merge).  Generalised (control-map) analog of
    `c_eval_fold_crz_eq`. -/
theorem c_eval_recFold_crz_eq {dim : Nat} (tgt : Nat) (g : Nat → Nat) (a : Nat → ℝ) (js : List Nat)
    (σ : DensityMat dim) :
    BaseCom.c_eval
        (js.foldl (fun c jc => Com.useq c (Com.embedU (controlled_Rz (g jc) tgt (a jc)))) Com.cskip) σ
      = recCrzFold g tgt a js * σ * (recCrzFold g tgt a js).conjTranspose := by
  unfold recCrzFold
  induction js using List.reverseRecOn with
  | nil =>
    show σ = 1 * σ * (1 : Square dim).conjTranspose
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | append_singleton l y ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show uc_eval (controlled_Rz (g y) tgt (a y))
        * BaseCom.c_eval
            (l.foldl (fun c jc => Com.useq c (Com.embedU (controlled_Rz (g jc) tgt (a jc)))) Com.cskip) σ
        * (uc_eval (controlled_Rz (g y) tgt (a y))).conjTranspose
      = uc_eval (controlled_Rz (g y) tgt (a y))
          * (l.foldl (fun (M : Square dim) jc => uc_eval (controlled_Rz (g jc) tgt (a jc)) * M) 1) * σ
          * (uc_eval (controlled_Rz (g y) tgt (a y))
              * (l.foldl (fun (M : Square dim) jc => uc_eval (controlled_Rz (g jc) tgt (a jc)) * M) 1)).conjTranspose
    rw [ih, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **★★ THE RECYCLED LADDER-FOLD DEFERRAL.**  Under the invariant that every RECORD wire `rec jc`
    (`k+1 ≤ jc < w`) is already measured (`MeasFixed (rec jc) σ`), the recycled ladder fold
    `recycledLadderFold w k ang rec` acts EXACTLY as the coherent matrix conjugation
    `recCrzFold rec 0 (ang k) (range' (k+1) (w-(k+1)))`.  This is the record-wire analog of
    `scLadderAt_coherent`'s `crzFoldMatAt` factor: SAME `M ρ M†` shape with `rec jc ↔ base+jc` (control),
    `0 ↔ base+k` (target).  Composes the two generalised fold lemmas above (`g := rec`, `tgt := 0`). -/
theorem recycledLadderFold_coherent {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (hdim : 0 < dim) (hrec0 : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim ∧ rec jc ≠ 0)
    (σ : DensityMat dim)
    (h : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (rec jc) σ) :
    BaseCom.c_eval (recycledLadderFold (dim := dim) w k ang rec) σ
      = recCrzFold rec 0 (ang k) (List.range' (k + 1) (w - (k + 1))) * σ
        * (recCrzFold rec 0 (ang k) (List.range' (k + 1) (w - (k + 1)))).conjTranspose := by
  have hg : ∀ jc ∈ List.range' (k + 1) (w - (k + 1)), rec jc < dim ∧ rec jc ≠ 0 := by
    intro jc hjc; rw [List.mem_range'] at hjc; obtain ⟨i, hi, hje⟩ := hjc
    exact hrec0 jc (by omega) (by omega)
  have hmf : ∀ jc ∈ List.range' (k + 1) (w - (k + 1)), MeasFixed (rec jc) σ := by
    intro jc hjc; rw [List.mem_range'] at hjc; obtain ⟨i, hi, hje⟩ := hjc
    exact h jc (by omega) (by omega)
  unfold recycledLadderFold
  rw [scCPhase_recFold_coherent 0 hdim rec (ang k)
        (List.range' (k + 1) (w - (k + 1))) hg σ hmf,
      c_eval_recFold_crz_eq 0 rec (ang k) (List.range' (k + 1) (w - (k + 1))) σ]

/-! ### §5 — STEP 0, PART 2 (stage level): the recycled ladder STAGE ≡ `[H 0 · crz fold] ; record-reset`.

Lifting `recycledLadderFold_coherent` through the `H 0` and the record-reset tail: under `MeasFixed` on the
record wires, ONE whole recycled ladder stage `recycledLadderStageRec w k ang rec` acts as the coherent
`H 0 · (recCrzFold · σ · recCrzFold†) · H 0†` followed by the recording measurement `Com.meas 0
(recordResetBody 0 (rec k)) cskip`.  This is the EXACT structural mirror of `SemiClassicalTwoRegIQFT`'s
`scStageAt_coherent` — which gives `measure(base+k) ∘ (H(base+k) · crzFold · σ · crzFold† · H(base+k)†)` — with
the ONLY difference being the RESET TAIL: `scStageAt` measures-and-FORGETS `base+k`, the recycled stage
measures-and-RECORDS the reused control `0` onto `rec k` (the recording variant's whole point).  The
phase-ladder + Hadamard structure COINCIDES (control `rec jc ↔ base+jc`, target `0 ↔ base+k`, `H` last). -/

/-- **★★ THE STEP-0 PER-STAGE STRUCTURAL CORRESPONDENCE.**  Under the invariant that every record wire
    `rec jc` (`k+1 ≤ jc < w`) is already measured, one recycled ladder stage `recycledLadderStageRec w k ang
    rec` acts as `[coherent H 0 · recCrzFold · σ · recCrzFold† · H 0†]` fed to the recording measurement
    `Com.meas 0 (recordResetBody 0 (rec k)) cskip`.  Compare `SemiClassicalTwoRegIQFT.scStageAt_coherent`:
    `scStageAt`'s stage acts as `H(base+k) · crzFold · σ · crzFold† · H(base+k)†` fed to `measure(base+k)`.
    SAME phase-ladder-then-`H` coherent core (with `rec jc ↔ base+jc`, `0 ↔ base+k`); the tail is the recording
    reset (records onto `rec k`) in place of the measure-and-forget.  This is the faithful correspondence the
    old single-`scCPhase` stage could NOT provide (it had ONE phase, not the `(w−1−k)`-gate ladder). -/
theorem recycledLadderStageRec_coherent {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (hdim : 0 < dim) (hrec0 : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim ∧ rec jc ≠ 0)
    (σ : DensityMat dim)
    (h : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (rec jc) σ) :
    BaseCom.c_eval (recycledLadderStageRec (dim := dim) w k ang rec) σ
      = BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
          (uc_eval (BaseUCom.H 0 : BaseUCom dim)
            * (recCrzFold rec 0 (ang k) (List.range' (k + 1) (w - (k + 1))) * σ
                * (recCrzFold rec 0 (ang k) (List.range' (k + 1) (w - (k + 1)))).conjTranspose)
            * (uc_eval (BaseUCom.H 0 : BaseUCom dim)).conjTranspose) := by
  show BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
      (BaseCom.c_eval (Com.embedU (BaseUCom.H 0))
        (BaseCom.c_eval (recycledLadderFold w k ang rec) σ)) = _
  rw [recycledLadderFold_coherent w k ang rec hdim hrec0 σ h, BaseCom.c_eval_embedU]

/-! ### §6 — STEP 0, PART 2 (the un-fakeable matrix witness): the recycled coherent fold IS `crzFoldMatAt`
under the identity placement.

The stage-level correspondence (§5) shows the SHAPE matches.  To rule out any silent divergence in angle
indexing / control ordering, we prove a genuine MATRIX EQUALITY: the recycled coherent fold `recCrzFold`, when
the record wires are placed at the SAME absolute positions `base+jc` as the full-width controls, the target at
`base+k`, and the angle is the full-width `ladderAngleAt base k`, is LITERALLY `crzFoldMatAt dim base w k` —
the exact `controlled_Rz` fold `scLadderAt_coherent` produces.  So the recycled ladder's coherent core carries
EXACTLY the same phase gates (same controls, same target, same angles, same order) as `scStageAt`'s; the ONLY
genuine difference in the actual recycled object is the RECYCLE relabeling (target = reused wire `0`, record
wires `rec jc` in place of `base+jc`) + the recording reset tail — NOT the phase structure.  Proven via
`List.map_add_range'` (the recycled fold's `range'` maps onto the full-width control `range'`) +
`List.foldl_map`.  This is the un-fakeable content behind "reproduces `scStageAt` EXACTLY". -/

/-- **★★★ THE UN-FAKEABLE STEP-0 WITNESS.**  With the record wires placed at the full-width absolute positions
    (`g := fun jc => base + jc`), target `base+k`, and the full-width ladder angle read at the ABSOLUTE control
    wire (`a := fun jc => ladderAngleAt base k (base + jc)`), the recycled coherent fold
    `recCrzFold (base+·) (base+k) (fun jc => ladderAngleAt base k (base+jc)) (range' (k+1) (w-(k+1)))` is
    LITERALLY equal to `crzFoldMatAt dim base w k` — the exact `controlled_Rz` fold that
    `SemiClassicalTwoRegIQFT.scLadderAt_coherent` yields for `scStageAt`.  Same controls (`base+jc`), same
    target (`base+k`), same angles (`ladderAngleAt base k (base+jc)`), same fold order.  So the recycled
    ladder's phase structure is NOT approximately but EXACTLY the full-width ladder's — the phase-count match
    (§2) is realised gate-for-gate.  The actual recycled object then differs ONLY by the recycle wire-relabeling
    (`base+k ↦ 0`, `base+jc ↦ rec jc`) and the recording reset tail.  (★ HONESTY NOTE: the angle MUST be read
    at the absolute control wire `base+jc`, NOT the raw fold element `jc` — `ladderAngleAt base k` applied to
    `jc` would give `-(π/2^(jc-(base+k)))`, whereas the full-width fold uses `-(π/2^((base+jc)-(base+k)))
    = -(π/2^(jc-k))`; the `(base + ·)` inside the angle is load-bearing and is stated explicitly here.) -/
theorem recCrzFold_eq_crzFoldMatAt {dim : Nat} (base w k : Nat) :
    recCrzFold (fun jc => base + jc) (base + k) (fun jc => ladderAngleAt base k (base + jc))
        (List.range' (k + 1) (w - (k + 1)))
      = crzFoldMatAt dim base w k := by
  -- Rewrite the full-width control list `range' (base+k+1) …` as the `(base+·)`-image of `range' (k+1) …`,
  -- then `foldl_map` turns the full-width fold into exactly the recycled `recCrzFold` fold (gate-for-gate).
  unfold crzFoldMatAt recCrzFold
  rw [show base + k + 1 = base + (k + 1) from by omega,
      ← List.map_add_range' (a := base), List.foldl_map]

/-! ### §R1' — THE RECYCLE INVARIANT: after one recycled ladder stage, wire `0` is back in `|0⟩`.

The recycled ladder stage's LAST operation is the recording reset `Com.meas 0 (recordResetBody 0 (rec k))
cskip` — the SAME record-reset tail as `RecycledOutcomeRecord.recycledStageRec`.  So the recycle invariant
transfers UNCHANGED: wire `0` returns to the `|0⟩` subspace on both sides, for ANY input, via
`RecycledOutcomeRecord.recordMeas_ctrl_reset[_right]` (the ladder + `H` prefix is just the density fed to the
reset — the reset lemma is stated for an arbitrary post-prefix density `τ`).  This is R1' of the LADDER redo,
reusing the R1 recording machinery verbatim. -/

open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordMeas_ctrl_reset recordMeas_ctrl_reset_right)

/-- **★★ R1' — THE RECYCLED-LADDER-STAGE RECYCLE INVARIANT (left).**  After one recycled ladder stage
    `recycledLadderStageRec w k ang rec` (for `rec k ≠ 0`, both in range), wire `0` is returned to the `|0⟩`
    subspace: `proj 0 _ false · c_eval(stage) σ = c_eval(stage) σ` for ANY input `σ`.  The recording reset tail
    (`recordResetBody 0 (rec k)`'s `X 0` after the CNOT copies the bit to `rec k`) resets wire `0`; identical to
    `RecycledOutcomeRecord.recycledStageRec_ctrl_reset`, applied to the post-(ladder;H) density. -/
theorem recycledLadderStageRec_ctrl_reset {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (hdim : 0 < dim) (hrk : rec k < dim) (hrk0 : (0 : Nat) ≠ rec k) (σ : DensityMat dim) :
    BaseUCom.proj 0 dim false * BaseCom.c_eval (recycledLadderStageRec (dim := dim) w k ang rec) σ
      = BaseCom.c_eval (recycledLadderStageRec (dim := dim) w k ang rec) σ := by
  show BaseUCom.proj 0 dim false
      * BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
          (BaseCom.c_eval (Com.embedU (BaseUCom.H 0))
            (BaseCom.c_eval (recycledLadderFold w k ang rec) σ)) = _
  exact recordMeas_ctrl_reset 0 (rec k) hdim hrk hrk0 _

/-- **★★ R1' — THE RECYCLED-LADDER-STAGE RECYCLE INVARIANT (right).**  `c_eval(stage) σ · proj 0 _ false =
    c_eval(stage) σ` — wire `0` returns to `|0⟩` on the right too.  Mirror via
    `RecycledOutcomeRecord.recordMeas_ctrl_reset_right`. -/
theorem recycledLadderStageRec_ctrl_reset_right {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (hdim : 0 < dim) (hrk : rec k < dim) (hrk0 : (0 : Nat) ≠ rec k) (σ : DensityMat dim) :
    BaseCom.c_eval (recycledLadderStageRec (dim := dim) w k ang rec) σ * BaseUCom.proj 0 dim false
      = BaseCom.c_eval (recycledLadderStageRec (dim := dim) w k ang rec) σ := by
  show BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
          (BaseCom.c_eval (Com.embedU (BaseUCom.H 0))
            (BaseCom.c_eval (recycledLadderFold w k ang rec) σ))
        * BaseUCom.proj 0 dim false = _
  exact recordMeas_ctrl_reset_right 0 (rec k) hdim hrk hrk0 _

/-! ### §R2' — THE RECORDING-STAGE FACTORIZATION over the LADDER prefix.

`RecycledOutcomeRecord.recycledStageRec_factorization` factored the leading (reused control) wire OUT as a
clean `|0⟩⟨0|` product for the OLD single-`scCPhase` stage, keeping the recorded bit on `rec`.  The corrected
LADDER stage `recycledLadderStageRec w k ang rec = recycledLadderFold ; H 0 ; record-reset` has the SAME
recording-reset tail, so the SAME factorization holds — the `recycledLadderFold ; H 0` LADDER prefix is just the
post-prefix density `RecycledOutcomeRecord.record_reset_factorization` consumes (it is stated for an ARBITRARY
input density).  So the corrected object ALSO factors the reused control out as `|0⟩⟨0|` while the reduced factor
records the measured bit onto `rec k` — R2' of the ladder redo, reusing the R2 recording machinery. -/

open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordedReduced record_reset_factorization)
open FormalRV.Shor.ShiftBaseCom (kronSq)

/-- **The post-(ladder;H) density fed to the recording measurement** (the LADDER-prefix analog of
    `RecycledOutcomeRecord.stagePrefixState` — here the prefix is the full sub-fold ladder then `H 0`, not one
    `scCPhase` then `H`). -/
noncomputable def ladderPrefixState (t : Nat) (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (σ : DensityMat (1 + t)) : DensityMat (1 + t) :=
  BaseCom.c_eval (Com.useq (recycledLadderFold w k ang rec) (Com.embedU (BaseUCom.H 0))) σ

/-- **★★★ R2' — THE RECORDING-LADDER-STAGE FACTORIZATION.**  One whole corrected recycled ladder stage at the
    reused control `0`, `recycledLadderStageRec w k ang rec = recycledLadderFold ; H 0 ; (meas 0
    (recordResetBody 0 (rec k)) cskip)`, factors the leading (control) wire OUT as a clean `|0⟩⟨0|` product and
    the reduced factor RECORDS the measured bit onto `rec k`:
    `c_eval (recycledLadderStageRec w k ang rec) σ = kronSq proj0 (recordedReduced t (rec k) (ladderPrefixState …))`.
    Reuses `RecycledOutcomeRecord.record_reset_factorization` on the post-(ladder;H) density — identical to
    `recycledStageRec_factorization` but over the CORRECT `(w−1−k)`-gate ladder prefix.  So the reused control
    returns to a fresh `|0⟩` while the outcome lives on `rec k` (the recording variant's payoff, now over the
    real ladder). -/
theorem recycledLadderStageRec_factorization (t : Nat) (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (hrec : rec k < 1 + t) (hrec0 : (0 : Nat) ≠ rec k) (σ : DensityMat (1 + t)) :
    BaseCom.c_eval (recycledLadderStageRec (dim := 1 + t) w k ang rec) σ
      = kronSq proj0 (recordedReduced t (rec k) (ladderPrefixState t w k ang rec σ)) := by
  rw [ladderPrefixState]
  show BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
      (BaseCom.c_eval (Com.useq (recycledLadderFold w k ang rec) (Com.embedU (BaseUCom.H 0))) σ) = _
  rw [record_reset_factorization t (rec k) hrec hrec0]

/-! ### §7 — Kernel-cleanliness gates. -/

-- STEP 0, PART 1: the phase-count MATCH (the obstruction, removed).
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStagePhaseCount_eq
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderPhaseCount_eq_countdown
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderPhaseCount_four
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadder_eq_ladder_phaseCount
-- well-typedness of the corrected object.
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderFold_wellTyped
-- STEP 0, PART 2: the per-stage coherence (recycled ladder ≡ `H 0 · crz fold`, record wires as controls).
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.measFixed_recFold
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.scCPhase_recFold_coherent
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.c_eval_recFold_crz_eq
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderFold_coherent
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_coherent
-- STEP 0, PART 2: the un-fakeable matrix witness (recycled coherent fold IS `crzFoldMatAt`).
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recCrzFold_eq_crzFoldMatAt
-- R1': the recycle invariant (wire 0 returns to |0⟩ after one recycled ladder stage).
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_ctrl_reset
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_ctrl_reset_right
-- R2': the recording-ladder-stage factorization (leading control ↦ |0⟩⟨0|, outcome recorded on rec k).
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone.recycledLadderStageRec_factorization

end FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
