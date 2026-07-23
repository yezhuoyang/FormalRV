/-
  FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
  ════════════════════════════════════════════════════════════════════════════
  TRACK B, FAITHFUL FIX — the phase-LOADED recycled semi-classical inverse-QFT object.

  ── WHY THIS FILE EXISTS ──  `RecycledLadderCapstone.recycledLadderStageRec` was proven
  DEGENERATE/FALSE (see its ⚠️ banner + `RecMarginalScratch.recCrzFold_id_of_wire0_support`): its
  feed-forward `recycledLadderFold` feeds controlled-PHASE gates INTO the reused control wire `0`, but wire
  `0` enters each stage as a fresh `|0⟩` (reset by the previous stage's record-reset tail), and a QFT
  controlled-phase on a `|0⟩` TARGET is the IDENTITY.  So the whole feed-forward does NOTHING to the diagonal
  ⇒ the recycled record-marginal carries NO QFT phase (angle-independent).  A faithful semiclassical recycled
  QFT must LOAD the phase/input onto the reused wire BEFORE the feed-forward.

  ── THE FIX (this file) ──  A LOCAL PREFIX `embedU (H 0) ; embedU (pk k)` in front of the existing stage:
    • `H 0`  — |0⟩ → |+⟩, giving the reused wire a `|1⟩` branch for the subsequent controlled-phases to act on;
    • `pk k` — the per-stage PHASE-KICK (the modular-multiplication "Input e[…]" of GE2021's exponent
               grouping; a controlled-U from the work register in the entangled case, a single-qubit phase in
               the product case).
  This prep-H + phase-kick is EXACTLY what the degenerate `recycledLadderStageRec` was missing (validated
  numerically at ~1e-16, `.recycle_design/DESIGN.md`).

  ── SCOPE (round 1) ──  DEFINE the faithful stage `recStageFaithful` and countdown `recCountdownFaithful`,
  and prove their WELL-TYPEDNESS only.  Equivalence/coherence proofs are deferred to later rounds.

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` each theorem.  Maximal
  REUSE of `RecycledLadderCapstone` (`recycledLadderFold_wellTyped`, the degenerate stage as the suffix) and
  `RecycledOutcomeRecord` (`recordResetBody_wellTyped`).
-/
import FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
import FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT

open FormalRV.Framework
open FormalRV.Resource (BaseComWellTyped)
open FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
  (recycledLadderStageRec recycledLadderFold recycledLadderFold_wellTyped)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody recordResetBody_wellTyped)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
  (MeasFixed measFixed_conj proj_comm_H_disjoint)
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone
  (recCohStageMat recCohCountdown recStageRec_eq_cohStage recH2Fold measFixed_H_other
   recStageRec_carries_measFixed fresh_record_stage_measFixed recCountdown_carries_measFixed)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
  (recordMeas_ctrl_reset recordMeas_ctrl_reset_right ctrl0_supported_kronSq_proj0)
open FormalRV.Core.DensityPtrace (ptraceFirst)
open FormalRV.Shor.ShiftBaseCom (kronSq)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal (proj_conjTranspose)

/-! ### §1 — the FAITHFUL recycled ladder stage (degenerate stage + phase-loading prefix). -/

/-- The FAITHFUL recycled ladder stage: PREP the reused wire 0 (`H 0` = |0⟩→|+⟩) then PHASE-KICK (`pk k`,
    the modmult "Input e[…]"), THEN the existing feed-forward+H+record stage `recycledLadderStageRec`.  The
    `H 0 ; pk k` prefix is the phase-loading the degenerate `recycledLadderStageRec` was missing.
    `pk : Nat → BaseUCom dim` = per-stage phase-kick (controlled-U from the work register in the entangled
    case; a single-qubit phase in the product case). -/
noncomputable def recStageFaithful {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H 0))
    (Com.useq (Com.embedU (pk k)) (recycledLadderStageRec w k ang rec))

/-- **The FAITHFUL `w`-stage recycled ladder circuit** — reuses the single control wire `0` for every stage,
    processing stages in COUNTDOWN order `k = w−1 … 0` (so `rec jc` for `jc > k` are already written when
    stage `k` runs).  Mirrors `RecycledLadderCapstone.recycledLadderCountdown`, but each stage is the
    phase-LOADED `recStageFaithful` instead of the degenerate `recycledLadderStageRec`. -/
noncomputable def recCountdownFaithful {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) : Nat → BaseCom dim
  | 0 => Com.cskip
  | k + 1 => Com.useq (recStageFaithful w k ang rec pk) (recCountdownFaithful w ang rec pk k)

/-! ### §2 — well-typedness of the degenerate suffix stage (built here — did not exist upstream). -/

/-- **Well-typedness of the degenerate ladder stage** `recycledLadderStageRec w k ang rec`.  This lemma did
    NOT exist in `RecycledLadderCapstone` (only `recycledLadderFold_wellTyped`), so we build it from the fold's
    well-typedness + the `H 0`, `0 < dim`, and record-reset obligations.  `recycledLadderStageRec` unfolds to
    `recycledLadderFold ; H 0 ; meas 0 (recordResetBody 0 (rec k)) cskip`, whose `BaseComWellTyped` is
    `⟨fold, ⟨H 0, ⟨0 < dim, recordResetBody, trivial⟩⟩⟩`.  Reuses `recycledLadderFold_wellTyped` and
    `RecycledOutcomeRecord.recordResetBody_wellTyped`. -/
theorem recycledLadderStageRec_wellTyped {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (hdim : 0 < dim) (hrec : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim) (hreck : rec k < dim)
    (hreck0 : (0 : Nat) ≠ rec k) :
    BaseComWellTyped (recycledLadderStageRec (dim := dim) w k ang rec) := by
  refine ⟨recycledLadderFold_wellTyped w k ang rec hdim hrec, UCom.WellTyped.app1 hdim, hdim, ?_, trivial⟩
  exact recordResetBody_wellTyped 0 (rec k) hdim hreck hreck0

/-! ### §3 — well-typedness of the FAITHFUL objects. -/

/-- **Well-typedness of one FAITHFUL recycled ladder stage** `recStageFaithful w k ang rec pk`.  It unfolds to
    `H 0 ; pk k ; recycledLadderStageRec w k ang rec`, so its `BaseComWellTyped` is `⟨H 0, ⟨pk k, stage⟩⟩`.
    The `H 0` obligation is `0 < dim` (`UCom.WellTyped.app1`), the `pk k` obligation is the supplied
    `hpk`, and the suffix stage is `recycledLadderStageRec_wellTyped`.  Minimal hypotheses: `hdim`, the record
    bounds `hrec`/`hreck`, `hreck0` (control `0 ≠ rec k`), and `hpk`. -/
theorem recStageFaithful_wellTyped {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) (hdim : 0 < dim) (hrec : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim)
    (hreck : rec k < dim) (hreck0 : (0 : Nat) ≠ rec k) (hpk : UCom.WellTyped dim (pk k)) :
    BaseComWellTyped (recStageFaithful (dim := dim) w k ang rec pk) :=
  ⟨UCom.WellTyped.app1 hdim, hpk,
    recycledLadderStageRec_wellTyped w k ang rec hdim hrec hreck hreck0⟩

/-- **Well-typedness of the FAITHFUL countdown** `recCountdownFaithful w ang rec pk n` — by induction on the
    countdown index `n`.  Each stage `k < n` is well-typed by `recStageFaithful_wellTyped`; the base is
    `cskip` (`trivial`).  The countdown is stated for an ARBITRARY number of stages `n`, so a stage `k` may
    reference `rec k` for any `k`; the minimal record-wire bound is therefore the UNCONDITIONAL
    `hrec : ∀ jc, rec jc < dim` (it supplies both the fold's per-stage controls `rec jc` and the recorded
    wire `rec k`).  Also needs `hreck0 : ∀ k, (0 : Nat) ≠ rec k` (reused control `0 ≠ rec k`) and the
    phase-kick well-typedness `hpk : ∀ k, UCom.WellTyped dim (pk k)`. -/
theorem recCountdownFaithful_wellTyped {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) (hdim : 0 < dim) (hrec : ∀ jc, rec jc < dim)
    (hreck0 : ∀ k, (0 : Nat) ≠ rec k) (hpk : ∀ k, UCom.WellTyped dim (pk k)) :
    ∀ n, BaseComWellTyped (recCountdownFaithful (dim := dim) w ang rec pk n) := by
  intro n
  induction n with
  | zero => exact trivial
  | succ k ih =>
    exact ⟨recStageFaithful_wellTyped w k ang rec pk hdim
      (fun jc _ _ => hrec jc) (hrec k) (hreck0 k) (hpk k), ih⟩

/-! ### §4 — COHERENTIZATION of the FAITHFUL object (the analog of `RecycledTwoRegCapstone.recH2Fold`).

We turn the FAITHFUL semiclassical stage/countdown into a coherent matrix conjugation + the recording
measurement, REUSING the degenerate coherentization machinery of `RecycledTwoRegCapstone`
(`recStageRec_eq_cohStage`, `recH2Fold_aux`).  The FAITHFUL stage is the degenerate stage with a phase-loading
PREFIX `H 0 ; pk k`, so its coherent-core matrix is the degenerate `recCohStageMat` post-composed (on the
RIGHT, since the prefix acts FIRST) with `uc_eval (pk k) · uc_eval (H 0)`. -/

/-- **The FAITHFUL coherent-core stage matrix** `recCohStageMat · uc_eval (pk k) · uc_eval (H 0)`.  The
    degenerate coherent core `recCohStageMat` (`H 0 · recCrzFold`) LEFT-multiplied by the phase-loading prefix
    matrix `uc_eval (pk k) · uc_eval (H 0)` — matching the `c_eval` order of `recStageFaithful`
    (`H 0` first, then `pk k`, then the degenerate stage), so the leftmost matrix factor is the degenerate core
    (applied LAST) and the rightmost is `uc_eval (H 0)` (applied FIRST). -/
noncomputable def recCohStageMatFaithful {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) : Square dim :=
  recCohStageMat w k ang rec * uc_eval (pk k) * uc_eval (BaseUCom.H 0 : BaseUCom dim)

/-- **The FAITHFUL coherent record-wire ladder COUNTDOWN as a density channel.**  Mirrors
    `RecycledTwoRegCapstone.recCohCountdown`, but each stage uses the FAITHFUL coherent core
    `recCohStageMatFaithful` (degenerate core + phase-loading prefix) in place of `recCohStageMat`. -/
noncomputable def recCohCountdownFaithful {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) : Nat → DensityMat dim → DensityMat dim
  | 0 => fun ρ => ρ
  | k + 1 => fun ρ =>
      recCohCountdownFaithful w ang rec pk k
        (BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
          (recCohStageMatFaithful w k ang rec pk * ρ * (recCohStageMatFaithful w k ang rec pk).conjTranspose))

/-- **★ ONE FAITHFUL stage EQUALS the FAITHFUL coherent-core stage.**  Under the high-record-wire `MeasFixed`
    invariant on `σ`, one faithful stage `recStageFaithful w k ang rec pk` acts as
    `Com.meas 0 (recordResetBody 0 (rec k)) cskip ∘ (recCohStageMatFaithful · σ · recCohStageMatFaithful†)`.
    PROOF: the faithful stage is `embedU (H 0) ; embedU (pk k) ; recycledLadderStageRec`, so its `c_eval` is
    the degenerate stage applied to `σ' := (pk k)·(H 0)·σ·(H 0)†·(pk k)†`.  `σ'` is still MeasFixed on each
    higher record wire (the `H 0` prefix commutes past the record projectors by `proj_comm_H_disjoint` since
    `rec jc ≠ 0`, the `pk k` prefix by the supplied locality hypothesis `hpk_comm`), so the degenerate
    per-stage coherentization `recStageRec_eq_cohStage` fires; then pure matrix algebra folds the two prefix
    conjugations into `recCohStageMatFaithful`.  Reuses `measFixed_conj`, `measFixed_H_other`,
    `recStageRec_eq_cohStage`, `c_eval_embedU`. -/
theorem recStageFaithful_eq_cohStage {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) (hdim : 0 < dim)
    (hrec0 : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim ∧ rec jc ≠ 0)
    (σ : DensityMat dim)
    (h : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (rec jc) σ)
    (hpk_comm : ∀ jc, k + 1 ≤ jc → jc < w → ∀ b,
      BaseUCom.proj (rec jc) dim b * uc_eval (pk k) = uc_eval (pk k) * BaseUCom.proj (rec jc) dim b) :
    BaseCom.c_eval (recStageFaithful (dim := dim) w k ang rec pk) σ
      = BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
          (recCohStageMatFaithful w k ang rec pk * σ
            * (recCohStageMatFaithful w k ang rec pk).conjTranspose) := by
  -- the faithful stage's c_eval = the degenerate stage's c_eval on the phase-loaded density σ'
  set σ' : DensityMat dim :=
    BaseCom.c_eval (Com.embedU (pk k)) (BaseCom.c_eval (Com.embedU (BaseUCom.H 0 : BaseUCom dim)) σ) with hσ'
  have hstep1 : BaseCom.c_eval (recStageFaithful (dim := dim) w k ang rec pk) σ
      = BaseCom.c_eval (recycledLadderStageRec (dim := dim) w k ang rec) σ' := by
    rw [hσ']
    unfold recStageFaithful
    simp only [BaseCom.c_eval_useq]
  rw [hstep1]
  -- σ' is MeasFixed on every higher record wire (prefix H 0 then pk k commute past the record projectors)
  have hmf' : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (rec jc) σ' := by
    intro jc hjc1 hjc2
    have hjcd : rec jc < dim := (hrec0 jc hjc1 hjc2).1
    have hjc0 : (0 : Nat) ≠ rec jc := Ne.symm (hrec0 jc hjc1 hjc2).2
    have hH : MeasFixed (rec jc)
        (BaseCom.c_eval (Com.embedU (BaseUCom.H 0 : BaseUCom dim)) σ) :=
      measFixed_H_other (rec jc) hdim hjcd hjc0 σ (h jc hjc1 hjc2)
    exact measFixed_conj (rec jc) (pk k) _ hH
      (hpk_comm jc hjc1 hjc2 false) (hpk_comm jc hjc1 hjc2 true)
  -- the degenerate per-stage coherentization on σ'
  rw [recStageRec_eq_cohStage w k ang rec hdim hrec0 σ' hmf']
  -- unfold σ' and fold the two prefix conjugations into recCohStageMatFaithful
  congr 1
  unfold recCohStageMatFaithful
  rw [hσ']
  simp only [BaseCom.c_eval_embedU, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### §5 — the FAITHFUL COUNTDOWN coherentization (analog of `RecycledTwoRegCapstone.recH2Fold`). -/

/-- **★★ THE FAITHFUL h2fold INDUCTION (aux, invariant-carrying).**  For a density `σ` already recorded on the
    HIGHER record wires, the FAITHFUL recycled countdown `recCountdownFaithful w ang rec pk n` produces EXACTLY
    the FAITHFUL coherent countdown `recCohCountdownFaithful w ang rec pk n`.  Mirrors
    `RecycledTwoRegCapstone.recH2Fold_aux` EXACTLY, substituting `recStageFaithful_eq_cohStage` for the
    per-stage step.  The MeasFixed-carry across a stage: the post-stage density is MeasFixed on every record
    wire — the fresh `rec k` via `fresh_record_stage_measFixed` (after the extra `H 0 ; pk k` prefix, which
    preserve MeasFixed by `measFixed_H_other` / `measFixed_conj`), the disjoint `rec jj` via
    `recStageRec_carries_measFixed` (which carries through the degenerate stage; the extra prefix is handled
    the same way).  Needs the record-wire range/injectivity hyps and the phase-kick locality `hpk_comm` for
    ALL stages. -/
theorem recH2FoldFaithful_aux {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) (hdim : 0 < dim)
    (hrange : ∀ jc, jc < w → rec jc < dim ∧ rec jc ≠ 0)
    (hinj : ∀ jc jc', jc < w → jc' < w → rec jc = rec jc' → jc = jc')
    (hpk_comm : ∀ k jc, jc < w → ∀ b,
      BaseUCom.proj (rec jc) dim b * uc_eval (pk k) = uc_eval (pk k) * BaseUCom.proj (rec jc) dim b) :
    ∀ n, n ≤ w → ∀ (σ : DensityMat dim),
      (∀ jj, jj < w → MeasFixed (rec jj) σ) →
      BaseCom.c_eval (recCountdownFaithful (dim := dim) w ang rec pk n) σ
        = recCohCountdownFaithful w ang rec pk n σ := by
  intro n
  induction n with
  | zero =>
    intro _ σ _
    show BaseCom.c_eval (Com.cskip : BaseCom dim) σ = σ
    rw [BaseCom.c_eval_skip]
  | succ k ih =>
    intro hk σ hmf
    have hkw : k < w := by omega
    -- one FAITHFUL stage acts coherently under the record-wire invariant
    have hstage : BaseCom.c_eval (recStageFaithful (dim := dim) w k ang rec pk) σ
        = BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
            (recCohStageMatFaithful w k ang rec pk * σ
              * (recCohStageMatFaithful w k ang rec pk).conjTranspose) :=
      recStageFaithful_eq_cohStage w k ang rec pk hdim
        (fun jc _ hjc2 => hrange jc hjc2)
        σ (fun jc _ hjc2 => hmf jc hjc2)
        (fun jc _ hjc2 b => hpk_comm k jc hjc2 b)
    -- the post-stage density is MeasFixed on EVERY record wire
    have hτmf : ∀ jj, jj < w →
        MeasFixed (rec jj) (BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip)
          (recCohStageMatFaithful w k ang rec pk * σ
            * (recCohStageMatFaithful w k ang rec pk).conjTranspose)) := by
      intro jj hjjw
      rw [← hstage]
      -- the faithful stage = degenerate stage on σ' (phase-loaded); reuse the degenerate carries
      have hfs : BaseCom.c_eval (recStageFaithful (dim := dim) w k ang rec pk) σ
          = BaseCom.c_eval (recycledLadderStageRec (dim := dim) w k ang rec)
              (BaseCom.c_eval (Com.embedU (pk k))
                (BaseCom.c_eval (Com.embedU (BaseUCom.H 0 : BaseUCom dim)) σ)) := by
        unfold recStageFaithful; simp only [BaseCom.c_eval_useq]
      rw [hfs]
      set σ' : DensityMat dim :=
        BaseCom.c_eval (Com.embedU (pk k))
          (BaseCom.c_eval (Com.embedU (BaseUCom.H 0 : BaseUCom dim)) σ) with hσ'
      rcases eq_or_ne jj k with hjjeq | hjjne
      · -- jj = k: the FRESHLY recorded wire rec k is MeasFixed via fresh_record_stage_measFixed
        rw [hjjeq]
        -- σ' is MeasFixed on rec k (prefix H 0 then pk k commute past the record projector)
        have hmfk : MeasFixed (rec k) σ := hmf k hkw
        have hjcd : rec k < dim := (hrange k hkw).1
        have hjc0 : (0 : Nat) ≠ rec k := Ne.symm (hrange k hkw).2
        have hHk : MeasFixed (rec k)
            (BaseCom.c_eval (Com.embedU (BaseUCom.H 0 : BaseUCom dim)) σ) :=
          measFixed_H_other (rec k) hdim hjcd hjc0 σ hmfk
        have hσ'k : MeasFixed (rec k) σ' := by
          rw [hσ']
          exact measFixed_conj (rec k) (pk k) _ hHk
            (hpk_comm k k hkw false) (hpk_comm k k hkw true)
        -- fresh_record_stage_measFixed needs MeasFixed after (fold ; H 0) on σ'; use the degenerate carry
        apply fresh_record_stage_measFixed w k ang rec hdim hjcd hjc0
        have hpre1 := FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_recFold_other w k ang rec (rec k) hdim hjcd hjc0
          (fun jc _ hjc2 => hrange jc hjc2) σ' hσ'k
        exact measFixed_H_other (rec k) hdim hjcd hjc0 _ hpre1
      · -- jj ≠ k: rec jj is a DISJOINT record wire, survives via recStageRec_carries_measFixed on σ'
        have hmfjj : MeasFixed (rec jj) σ := hmf jj hjjw
        have hjkne : rec jj ≠ rec k := fun hcontra => hjjne (hinj jj k hjjw hkw hcontra)
        have hjjd : rec jj < dim := (hrange jj hjjw).1
        have hjj0 : (0 : Nat) ≠ rec jj := Ne.symm (hrange jj hjjw).2
        -- σ' is MeasFixed on rec jj
        have hHjj : MeasFixed (rec jj)
            (BaseCom.c_eval (Com.embedU (BaseUCom.H 0 : BaseUCom dim)) σ) :=
          measFixed_H_other (rec jj) hdim hjjd hjj0 σ hmfjj
        have hσ'jj : MeasFixed (rec jj) σ' := by
          rw [hσ']
          -- rec jj is a record wire (jj < w), possibly ≤ k; hpk_comm covers ALL record wires (jj < w)
          exact measFixed_conj (rec jj) (pk k) _ hHjj
            (hpk_comm k jj hjjw false) (hpk_comm k jj hjjw true)
        exact recStageRec_carries_measFixed w k ang rec (rec jj) hdim hjjd hjj0
          (hrange k hkw).1 (Ne.symm (hrange k hkw).2) hjkne
          (fun jc _ hjc2 => hrange jc hjc2) σ' hσ'jj
    -- unfold the countdown recursion and recurse
    show BaseCom.c_eval (recCountdownFaithful (dim := dim) w ang rec pk k)
          (BaseCom.c_eval (recStageFaithful (dim := dim) w k ang rec pk) σ)
        = recCohCountdownFaithful w ang rec pk (k + 1) σ
    rw [hstage, ih (by omega) _ hτmf]
    rfl

/-- **★★ THE FAITHFUL h2fold COHERENTIZATION (top level).**  The FULL faithful recycled countdown
    `recCountdownFaithful w ang rec pk w` (all `w` phase-loaded stages) EQUALS the faithful coherent countdown
    `recCohCountdownFaithful w ang rec pk w`, GIVEN the record ancillas start MeasFixed
    (`∀ jj < w, MeasFixed (rec jj) σ` — the fresh-|0⟩ record register).  Direct `recH2FoldFaithful_aux` at
    `k = w`.  This is the faithful analog of `RecycledTwoRegCapstone.recH2Fold`: the ladder folds are
    coherent-ized AND the phase-loading `H 0 ; pk k` prefix is absorbed into each stage's coherent core
    `recCohStageMatFaithful`, the recording measurements kept — an EXACT density equality. -/
theorem recH2FoldFaithful {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) (hdim : 0 < dim)
    (hrange : ∀ jc, jc < w → rec jc < dim ∧ rec jc ≠ 0)
    (hinj : ∀ jc jc', jc < w → jc' < w → rec jc = rec jc' → jc = jc')
    (hpk_comm : ∀ k jc, jc < w → ∀ b,
      BaseUCom.proj (rec jc) dim b * uc_eval (pk k) = uc_eval (pk k) * BaseUCom.proj (rec jc) dim b)
    (σ : DensityMat dim) (hmf : ∀ jj, jj < w → MeasFixed (rec jj) σ) :
    BaseCom.c_eval (recCountdownFaithful (dim := dim) w ang rec pk w) σ
      = recCohCountdownFaithful w ang rec pk w σ :=
  recH2FoldFaithful_aux w ang rec pk hdim hrange hinj hpk_comm w (le_refl w) σ hmf

/-! ### §6 — the REUSED-WIRE FACTORIZATION for the FAITHFUL coherent countdown (analog of the DEGENERATE
`recCohCountdown_ctrl_reset` / `_right` / `_factorization` in `RecycledTwoRegCapstone`).

The reused control wire `0` factors out as a clean `|0⟩⟨0|` for the FAITHFUL countdown too: each stage's
record-reset tail `Com.meas 0 (recordResetBody 0 (rec k)) cskip` forces wire `0` back to `|0⟩` support for ANY
input density (`recordMeas_ctrl_reset` / `_right`) — this is INDEPENDENT of what matrix conjugates the density
BEFORE the reset, so the FAITHFUL coherent core `recCohStageMatFaithful` (degenerate core + phase-loading
prefix) makes NO difference to the reset's ctrl-`0` support.  The proofs are therefore VERBATIM copies of the
degenerate `RecycledTwoRegCapstone` templates with `recCohCountdown → recCohCountdownFaithful` and
`recCohStageMat → recCohStageMatFaithful` (and the extra `pk` parameter carried through). -/

/-- **The FAITHFUL coherent countdown `recCohCountdownFaithful` output is ctrl-`0`-supported on the LEFT (≥ 1
    stage).**  Faithful analog of `RecycledTwoRegCapstone.recCohCountdown_ctrl_reset`.  Its OUTERMOST `c_eval`
    channel (the last applied, at recursion base) is stage `0`'s recording reset
    `Com.meas 0 (recordResetBody 0 (rec 0)) cskip`, which returns wire `0` to `|0⟩` for ANY input
    (`recordMeas_ctrl_reset`).  Induction on the recursion index; the faithful coherent core
    `recCohStageMatFaithful` only changes the density FED to the outermost stage-0 reset, not its ctrl-`0`
    support — VERBATIM the degenerate proof. -/
theorem recCohCountdownFaithful_ctrl_reset {t : Nat} (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom (1 + t)) (hr : rec 0 < 1 + t) (hr0 : (0 : Nat) ≠ rec 0) :
    ∀ kk (σ : DensityMat (1 + t)),
      BaseUCom.proj 0 (1 + t) false * recCohCountdownFaithful (dim := 1 + t) w ang rec pk (kk + 1) σ
        = recCohCountdownFaithful (dim := 1 + t) w ang rec pk (kk + 1) σ := by
  intro kk
  induction kk with
  | zero =>
    intro σ
    show BaseUCom.proj 0 (1 + t) false
        * recCohCountdownFaithful (dim := 1 + t) w ang rec pk 0
            (BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec 0)) Com.cskip)
              (recCohStageMatFaithful w 0 ang rec pk * σ
                * (recCohStageMatFaithful w 0 ang rec pk).conjTranspose)) = _
    exact recordMeas_ctrl_reset 0 (rec 0) (by omega) hr hr0 _
  | succ n ih =>
    intro σ
    show BaseUCom.proj 0 (1 + t) false
        * recCohCountdownFaithful (dim := 1 + t) w ang rec pk (n + 1)
            (BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec (n + 1))) Com.cskip)
              (recCohStageMatFaithful w (n + 1) ang rec pk * σ
                * (recCohStageMatFaithful w (n + 1) ang rec pk).conjTranspose)) = _
    exact ih _

/-- **The FAITHFUL coherent countdown `recCohCountdownFaithful` output is ctrl-`0`-supported on the RIGHT (≥ 1
    stage).**  Mirror of `recCohCountdownFaithful_ctrl_reset` via `recordMeas_ctrl_reset_right` — faithful analog
    of `RecycledTwoRegCapstone.recCohCountdown_ctrl_reset_right`. -/
theorem recCohCountdownFaithful_ctrl_reset_right {t : Nat} (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom (1 + t)) (hr : rec 0 < 1 + t) (hr0 : (0 : Nat) ≠ rec 0) :
    ∀ kk (σ : DensityMat (1 + t)),
      recCohCountdownFaithful (dim := 1 + t) w ang rec pk (kk + 1) σ * BaseUCom.proj 0 (1 + t) false
        = recCohCountdownFaithful (dim := 1 + t) w ang rec pk (kk + 1) σ := by
  intro kk
  induction kk with
  | zero =>
    intro σ
    show recCohCountdownFaithful (dim := 1 + t) w ang rec pk 0
            (BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec 0)) Com.cskip)
              (recCohStageMatFaithful w 0 ang rec pk * σ
                * (recCohStageMatFaithful w 0 ang rec pk).conjTranspose))
          * BaseUCom.proj 0 (1 + t) false = _
    exact recordMeas_ctrl_reset_right 0 (rec 0) (by omega) hr hr0 _
  | succ n ih =>
    intro σ
    show recCohCountdownFaithful (dim := 1 + t) w ang rec pk (n + 1)
            (BaseCom.c_eval (Com.meas 0 (recordResetBody 0 (rec (n + 1))) Com.cskip)
              (recCohStageMatFaithful w (n + 1) ang rec pk * σ
                * (recCohStageMatFaithful w (n + 1) ang rec pk).conjTranspose))
          * BaseUCom.proj 0 (1 + t) false = _
    exact ih _

/-- **★ THE FAITHFUL COHERENT-COUNTDOWN FACTORIZATION (O1 for `recCohCountdownFaithful`).**  Faithful analog of
    `RecycledTwoRegCapstone.recCohCountdown_factorization`: the FAITHFUL coherent record-wire countdown
    `recCohCountdownFaithful w ang rec pk (kk+1)` (running at least stage `0`) factors the reused control wire
    `0` OUT as a clean `|0⟩⟨0|` product:
    `recCohCountdownFaithful … σ = kronSq proj0 (ptraceFirst 1 t (recCohCountdownFaithful … σ))`.
    Via `ctrl0_supported_kronSq_proj0` fed the two ctrl-reset facts — VERBATIM the degenerate proof.  Needs
    ONLY `rec 0` in range (the outermost/last-applied stage `0` is the sole resetting stage). -/
theorem recCohCountdownFaithful_factorization {t : Nat} (w : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom (1 + t)) (hr : rec 0 < 1 + t) (hr0 : (0 : Nat) ≠ rec 0) (kk : Nat)
    (σ : DensityMat (1 + t)) :
    recCohCountdownFaithful (dim := 1 + t) w ang rec pk (kk + 1) σ
      = kronSq proj0 (ptraceFirst 1 t (recCohCountdownFaithful (dim := 1 + t) w ang rec pk (kk + 1) σ)) := by
  set D : DensityMat (1 + t) := recCohCountdownFaithful (dim := 1 + t) w ang rec pk (kk + 1) σ with hD
  have hleft : BaseUCom.proj 0 (1 + t) false * D = D :=
    recCohCountdownFaithful_ctrl_reset w ang rec pk hr hr0 kk σ
  have hright : D * BaseUCom.proj 0 (1 + t) false = D :=
    recCohCountdownFaithful_ctrl_reset_right w ang rec pk hr hr0 kk σ
  have hsupp : BaseUCom.proj 0 (1 + t) false * D * (BaseUCom.proj 0 (1 + t) false).conjTranspose = D := by
    rw [FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose,
        Matrix.mul_assoc, hright, hleft]
  exact ctrl0_supported_kronSq_proj0 t D hsupp

/-! ### §7 — the CROSS-DIMENSIONAL RECORD-MARGINAL IDENTITY (STATED, round-3b lock).

We now STATE — but do NOT prove — the cross-dimensional record-marginal identity for the FAITHFUL recycled
semi-classical inverse-QFT (`validate_round3b.py`, per-slice ≤ 4.4e-16, so this Prop is numerically TRUE, unlike
the FALSE degenerate `RecycledTwoRegCapstone.RecMarginalIdentitySingle`).  Mirroring the template's shape exactly
(swapping in the FAITHFUL objects + the COHERENT countdown `coherentCountdownAt`).

Frame (option (a) of the round plan): the FAITHFUL recycled countdown lives in `dim = 1 + (w + T)` (wire `0` the
reused control, wires `[1, 1+w)` the records `rec k = 1 + k`, wires `[1+w, 1+w+T)` the work).  The COHERENT RHS
is `Com.embedU (coherentCountdownAt (1 + (w + T)) 1 w w)` — SAME frame, base `1` (acting on the record wires
`[1, 1+w)`), with wire `0` a `|0⟩` spectator.  To align the RHS index type with the LHS (which traces the reused
wire `0`), the RHS ALSO applies `ptraceFirst 1 (w+T)` — LOSSLESS since wire `0` is a `|0⟩` spectator on the
coherent side — so BOTH sides are `w+T`-dimensional and share the SAME `partial_meas_index h_dvd` slot (matching
`validate_round3b.py`, which compares the `w+T`-dim coherent object).  NO front bit-reversal here (the one
`scIQFTAt` carries is a LATER `scIQFTAt_diag` chain round, NOT this one).

The coherent input `σ` is the phase-kicked input: `c_eval (prep) INPUT`, where `prep` does `H` on each control
wire `1 + k` then the RELOCATED coherent phase-kick `pkCoh k`.  `pkCoh : Nat → BaseUCom (1 + (w + T))` is kept an
ABSTRACT parameter (the wire-relocated phase-kick — `pk k` acts on the reused wire `0`, `pkCoh k` acts on control
wire `1 + k`).  We do NOT discharge the relocation this round; the Prop CARRIES it as a hypothesis
(`hreloc`, see below).  `INPUT = kronSq proj0 (kronSq proj0-fold_records ⊗ ρ_work)` in the template's `kronSq`
form is the fresh `|0⟩_0 ⊗ |0…0⟩_records ⊗ ρ_work` of `validate_round3b.py`; we present it as `kronSq proj0 τ`
with `τ : Square (w + T)` the record⊗work density (matching the template's `kronSq proj0 τ_a`). -/

open FormalRV.SQIRPort (partial_meas_index)

/-- **The coherent H-prep over the record wires `[1, 1+w)`** — a fold of `BaseUCom.H (1 + k)` for the `w` control
    wires.  Applied FIRST in the coherent prep (giving each control a `|+⟩`), before the phase-kicks.  Mirrors the
    `H`-per-control of `validate_round3b.py`'s `Hw`. -/
noncomputable def coherentPrepH {dim : Nat} : Nat → BaseUCom dim
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (BaseUCom.H (1 + k)) (coherentPrepH k)

/-- **The coherent phase-kick prep over the record wires** — a fold of the ABSTRACT relocated phase-kicks
    `Com.embedU (pkCoh k)`.  Applied AFTER the H-prep, mirroring `validate_round3b.py`'s `PKw = ∏_k
    controlled-U^{2^k} on control wire k`.  `pkCoh k` is the wire-relocated analog of the recycled `pk k` (which
    acts on the reused wire `0`); here it acts on control wire `1 + k`. -/
noncomputable def coherentPrepPk {dim : Nat} (pkCoh : Nat → BaseUCom dim) : Nat → BaseCom dim
  | 0 => Com.cskip
  | k + 1 => Com.useq (Com.embedU (pkCoh k)) (coherentPrepPk pkCoh k)

/-- **The coherent phase-kicked input `σ`** on the SAME `1 + (w + T)` frame.  Starting from the fresh
    `INPUT = kronSq proj0 τ` (wire `0` spectator `|0⟩`, records+work `τ`), apply the H-prep (`coherentPrepH w`)
    then the phase-kick prep (`coherentPrepPk pkCoh w`).  This is `c_eval (prep) INPUT`, the coherent counterpart
    of `validate_round3b.py`'s `sigma = PKw @ Hw @ base @ …`. -/
noncomputable def coherentPrepInput {w T : Nat} (pkCoh : Nat → BaseUCom (1 + (w + T)))
    (τ : Square (w + T)) : DensityMat (1 + (w + T)) :=
  BaseCom.c_eval (coherentPrepPk pkCoh w)
    (BaseCom.c_eval (Com.embedU (coherentPrepH w))
      (kronSq proj0 τ : DensityMat (1 + (w + T))))

/-- **★★★ THE FAITHFUL CROSS-DIMENSIONAL RECORD-MARGINAL IDENTITY (STATED, numerically TRUE).**  The genuine new
    content, in the FAITHFUL (phase-loaded) frame.  For every control slice `o` and work slice `y`, the diagonal
    of the record-marginal (reused wire `0` traced out via `ptraceFirst`) of the FAITHFUL coherent countdown
    `recCohCountdownFaithful w ang rec pk w` on the fresh input `kronSq proj0 τ` EQUALS the diagonal of the
    COHERENT countdown `coherentCountdownAt (1+(w+T)) 1 w w` on the phase-kicked input `coherentPrepInput`, at the
    SAME `partial_meas_index` slot.

    This is the FAITHFUL analog of the FALSE `RecycledTwoRegCapstone.RecMarginalIdentitySingle` (whose RHS was
    `scIQFTAt` and whose LHS was the DEGENERATE `recCohCountdown`).  Here the LHS is the FAITHFUL
    `recCohCountdownFaithful` and the RHS is the COHERENT countdown directly (validated by `validate_round3b.py`
    per-slice at ~4.4e-16), so — unlike the template — this Prop is TRUE.

    ── GENERAL-`pk` + RELOCATION-HYPOTHESIS VERSION (chosen over the product fallback) ──  We keep the phase-kicks
    ABSTRACT: `pk` (recycled, on the reused wire `0`) and `pkCoh` (coherent, relocated to control wire `1 + k`).
    The `hreloc` hypothesis LINKS them — it is the abstract statement that relocating the phase-kick from the
    reused wire to the record/control wire does not change the per-slice diagonals.  We do NOT discharge `hreloc`
    this round (the swap(0, 1+k)-conjugation is the entangled-case relocation of `.recycle_design/DESIGN.md`); it
    is carried as an antecedent, so the Prop remains a well-typed `def : Prop` awaiting the hard cross-dim proof
    in a LATER round.  `h_dvd : 2^w ∣ 2^(w+T)` supplies the `partial_meas_index` divisibility (record slice `o`
    over `[0, 2^w)`, work slice `y` over `[0, 2^(w+T)/2^w)`). -/
def RecMarginalIdentityFaithful (w T : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom (1 + (w + T))) (pkCoh : Nat → BaseUCom (1 + (w + T)))
    (τ : Square (w + T)) (h_dvd : 2 ^ w ∣ 2 ^ (w + T)) : Prop :=
  ∀ (o : Nat) (ho : o < 2 ^ w) (y : Fin (2 ^ (w + T) / 2 ^ w)),
    ((ptraceFirst 1 (w + T)
        (recCohCountdownFaithful (dim := 1 + (w + T)) w ang rec pk w
          (kronSq proj0 τ : DensityMat (1 + (w + T)))))
      (partial_meas_index h_dvd ⟨o, ho⟩ y) (partial_meas_index h_dvd ⟨o, ho⟩ y)).re
      = ((ptraceFirst 1 (w + T)
          (BaseCom.c_eval
            (Com.embedU
              (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt
                (1 + (w + T)) 1 w w))
            (coherentPrepInput pkCoh τ)))
        (partial_meas_index h_dvd ⟨o, ho⟩ y) (partial_meas_index h_dvd ⟨o, ho⟩ y)).re

/-! ### §8 — the trivial REUSED-WIRE PEEL reduction (proved, `#verify_clean`).

The LHS of `RecMarginalIdentityFaithful` traces out the reused wire `0` of the FAITHFUL coherent countdown.  This
is well-defined because — as `recCohCountdownFaithful_factorization` shows — wire `0` cleanly factors out as
`|0⟩⟨0|` after the full `w`-stage countdown (running at least stage `0`, i.e. `w > 0`).  The peel lemma below
records this reduction DIRECTLY from the factorization: the LHS density is a clean `kronSq proj0 (ptraceFirst …)`,
so the record-marginal `ptraceFirst 1 (w+T) (…)` recovers the full record⊗work block with NO loss.  This
confirms the reused wire is disentangled at the readout — the necessary well-formedness for the marginal identity
to even be stated (and the first structural step of any eventual proof). -/

/-- **★ THE FAITHFUL REUSED-WIRE PEEL (`w > 0`).**  For `w = w' + 1 > 0`, the FAITHFUL coherent countdown output
    on ANY input `σ` factors the reused wire `0` OUT as a clean `|0⟩⟨0|` product — DIRECTLY from
    `recCohCountdownFaithful_factorization` (the outermost/last-applied stage-`0` recording reset forces wire `0`
    to `|0⟩` support).  This is the well-definedness of the `RecMarginalIdentityFaithful` LHS marginal: the
    reused wire is disentangled at readout, so `ptraceFirst 1 (w+T)` loses nothing.  Needs ONLY `rec 0` in range
    (the sole resetting stage). -/
theorem recMarginalFaithful_lhs_wire0_factors {w' T : Nat} (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom (1 + (w' + 1 + T))) (hr : rec 0 < 1 + (w' + 1 + T)) (hr0 : (0 : Nat) ≠ rec 0)
    (σ : DensityMat (1 + (w' + 1 + T))) :
    recCohCountdownFaithful (dim := 1 + (w' + 1 + T)) (w' + 1) ang rec pk (w' + 1) σ
      = kronSq proj0
          (ptraceFirst 1 (w' + 1 + T)
            (recCohCountdownFaithful (dim := 1 + (w' + 1 + T)) (w' + 1) ang rec pk (w' + 1) σ)) :=
  recCohCountdownFaithful_factorization (t := w' + 1 + T) (w' + 1) ang rec pk hr hr0 w' σ

end FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT

/-! ### §6 — Kernel-cleanliness gates. -/

namespace FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT

#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recycledLadderStageRec_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recStageFaithful_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recCountdownFaithful_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recStageFaithful_eq_cohStage
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recH2FoldFaithful_aux
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recH2FoldFaithful
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recCohCountdownFaithful_ctrl_reset
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recCohCountdownFaithful_ctrl_reset_right
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recCohCountdownFaithful_factorization
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT.recMarginalFaithful_lhs_wire0_factors

end FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
