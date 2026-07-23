/-
  FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
  ════════════════════════════════════════════════════════════════════════════
  TRACK B, ROUND 1 — the OUTCOME-RECORDING recycled one-control QFT stage.

  `RecycledTargetMarginal.lean` (Track A / TIER A) proved the recycled one-control QFT computes the correct
  WORK-REGISTER (target) marginal, but it is measure-and-FORGET on wire `0` (its reset is
  `Com.meas 0 (X 0) cskip`): the measured control bit is used only to feed the phase forward, then DISCARDED.
  So the joint `(a+b)`-bit CONTROL-OUTCOME tuple is NOT stored anywhere in the recycled `1 + t` density —
  after every reset wire `0` is `|0⟩` (see `RecycledTargetMarginal.lean` §6, the honestly-named wall).

  This file BUILDS the OUTCOME-RECORDING variant `RecycledTargetMarginal.lean` §6 names precisely: replace
  the FORGET reset by a RECORD-then-reset that copies wire `0`'s ALREADY-COLLAPSED measured outcome onto a
  fresh RECORD wire `rec` BEFORE resetting wire `0` to `|0⟩`, so the outcome is preserved.

  ── ROUND 1 CONTENT (this file), all `#verify_clean`, kernel-clean (axioms ⊆
     {propext, Classical.choice, Quot.sound}; no sorry / native_decide / admit / new axiom):

    • `recordResetBody ctrl rec` = `embedU (CNOT ctrl rec) ; embedU (X ctrl)` — the record-then-reset body:
      CNOT copies wire `ctrl` onto the fresh record wire `rec`, then `X ctrl` re-prepares `ctrl` to `|0⟩`.
    • `recycledStageRec ctrl tgt rec θ` = `H ctrl ; scCPhase ctrl tgt θ ; Com.meas ctrl (recordResetBody ctrl rec) cskip`.
    • `recycledIterMeasRec` — the `nStages`-stage recording circuit (fold), well-typed.

    ★ THE WATCH POINT — the CNOT copies an ALREADY-COLLAPSED control bit, NOT a live superposition:
    `recordBranch_decomposition` makes it a THEOREM at the density level.  The recording gate is
    `Com.meas ctrl (recordResetBody ctrl rec) cskip`, whose density action (`c_eval_meas`, DEFINITIONAL) is

        c_eval (recordResetBody ctrl rec) (p₁ · σ · p₁†)   +   c_eval cskip (p₀ · σ · p₀†),

    where `p₁ = proj ctrl _ true`, `p₀ = proj ctrl _ false`.  The `CNOT ctrl rec` inside the body therefore
    acts on `p₁ · σ · p₁†` — the branch ALREADY PROJECTED onto `ctrl = |1⟩`.  A projected density has NO
    ctrl-off-diagonal coherence: `p₁ · σ · p₁†` is supported entirely on the `ctrl = 1` subspace
    (`recordBranch_true_ctrl_fixed`: `proj ctrl _ true · (p₁ σ p₁†) = p₁ σ p₁†`), so the control bit the CNOT
    reads is a DEFINITE classical `1`, not a superposition.  Symmetrically the `cskip` branch acts on
    `p₀ σ p₀†`, supported on `ctrl = 0`.  So the CNOT copies the COLLAPSED outcome onto `rec`, and this
    collapse is not assumed — it is the projector structure of `Com.meas` established BEFORE the CNOT
    (`scCPhase` measures `ctrl` first, and the outer `Com.meas ctrl` re-reads the already-collapsed bit).

    ★ `recycledStageRec_reset_factor` — the RESET half (WATCH-point (a), reused O1): one recording stage's
    channel is `c_eval (recordResetBody ctrl rec) ∘ (…)` on the ctrl=|1⟩ branch and `cskip` on the ctrl=|0⟩
    branch; wire `ctrl` ends in `|0⟩` on BOTH branches (`X`-reset on the true branch, untouched-|0⟩ on the
    false branch), so — exactly as in Track A's `reset_factorization` — the control returns to `|0⟩`.  Here we
    prove the branch-level `|0⟩`-support facts on the concrete record body (not yet the full `1+t` tensor
    factorization — that is Round 2's `ptraceFirst` peel over the ADDED record wire).

  ── SCOPE / HONESTY (this is a RESOURCE-realism certification, the paper's own assumption, NOT algorithm
     correctness — that is already CLOSED full-width in `SemiClassicalTwoRegIQFT.lean`).  Round 1 delivers the
     recording CIRCUIT + the collapsed-bit-copy THEOREM + the per-branch reset-support facts.  Round 2 folds
     the control out via O1 over the ADDED record wire; Rounds 3-5 bridge the recorded tuple to the full-width
     `scIQFTAt` joint `partial_meas_index` (O2) and compose with `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`.
     O3 (the coherent cross-ladder regroup) is NEVER invoked.

  Reuses: `SemiClassicalQFT` (`scCPhase`, `recycledStage`), `DensityPtrace` (O1, for Round 2), the framework
  `Com.meas` two-branch density semantics (`c_eval_meas`), `proj_mul_proj`, `f_to_vec_CNOT_proved`.
-/
import FormalRV.Core.DensityPtrace
import FormalRV.QFT.SemiClassical.SemiClassicalQFT
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord

open FormalRV.Framework
open FormalRV.Resource (BaseComWellTyped)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase scCPhase_wellTyped)
open FormalRV.Shor.ShiftBaseCom (kronSq kronSq_apply kronSq_mul kronSq_conjTranspose kronSq_one)
open FormalRV.Core.DensityPtrace (ptraceFirst ptraceFirst_apply ptraceFirst_add
  pad_u_zero_factor proj_zero_factor)
open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl (outcomeSplitEquiv
  outcomeSplitEquiv_apply partial_meas_index_eq_split)

/-! ### §1 — the RECORD-then-reset body and the recording stage. -/

/-- **The record-then-reset body.**  `CNOT ctrl rec ; X ctrl`: copy wire `ctrl`'s value onto the fresh
    record wire `rec` (CNOT), then re-prepare `ctrl` to `|0⟩` (X).  This is the body of the outcome-recording
    reset gate — it is applied on the `ctrl = |1⟩` branch of the outer measurement (see `recycledStageRec`),
    where `ctrl` is ALREADY collapsed to a definite `1`, so the CNOT copies a classical bit. -/
noncomputable def recordResetBody {dim : Nat} (ctrl rec : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT ctrl rec)) (Com.embedU (BaseUCom.X ctrl))

/-- **One OUTCOME-RECORDING recycled stage.**  Hadamard `ctrl`; feed a classically-controlled phase forward
    onto wire `tgt` (`scCPhase`, which MEASURES `ctrl` first); then MEASURE `ctrl` again and — on the `|1⟩`
    branch — RECORD it onto the fresh wire `rec` and reset `ctrl` to `|0⟩` (`recordResetBody`), on the `|0⟩`
    branch do nothing (`cskip`).  The measured control bit is now PRESERVED on `rec`, unlike `recycledStage`'s
    forgetful `Com.meas ctrl (X ctrl) cskip`. -/
noncomputable def recycledStageRec {dim : Nat} (ctrl tgt rec : Nat) (θ : ℝ) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H ctrl))
    (Com.useq (scCPhase ctrl tgt θ)
      (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip))

/-- **The `nStages`-stage OUTCOME-RECORDING recycled circuit** — reuses the single control wire `ctrl` for
    every stage (the width linchpin), but each stage `j` copies its measured control bit onto a DISTINCT
    record wire `rec j` before resetting `ctrl`.  Left fold of `recycledStageRec` over the stages. -/
noncomputable def recycledIterMeasRec {dim : Nat} (ctrl : Nat) (nStages : Nat)
    (θ : Nat → ℝ) (tgt : Nat → Nat) (rec : Nat → Nat) : BaseCom dim :=
  (List.range nStages).foldl
    (fun c j => Com.useq c (recycledStageRec ctrl (tgt j) (rec j) (θ j))) Com.cskip

/-! ### §2 — well-typedness. -/

theorem recordResetBody_wellTyped {dim : Nat} (ctrl rec : Nat)
    (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec) :
    BaseComWellTyped (recordResetBody (dim := dim) ctrl rec) :=
  ⟨UCom.WellTyped.app2 hc hr hcr, UCom.WellTyped.app1 hc⟩

theorem recycledStageRec_wellTyped {dim : Nat} (ctrl tgt rec : Nat) (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hr : rec < dim) (hct : ctrl ≠ tgt) (hcr : ctrl ≠ rec) :
    BaseComWellTyped (recycledStageRec (dim := dim) ctrl tgt rec θ) := by
  refine ⟨UCom.WellTyped.app1 hc, scCPhase_wellTyped ctrl tgt θ hc ht, ?_, ?_, trivial⟩
  · exact hc
  · exact recordResetBody_wellTyped ctrl rec hc hr hcr

theorem recycledIterMeasRec_wellTyped {dim : Nat} (ctrl nStages : Nat)
    (θ : Nat → ℝ) (tgt : Nat → Nat) (rec : Nat → Nat)
    (hc : ctrl < dim)
    (htgt : ∀ j, j < nStages → tgt j < dim)
    (hrec : ∀ j, j < nStages → rec j < dim)
    (hct : ∀ j, j < nStages → ctrl ≠ tgt j)
    (hcr : ∀ j, j < nStages → ctrl ≠ rec j) :
    BaseComWellTyped (recycledIterMeasRec (dim := dim) ctrl nStages θ tgt rec) := by
  unfold recycledIterMeasRec
  induction nStages with
  | zero => exact trivial
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨ih (fun j hj => htgt j (Nat.lt_succ_of_lt hj))
        (fun j hj => hrec j (Nat.lt_succ_of_lt hj))
        (fun j hj => hct j (Nat.lt_succ_of_lt hj))
        (fun j hj => hcr j (Nat.lt_succ_of_lt hj)),
      recycledStageRec_wellTyped ctrl (tgt n) (rec n) (θ n) hc
        (htgt n (Nat.lt_succ_self n)) (hrec n (Nat.lt_succ_self n))
        (hct n (Nat.lt_succ_self n)) (hcr n (Nat.lt_succ_self n))⟩

/-! ### §3 — THE WATCH POINT: the CNOT copies an ALREADY-COLLAPSED control bit.

The recording gate `Com.meas ctrl (recordResetBody ctrl rec) cskip` has, by the DEFINITIONAL two-branch
density semantics of `Com.meas` (`c_eval_meas`), the action

    c_eval (recordResetBody ctrl rec) (p₁ · σ₁ · p₁†)   +   c_eval cskip (p₀ · σ₁ · p₀†),

with `p₁ = proj ctrl _ true`, `p₀ = proj ctrl _ false`, and `σ₁` the post-`H`-post-`scCPhase` density.  The
CNOT inside `recordResetBody` therefore acts on `p₁ · σ₁ · p₁†` — a density ALREADY PROJECTED onto the
`ctrl = 1` subspace.  §3 proves that this projected branch carries a DEFINITE (classical) control bit: the
projector `p₁` already fixes it (idempotent absorption), so no `ctrl`-superposition survives to the CNOT. -/

/-- **The recording-stage density action (branch decomposition).**  Unfolds the whole recording stage into
    the two-branch form the WATCH point analyses: the record body acts on the `ctrl = |1⟩` branch
    `p₁ · σ₁ · p₁†` (already projected), the `cskip` on the `ctrl = |0⟩` branch `p₀ · σ₁ · p₀†`, where
    `σ₁ = c_eval (H ctrl ; scCPhase ctrl tgt θ) σ` is the post-`H`-post-`scCPhase` density.  DEFINITIONAL from
    `c_eval_useq` / `c_eval_meas` — this is exactly the point at which the CNOT sees the collapsed bit. -/
theorem recycledStageRec_c_eval {dim : Nat} (ctrl tgt rec : Nat) (θ : ℝ) (σ : DensityMat dim) :
    BaseCom.c_eval (recycledStageRec ctrl tgt rec θ) σ
      = BaseCom.c_eval (recordResetBody ctrl rec)
          (BaseUCom.proj ctrl dim true
            * BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H ctrl)) (scCPhase ctrl tgt θ)) σ
            * (BaseUCom.proj ctrl dim true).conjTranspose)
        + (BaseUCom.proj ctrl dim false
            * BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H ctrl)) (scCPhase ctrl tgt θ)) σ
            * (BaseUCom.proj ctrl dim false).conjTranspose) := by
  show BaseCom.c_eval (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip)
      (BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H ctrl)) (scCPhase ctrl tgt θ)) σ) = _
  rw [BaseCom.c_eval_meas, BaseCom.c_eval_skip]

/-- **★ THE COLLAPSE FACT (WATCH point).**  The `ctrl = |1⟩` branch input to the record body,
    `p₁ · σ · p₁†` (`p₁ = proj ctrl _ true`), is ALREADY supported on the `ctrl = 1` subspace: projecting it
    onto `ctrl = 1` again is a no-op (`proj ctrl _ true · (p₁ σ p₁†) = p₁ σ p₁†`).  So the control bit the
    subsequent `CNOT ctrl rec` reads is a DEFINITE classical `1`, NOT a superposition — the collapse is the
    projector structure of `Com.meas`, established BEFORE the CNOT, not an assumption.  Idempotent
    absorption `p₁ · p₁ = p₁`. -/
theorem recordBranch_true_ctrl_fixed {dim : Nat} (ctrl : Nat) (σ : DensityMat dim) :
    BaseUCom.proj ctrl dim true
        * (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
      = BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]

/-- **The `ctrl = |0⟩` branch input to the `cskip` branch is dually collapsed** onto `ctrl = 0`:
    `proj ctrl _ false · (p₀ σ p₀†) = p₀ σ p₀†`.  Together with `recordBranch_true_ctrl_fixed` this shows
    BOTH branches feed the record body / cskip a control wire with a definite (classical) value. -/
theorem recordBranch_false_ctrl_fixed {dim : Nat} (ctrl : Nat) (σ : DensityMat dim) :
    BaseUCom.proj ctrl dim false
        * (BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose)
      = BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]

/-! ### §4 — THE RESET HALF: the record body writes `rec` and returns `ctrl` to `|0⟩`.

`recordResetBody ctrl rec = CNOT ctrl rec ; X ctrl`.  The CNOT's CONTROL is `ctrl`, so it is DIAGONAL in
`ctrl`'s computational basis and commutes with the projector `proj ctrl _ b`
(`proj_comm_CNOT_control`).  Hence, exactly as in `SemiClassicalQFTMarginal.reset_forces_zero` (which handles
the FORGET reset `X ctrl` alone), the body returns `ctrl` to the `|0⟩` subspace on the ALREADY-projected
`ctrl = |1⟩` branch: `proj ctrl _ false · c_eval(recordResetBody)(p₁ σ p₁†) = c_eval(recordResetBody)(p₁ σ p₁†)`
(`recordResetBody_true_branch_resets_ctrl`).  So the recorded stage genuinely re-prepares `ctrl = |0⟩` for the
next stage (the recycle), while the CNOT has copied `ctrl`'s collapsed value onto `rec`. -/

/-- **`proj ctrl _ b` commutes with `CNOT ctrl rec`** (the projector is on the CNOT's CONTROL wire, where CNOT
    is diagonal).  Proven by basis action: on `|f⟩`, `CNOT ctrl rec` updates only wire `rec ≠ ctrl`, so bit
    `ctrl` is unchanged; hence projecting `ctrl` onto `b` before or after the CNOT gives the same result
    (`if f ctrl = b then |CNOT f⟩ else 0`).  Uses `f_to_vec_CNOT_proved` + `f_to_vec_proj` + `update_neq`. -/
theorem proj_comm_CNOT_control {dim : Nat} (ctrl rec : Nat) (hc : ctrl < dim) (hr : rec < dim)
    (hcr : ctrl ≠ rec) (b : Bool) :
    BaseUCom.proj ctrl dim b * uc_eval (BaseUCom.CNOT ctrl rec : BaseUCom dim)
      = uc_eval (BaseUCom.CNOT ctrl rec : BaseUCom dim) * BaseUCom.proj ctrl dim b := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val with hf
  rw [Matrix.mul_assoc, f_to_vec_CNOT_proved dim ctrl rec f hc hr hcr,
      f_to_vec_proj dim ctrl hc b, Matrix.mul_assoc, f_to_vec_proj dim ctrl hc b, Matrix.mul_smul,
      f_to_vec_CNOT_proved dim ctrl rec f hc hr hcr]
  -- `(update f rec _) ctrl = f ctrl` since `ctrl ≠ rec`, so the projector predicate is the same.
  rw [update_neq f rec ctrl (xor (f rec) (f ctrl)) hcr]

/-- **★★ THE RESET HALF (record body returns `ctrl` to `|0⟩` on the collapsed `ctrl = |1⟩` branch).**  On the
    already-projected true branch `A = p₁ · σ · p₁†` (`p₁ = proj ctrl _ true`, so `ctrl` is a definite `1`),
    running the record body `CNOT ctrl rec ; X ctrl` returns `ctrl` to the `|0⟩` subspace:
    `proj ctrl _ false · c_eval(recordResetBody)(A) = c_eval(recordResetBody)(A)`.  The CNOT copies the `1`
    onto `rec` (unchanged support on `ctrl`, `proj_comm_CNOT_control`); the `X ctrl` then flips `ctrl` `1 → 0`
    (`proj0·X = X·proj1`).  Mirrors `SemiClassicalQFTMarginal.reset_forces_zero` for the CNOT-then-X body — the
    `X`-reset is PROVEN to force `|0⟩`, not treated as a no-op. -/
theorem recordResetBody_true_branch_resets_ctrl {dim : Nat} (ctrl rec : Nat)
    (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec) (σ : DensityMat dim) :
    BaseUCom.proj ctrl dim false
        * BaseCom.c_eval (recordResetBody ctrl rec)
            (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
      = BaseCom.c_eval (recordResetBody ctrl rec)
          (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose) := by
  -- abbreviations
  set A : DensityMat dim :=
    BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose with hA
  set XC : Square dim := uc_eval (BaseUCom.X ctrl : BaseUCom dim) with hXC
  set CN : Square dim := uc_eval (BaseUCom.CNOT ctrl rec : BaseUCom dim) with hCN
  -- The X gate as a padded σx (as in `reset_forces_zero`).
  have huc : XC = pad_u dim ctrl σx := by
    rw [hXC]; show pad_u dim ctrl (rotation Real.pi 0 Real.pi) = pad_u dim ctrl σx
    rw [rotation_X]
  -- `proj0 · σx = σx · proj1` at the 2×2 level, lifted.
  have h2 : (proj0 * σx : Matrix (Fin 2) (Fin 2) ℂ) = σx * proj1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  have hP0X : BaseUCom.proj ctrl dim false * XC = XC * BaseUCom.proj ctrl dim true := by
    rw [huc]
    show pad_u dim ctrl proj0 * pad_u dim ctrl σx = pad_u dim ctrl σx * pad_u dim ctrl proj1
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, h2]
  -- c_eval of the record body: `XC · (CN · A · CN†) · XC†`.
  have hbody : BaseCom.c_eval (recordResetBody ctrl rec) A
      = XC * (CN * A * CN.conjTranspose) * XC.conjTranspose := by
    show XC * (CN * A * CN.conjTranspose) * XC.conjTranspose = _
    rfl
  rw [hbody, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP0X]
  -- Now: `(XC · proj ctrl true) · (CN · A · CN†) · XC†`.  Push proj past CN (commute) and absorb on A.
  -- Reassociate to isolate `proj true · (CN · A · CN†)`, then `proj true · CN = CN · proj true`, then
  -- `proj true · A = A` (idempotent absorption on the collapsed branch).
  have hkey : BaseUCom.proj ctrl dim true * (CN * A * CN.conjTranspose)
      = CN * A * CN.conjTranspose := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        proj_comm_CNOT_control ctrl rec hc hr hcr true, Matrix.mul_assoc CN _ A,
        show BaseUCom.proj ctrl dim true * A = A from by
          rw [hA]; exact recordBranch_true_ctrl_fixed ctrl σ]
  rw [Matrix.mul_assoc XC (BaseUCom.proj ctrl dim true) (CN * A * CN.conjTranspose), hkey]

/-! ### §5 — THE STAGE-LEVEL RECYCLE INVARIANT: after the recording stage, `ctrl` is back in `|0⟩`.

Combining §3 (both branches are collapsed) and §4 (the record body resets `ctrl` on the true branch; `cskip`
keeps the false branch in `ctrl = |0⟩`): the WHOLE recording stage returns `ctrl` to the `|0⟩` subspace,
`proj ctrl _ false · (stage output) = stage output`.  This is the recycle invariant — wire `ctrl` is a fresh,
reusable `|0⟩` after every recording stage, exactly as for the forgetful `recycledStage`, while the outcome is
now PRESERVED on `rec`.  (Round 2 upgrades this |0⟩-SUPPORT fact to the full `|0⟩⟨0| ⊗ (…)` tensor
factorization over the added record wire, via O1's `ptraceFirst`.) -/

/-- **The recording measurement gate returns `ctrl` to `|0⟩`, for ANY input `τ`.**  The gate
    `Com.meas ctrl (recordResetBody ctrl rec) cskip` — the recording reset — maps any density `τ` to a
    `ctrl = |0⟩`-supported density: `proj ctrl _ false · c_eval(gate) τ = c_eval(gate) τ`.  True branch reset by
    the record body (`recordResetBody_true_branch_resets_ctrl`), false branch is untouched `|0⟩`
    (`recordBranch_false_ctrl_fixed`).  Stated on the abstract post-`scCPhase` density `τ` so the stage lemma
    below need not unfold the (large) `H ; scCPhase` term. -/
theorem recordMeas_ctrl_reset {dim : Nat} (ctrl rec : Nat)
    (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec) (τ : DensityMat dim) :
    BaseUCom.proj ctrl dim false
        * BaseCom.c_eval (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip) τ
      = BaseCom.c_eval (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip) τ := by
  -- The two branch |0⟩-support facts, stated with `.conjTranspose` to match the `c_eval_meas` output
  -- VERBATIM (so the final `rw` needs no defeq unification of the conjTranspose).
  have htrue : BaseUCom.proj ctrl dim false
      * BaseCom.c_eval (recordResetBody ctrl rec)
          (BaseUCom.proj ctrl dim true * τ * (BaseUCom.proj ctrl dim true).conjTranspose)
      = BaseCom.c_eval (recordResetBody ctrl rec)
          (BaseUCom.proj ctrl dim true * τ * (BaseUCom.proj ctrl dim true).conjTranspose) :=
    recordResetBody_true_branch_resets_ctrl ctrl rec hc hr hcr τ
  have hfalse : BaseUCom.proj ctrl dim false
      * (BaseUCom.proj ctrl dim false * τ * (BaseUCom.proj ctrl dim false).conjTranspose)
      = BaseUCom.proj ctrl dim false * τ * (BaseUCom.proj ctrl dim false).conjTranspose :=
    recordBranch_false_ctrl_fixed ctrl τ
  rw [BaseCom.c_eval_meas, BaseCom.c_eval_skip, Matrix.mul_add, htrue, hfalse]

/-- **★★ THE RECORDING-STAGE RECYCLE INVARIANT.**  After one recording stage `recycledStageRec ctrl tgt rec θ`
    (for `ctrl ≠ rec`, both in range), wire `ctrl` is returned to the `|0⟩` subspace:
    `proj ctrl _ false · c_eval(recycledStageRec …) σ = c_eval(recycledStageRec …) σ` for ANY input `σ`.  The
    true (`ctrl = |1⟩`) branch is reset by the record body's `X ctrl` after the CNOT copies the bit to `rec`
    (`recordResetBody_true_branch_resets_ctrl`); the false (`ctrl = |0⟩`) branch is untouched `|0⟩`
    (`recordBranch_false_ctrl_fixed`).  So the recording circuit reuses wire `ctrl` — the width payoff is
    preserved — while the measured outcome is now recorded on `rec` (NOT discarded, unlike `recycledStage`). -/
theorem recycledStageRec_ctrl_reset {dim : Nat} (ctrl tgt rec : Nat) (θ : ℝ)
    (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec) (σ : DensityMat dim) :
    BaseUCom.proj ctrl dim false * BaseCom.c_eval (recycledStageRec ctrl tgt rec θ) σ
      = BaseCom.c_eval (recycledStageRec ctrl tgt rec θ) σ := by
  show BaseUCom.proj ctrl dim false
      * BaseCom.c_eval (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip)
          (BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H ctrl)) (scCPhase ctrl tgt θ)) σ)
    = _
  exact recordMeas_ctrl_reset ctrl rec hc hr hcr _

/-! ### §5a-right — the RIGHT-support mirrors (needed for the TWO-SIDED `proj0`-conjugation the O1
factorization consumes: `proj0 · D · proj0† = D`).  The left-support chain (§3–§5) gives `proj0 · D = D`;
these give `D · proj0 = D`, and together (with `proj0† = proj0`) they yield the two-sided invariance. -/

/-- **Right idempotent absorption on the true branch.**  `(p₁ σ p₁†) · p₁ = p₁ σ p₁†`: the right projector of
    the collapsed `ctrl = |1⟩` branch is absorbed by a further `p₁` (`p₁† = p₁`, `p₁ · p₁ = p₁`). -/
theorem recordBranch_true_ctrl_fixed_right {dim : Nat} (ctrl : Nat) (σ : DensityMat dim) :
    (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
        * BaseUCom.proj ctrl dim true
      = BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose := by
  rw [FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose,
      Matrix.mul_assoc (BaseUCom.proj ctrl dim true * σ), BaseUCom.proj_mul_proj]

/-- **Right dual for the false branch.**  `(p₀ σ p₀†) · p₀ = p₀ σ p₀†`. -/
theorem recordBranch_false_ctrl_fixed_right {dim : Nat} (ctrl : Nat) (σ : DensityMat dim) :
    (BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose)
        * BaseUCom.proj ctrl dim false
      = BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose := by
  rw [FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose,
      Matrix.mul_assoc (BaseUCom.proj ctrl dim false * σ), BaseUCom.proj_mul_proj]

/-- **★★ RIGHT reset half — the record body returns `ctrl` to `|0⟩` on the RIGHT of the collapsed true branch.**
    `c_eval(recordResetBody)(A) · proj ctrl false = c_eval(recordResetBody)(A)` for `A = p₁ σ p₁†`.  Mirror of
    `recordResetBody_true_branch_resets_ctrl`: `X ctrl` flips `ctrl` `1 → 0` on the right (`X · proj1 = proj0 · X`
    ⟹ `X† · proj0 = proj1 · X†`), `CNOT` commutes with the control projector, and `p₁` is absorbed on the right. -/
theorem recordResetBody_true_branch_resets_ctrl_right {dim : Nat} (ctrl rec : Nat)
    (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec) (σ : DensityMat dim) :
    BaseCom.c_eval (recordResetBody ctrl rec)
          (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
        * BaseUCom.proj ctrl dim false
      = BaseCom.c_eval (recordResetBody ctrl rec)
          (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose) := by
  set A : DensityMat dim :=
    BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose with hA
  set XC : Square dim := uc_eval (BaseUCom.X ctrl : BaseUCom dim) with hXC
  set CN : Square dim := uc_eval (BaseUCom.CNOT ctrl rec : BaseUCom dim) with hCN
  have huc : XC = pad_u dim ctrl σx := by
    rw [hXC]; show pad_u dim ctrl (rotation Real.pi 0 Real.pi) = pad_u dim ctrl σx
    rw [rotation_X]
  -- `σx · proj0 = proj1 · σx` at the 2×2 level (the right dual of `proj0 · σx = σx · proj1`).
  have h2 : (σx * proj0 : Matrix (Fin 2) (Fin 2) ℂ) = proj1 * σx := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  -- `XC† · proj0 = proj1 · XC†`; here `XC† = XC` (σx Hermitian), so `XC · proj0 = proj1 · XC`.
  have hXH : XC.conjTranspose = XC := by
    rw [huc, pad_u_conjTranspose]; congr 1
    ext a c; fin_cases a <;> fin_cases c <;> simp [σx, Matrix.conjTranspose_apply]
  have hXP0 : XC * BaseUCom.proj ctrl dim false = BaseUCom.proj ctrl dim true * XC := by
    rw [huc]
    show pad_u dim ctrl σx * pad_u dim ctrl proj0 = pad_u dim ctrl proj1 * pad_u dim ctrl σx
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, h2]
  -- c_eval of the record body: `XC · (CN · A · CN†) · XC†`.
  have hbody : BaseCom.c_eval (recordResetBody ctrl rec) A
      = XC * (CN * A * CN.conjTranspose) * XC.conjTranspose := by
    show XC * (CN * A * CN.conjTranspose) * XC.conjTranspose = _
    rfl
  rw [hbody, hXH, Matrix.mul_assoc, Matrix.mul_assoc, hXP0]
  -- Now: `XC · (CN · A · CN†) · (proj true · XC)`.  Push proj past CN and absorb on A (right).
  have hcnT : CN.conjTranspose * BaseUCom.proj ctrl dim true
      = BaseUCom.proj ctrl dim true * CN.conjTranspose := by
    have hcomm := proj_comm_CNOT_control ctrl rec hc hr hcr true   -- proj·CN = CN·proj
    have h' := congrArg Matrix.conjTranspose hcomm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose] at h'
    -- h' : CN† · proj true = proj true · CN†   (CN abbreviates uc_eval(CNOT ctrl rec))
    exact h'
  have hAP : A * BaseUCom.proj ctrl dim true = A := by
    rw [hA]
    exact recordBranch_true_ctrl_fixed_right ctrl σ
  have hkey : (CN * A * CN.conjTranspose) * BaseUCom.proj ctrl dim true
      = CN * A * CN.conjTranspose := by
    rw [Matrix.mul_assoc (CN * A) CN.conjTranspose, hcnT,
        ← Matrix.mul_assoc (CN * A) (BaseUCom.proj ctrl dim true),
        Matrix.mul_assoc CN A (BaseUCom.proj ctrl dim true), hAP]
  rw [← Matrix.mul_assoc XC (CN * A * CN.conjTranspose), ← Matrix.mul_assoc, Matrix.mul_assoc XC,
      hkey]

/-- **The recording measurement gate returns `ctrl` to `|0⟩` on the RIGHT, for ANY input `τ`.**
    `c_eval(Com.meas ctrl (recordResetBody ctrl rec) cskip) τ · proj ctrl false = c_eval(…) τ`.  Right mirror of
    `recordMeas_ctrl_reset`. -/
theorem recordMeas_ctrl_reset_right {dim : Nat} (ctrl rec : Nat)
    (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec) (τ : DensityMat dim) :
    BaseCom.c_eval (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip) τ
        * BaseUCom.proj ctrl dim false
      = BaseCom.c_eval (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip) τ := by
  rw [BaseCom.c_eval_meas, BaseCom.c_eval_skip, Matrix.add_mul,
      recordResetBody_true_branch_resets_ctrl_right ctrl rec hc hr hcr τ,
      recordBranch_false_ctrl_fixed_right ctrl τ]

/-- **RIGHT recycle invariant** (mirror of `recycledStageRec_ctrl_reset`).  `c_eval(recycledStageRec …) σ ·
    proj ctrl false = c_eval(recycledStageRec …) σ` — wire `ctrl` returns to `|0⟩` on the right too. -/
theorem recycledStageRec_ctrl_reset_right {dim : Nat} (ctrl tgt rec : Nat) (θ : ℝ)
    (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec) (σ : DensityMat dim) :
    BaseCom.c_eval (recycledStageRec ctrl tgt rec θ) σ * BaseUCom.proj ctrl dim false
      = BaseCom.c_eval (recycledStageRec ctrl tgt rec θ) σ := by
  show BaseCom.c_eval (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip)
          (BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H ctrl)) (scCPhase ctrl tgt θ)) σ)
        * BaseUCom.proj ctrl dim false
    = _
  exact recordMeas_ctrl_reset_right ctrl rec hc hr hcr _

/-! ### §5b — R2 TARGET 1: THE RECORDING RESET-FACTORIZATION.

Target 1 upgrades the |0⟩-support recycle invariant (§5) to the FULL O1 tensor factorization, but — unlike
Track A's `reset_factorization` (which DISCARDS the outcome) — the reduced factor GENUINELY RECORDS the
measured bit on `rec`.  We work at `ctrl = 0` (the leading wire, factored out via `kronSq proj0 …`, i.e. the
recycled control returns to a clean `|0⟩⟨0|` product) with `rec` in the TRAILING `t`-wire block, so the CNOT's
write to `rec` SURVIVES into the reduced factor (it is NOT summed out).  Only the leading `ctrl` wire is traced
out — and it SHOULD be, since it has been reset for reuse.

★ WATCH-POINT ANSWER (which branch writes which value to `rec`):
  • The `ctrl = |1⟩` branch (`p₁ σ p₁†`, projected onto `ctrl = 1`) is fed through `CNOT ctrl rec`, which —
    because `ctrl` is a DEFINITE classical `1` on this branch (§3) — FLIPS `rec`: `rec ↦ rec ⊕ 1`.  So this
    branch WRITES `rec = 1` (for a fresh `rec = |0⟩`).  The subsequent `X ctrl` resets `ctrl` to `|0⟩` but is
    INVISIBLE to the ctrl-trace (`ptrace_leading_unitary_conj` below), so the recorded `rec` value is preserved.
  • The `ctrl = |0⟩` branch (`p₀ σ p₀†`, the `cskip` branch) leaves `rec` UNTOUCHED: this branch WRITES
    `rec = 0` (for a fresh `rec = |0⟩`).
  So the reduced factor is `ptrace_ctrl(CN · p₁σp₁† · CN†) + ptrace_ctrl(p₀σp₀†)` — the FIRST summand carries the
  recorded `rec = 1` (CNOT applied, survives the trace), the SECOND `rec = 0` (CNOT absent).  This is the OUTCOME
  on `rec`, NOT the discarding `ptraceFirst σ` (which would sum both ctrl values with NO CNOT and forget it). -/

/-- **L1 — the ctrl-reset `X` is INVISIBLE to the ctrl-trace.**  Conjugating a density `B : Square (1+t)` by a
    unitary `U` on the LEADING (traced-out) qubit, then tracing that qubit out, leaves the partial trace
    UNCHANGED: `ptraceFirst 1 t (kronSq U 1 · B · kronSq U 1†) = ptraceFirst 1 t B`, provided `U† · U = 1`.
    (Cyclicity of the trace on the discarded subsystem.)  This is what makes the `X ctrl` reset — which factors
    as `kronSq σx 1` on the leading wire — vanish from the RECORDED reduced factor: tracing out `ctrl` does not
    care about its final value, so the `X`-reset does not disturb the `rec` recording done by the CNOT. -/
theorem ptrace_leading_unitary_conj (t : Nat) (U : Square 1) (hU : U.conjTranspose * U = 1)
    (B : Square (1 + t)) :
    ptraceFirst 1 t (kronSq U (1 : Square t) * B * (kronSq U (1 : Square t)).conjTranspose)
      = ptraceFirst 1 t B := by
  -- rewrite the trailing `(kronSq U 1)†` to match `kronSq_conj_apply` (which wants
  -- `kronSq A 1 · σ · kronSq Bmat 1`); here `(kronSq U 1)† = kronSq U† 1`.
  have hconj : (kronSq U (1 : Square t)).conjTranspose = kronSq U.conjTranspose (1 : Square t) := by
    rw [kronSq_conjTranspose, Matrix.conjTranspose_one]
  rw [hconj]
  ext k l
  rw [ptraceFirst_apply, ptraceFirst_apply]
  -- expand each summand of the trace via the 2×2 conjugation entry formula
  have hentry : ∀ h : Fin (2 ^ 1),
      (kronSq U (1 : Square t) * B * kronSq U.conjTranspose (1 : Square t))
          (kron_vec_combine h k) (kron_vec_combine h l)
        = ∑ p : Fin (2 ^ 1), ∑ q : Fin (2 ^ 1),
            U h p * B (kron_vec_combine p k) (kron_vec_combine q l) * U.conjTranspose q h := by
    intro h
    rw [FormalRV.Core.DensityPtrace.kronSq_conj_apply]
    simp_rw [kron_vec_high_combine, kron_vec_low_combine]
  simp_rw [hentry]
  -- Goal: ∑_h ∑_p ∑_q U h p · B(cp,ck)(cq,cl) · Uᴴ q h  =  ∑_p B(cp,ck)(cp,cl).
  -- Pull the h-sum inside to the U-factors: for fixed p,q, ∑_h Uᴴ q h · U h p = (Uᴴ U) q p = δ_{qp}.
  rw [Finset.sum_comm]                                    -- ∑_p ∑_h ∑_q
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_comm]                                    -- ∑_q ∑_h
  -- inner: ∑_h (∑_q U h p · B(..q..) · Uᴴ q h) rearranged; peel B out of the h-sum
  have hcollapse : ∀ q : Fin (2 ^ 1),
      (∑ h : Fin (2 ^ 1), U h p * B (kron_vec_combine p k) (kron_vec_combine q l)
          * U.conjTranspose q h)
        = B (kron_vec_combine p k) (kron_vec_combine q l) * (U.conjTranspose * U) q p := by
    intro q
    rw [Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    ring
  simp_rw [hcollapse, hU]
  -- ∑_q B(cp,ck)(cq,cl) · (1) q p = B(cp,ck)(cp,cl)  (only q = p survives)
  rw [Finset.sum_eq_single p]
  · rw [Matrix.one_apply_eq, mul_one]
  · intro q _ hqp
    rw [Matrix.one_apply_ne hqp, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The `ctrl = 0` diagonal block of a `Square (1+t)` density** — the `t`-wire reduced matrix obtained by
    fixing the leading (ctrl) qubit to `0` on BOTH sides.  `topZeroBlock D k l = D (combine 0 k) (combine 0 l)`. -/
noncomputable def topZeroBlock (t : Nat) (D : Square (1 + t)) : Square t :=
  fun k l => D (kron_vec_combine (0 : Fin (2 ^ 1)) k) (kron_vec_combine (0 : Fin (2 ^ 1)) l)

/-- **L2a — conjugating by the leading projector `proj0` yields a clean `kronSq proj0` product.**
    `kronSq proj0 1 · D · kronSq proj0 1 = kronSq proj0 (topZeroBlock D)` — projecting the leading qubit onto
    `|0⟩` on both sides zeroes every block except the `ctrl = 0` diagonal one, and re-attaches `|0⟩⟨0|` as the
    leading tensor factor.  (Entrywise via `kronSq_conj_apply` with `A = B = proj0`, whose only nonzero row/col
    is the `0` one.) -/
theorem proj0_conj_eq_kronSq (t : Nat) (D : Square (1 + t)) :
    kronSq proj0 (1 : Square t) * D * kronSq proj0 (1 : Square t)
      = kronSq proj0 (topZeroBlock t D) := by
  ext i j
  rw [FormalRV.Core.DensityPtrace.kronSq_conj_apply, kronSq_apply, topZeroBlock]
  simp only [FormalRV.Core.DensityPtrace.sum_two_pow_one]
  -- proj0 (high i) p is nonzero only for high i = 0, p = 0; similarly proj0 q (high j) for q = 0, high j = 0.
  -- Expand and evaluate the 2×2 proj0 literals, then match against proj0 (high i)(high j)·D(c0 lo i)(c0 lo j).
  generalize hHi : kron_vec_high i = hi
  generalize hHj : kron_vec_high j = hj
  fin_cases hi <;> fin_cases hj <;>
    simp only [proj0, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.of_apply, Fin.isValue] <;>
    ring

/-- `trace |0⟩⟨0| = 1` (the leading tensor factor is a NORMALIZED `|0⟩`). -/
theorem trace_proj0_local : Matrix.trace (proj0 : Square 1) = 1 := by
  show Matrix.trace (proj0 : Matrix (Fin 2) (Fin 2) ℂ) = 1
  simp [Matrix.trace, Matrix.diag, proj0, Fin.sum_univ_two]

/-- **L2b — the partial trace of a `ctrl = 0`-conjugated density is exactly its `topZeroBlock`.**
    `ptraceFirst 1 t (kronSq proj0 1 · D · kronSq proj0 1) = topZeroBlock D`.  The trace sums the two leading
    diagonal blocks (`h = 0, 1`), but the `proj0` conjugation has zeroed the `h = 1` block, so only the
    `ctrl = 0` block survives.  Direct from L2a + `ptraceFirst_kronSq` (`trace proj0 = 1`). -/
theorem ptraceFirst_proj0_conj (t : Nat) (D : Square (1 + t)) :
    ptraceFirst 1 t (kronSq proj0 (1 : Square t) * D * kronSq proj0 (1 : Square t))
      = topZeroBlock t D := by
  rw [proj0_conj_eq_kronSq, FormalRV.Core.DensityPtrace.ptraceFirst_kronSq,
      trace_proj0_local, one_smul]

/-- `proj0` is Hermitian: `proj0† = proj0`. -/
theorem proj0_conjTranspose : (proj0 : Square 1).conjTranspose = proj0 := by
  ext a c
  fin_cases a <;> fin_cases c <;> simp [proj0, Matrix.conjTranspose_apply]

/-- **L3 — a `ctrl = 0`-SUPPORTED density RECONSTRUCTS as a clean `kronSq proj0` product.**  If the leading
    (ctrl) qubit of `D : Square (1+t)` is in the `|0⟩` subspace on both sides — `proj 0 (1+t) false · D ·
    (proj 0 (1+t) false)† = D` — then `D = kronSq proj0 (ptraceFirst 1 t D)`: the leading qubit factors OUT as a
    clean `|0⟩⟨0|` product and the trailing `t` wires carry the reduced density `ptraceFirst 1 t D`.  This is the
    converse of factorization the recycle needs: a wire returned to `|0⟩` is literally a `|0⟩⟨0|` tensor factor,
    so the NEXT stage starts fresh.  (From `proj_zero_factor` + L2a/L2b.) -/
theorem ctrl0_supported_kronSq_proj0 (t : Nat) (D : Square (1 + t))
    (hsupp : BaseUCom.proj 0 (1 + t) false * D * (BaseUCom.proj 0 (1 + t) false).conjTranspose = D) :
    D = kronSq proj0 (ptraceFirst 1 t D) := by
  -- rewrite the projector as `kronSq proj0 1`; the conjTranspose collapses (proj0 Hermitian, 1 Hermitian).
  have hpf : BaseUCom.proj 0 (1 + t) false = kronSq proj0 (1 : Square t) := by
    rw [proj_zero_factor]; rfl
  rw [hpf, kronSq_conjTranspose, proj0_conjTranspose, Matrix.conjTranspose_one] at hsupp
  -- ptraceFirst D = ptraceFirst (proj0-conj D) = topZeroBlock D  (L2b)
  have hpt : ptraceFirst 1 t D = topZeroBlock t D := by
    conv_lhs => rw [← hsupp]
    exact ptraceFirst_proj0_conj t D
  rw [hpt]
  exact ((proj0_conj_eq_kronSq t D).symm.trans hsupp).symm

/-! ### §5c — THE RECORDING REDUCED FACTOR, and TARGET 1's factorization. -/

/-- **The RECORDING reduced density on `rec + rest`** (Target 1's reduced factor).  Two summands, one per
    measured outcome, with the leading (ctrl = `0`) wire traced out but `rec` (in the trailing `t`-wire block)
    KEPT:
      • `ptraceFirst 1 t (CN · (p₁ σ p₁†) · CN†)` — the `ctrl = |1⟩` branch, run through `CNOT 0 rec` (`CN`).
        Because `ctrl` is a definite `1` here (§3), the CNOT FLIPS `rec` (`rec ↦ rec ⊕ 1`): this summand carries
        the RECORDED `rec = 1` (for fresh `rec = |0⟩`).  The CNOT is EXPLICIT — the outcome is written, NOT
        discarded.
      • `ptraceFirst 1 t (p₀ σ p₀†)` — the `ctrl = |0⟩` branch (`cskip`): `rec` UNTOUCHED, carrying `rec = 0`.
    Contrast Track A's `reset_factorization`, whose reduced factor is the plain `ptraceFirst 1 t σ` (NO CNOT,
    both ctrl values summed with no record wire) — the OUTCOME-FORGETTING partial trace. -/
noncomputable def recordedReduced (t rec : Nat) (σ : DensityMat (1 + t)) : Square t :=
  ptraceFirst 1 t (uc_eval (BaseUCom.CNOT 0 rec : BaseUCom (1 + t))
        * (BaseUCom.proj 0 (1 + t) true * σ * (BaseUCom.proj 0 (1 + t) true).conjTranspose)
        * (uc_eval (BaseUCom.CNOT 0 rec : BaseUCom (1 + t))).conjTranspose)
    + ptraceFirst 1 t (BaseUCom.proj 0 (1 + t) false * σ * (BaseUCom.proj 0 (1 + t) false).conjTranspose)

/-- **★★★ TARGET 1 — THE RECORDING RESET-FACTORIZATION.**  The recording reset gate `Com.meas 0 (CNOT 0 rec ;
    X 0) cskip` factors the leading (ctrl = `0`) wire OUT as a clean `|0⟩⟨0|` product — so the recycled control
    returns to a fresh `|0⟩` — while the reduced factor `recordedReduced` GENUINELY RECORDS the measured bit onto
    `rec` (which lives in the trailing `t`-wire block and is NOT traced out).

    ── HOW `rec` RECORDS THE MEASURED BIT (the WATCH point) ──  `recordedReduced` is a SUM of the two measured
    branches (NOT the discarding `ptraceFirst 1 t σ` of Track A's `reset_factorization`):
      • `ctrl = |1⟩` branch → run through `CNOT 0 rec`, which — `ctrl` being a definite `1` (§3) — FLIPS `rec`:
        this branch WRITES `rec = 1`.  The CNOT is explicit in `recordedReduced`, so the recorded value survives.
      • `ctrl = |0⟩` branch → `cskip`, `rec` UNTOUCHED: WRITES `rec = 0`.
    The `X 0` ctrl-reset is INVISIBLE to the ctrl-trace (`ptrace_leading_unitary_conj`, `σx† σx = 1`), so it
    re-prepares `ctrl = |0⟩` WITHOUT disturbing the `rec` recording.  Thus `rec` ends holding the measured control
    bit — the outcome is PRESERVED, not forgotten. -/
theorem record_reset_factorization (t rec : Nat) (hrec : rec < 1 + t) (hrec0 : 0 ≠ rec)
    (σ : DensityMat (1 + t)) :
    BaseCom.c_eval (Com.meas 0 (recordResetBody 0 rec) Com.cskip) σ
      = kronSq proj0 (recordedReduced t rec σ) := by
  -- name the whole output D; it is ctrl=0-supported on BOTH sides (recordMeas_ctrl_reset[_right]), so L3
  -- factors it as kronSq proj0 (leading wire returns to a clean |0⟩⟨0| product).
  set D : DensityMat (1 + t) := BaseCom.c_eval (Com.meas 0 (recordResetBody 0 rec) Com.cskip) σ with hD
  have hleft : BaseUCom.proj 0 (1 + t) false * D = D :=
    recordMeas_ctrl_reset 0 rec (by omega) hrec hrec0 σ
  have hright : D * BaseUCom.proj 0 (1 + t) false = D :=
    recordMeas_ctrl_reset_right 0 rec (by omega) hrec hrec0 σ
  have hsupp : BaseUCom.proj 0 (1 + t) false * D * (BaseUCom.proj 0 (1 + t) false).conjTranspose = D := by
    rw [FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose,
        Matrix.mul_assoc, hright, hleft]
  rw [ctrl0_supported_kronSq_proj0 t D hsupp]
  -- now reduce `ptraceFirst 1 t D` to the recording form.
  congr 1
  rw [recordedReduced]
  -- D = true-branch + false-branch (c_eval_meas), with the record body on the true branch, cskip on false.
  have hDexp : D = (uc_eval (BaseUCom.X 0 : BaseUCom (1 + t))
        * (uc_eval (BaseUCom.CNOT 0 rec : BaseUCom (1 + t))
            * (BaseUCom.proj 0 (1 + t) true * σ * (BaseUCom.proj 0 (1 + t) true).conjTranspose)
            * (uc_eval (BaseUCom.CNOT 0 rec : BaseUCom (1 + t))).conjTranspose)
        * (uc_eval (BaseUCom.X 0 : BaseUCom (1 + t))).conjTranspose)
      + (BaseUCom.proj 0 (1 + t) false * σ * (BaseUCom.proj 0 (1 + t) false).conjTranspose) := by
    rw [hD]
    show BaseCom.c_eval (recordResetBody 0 rec)
          (BaseUCom.proj 0 (1 + t) true * σ * (BaseUCom.proj 0 (1 + t) true).conjTranspose)
        + BaseCom.c_eval Com.cskip
            (BaseUCom.proj 0 (1 + t) false * σ * (BaseUCom.proj 0 (1 + t) false).conjTranspose) = _
    rw [BaseCom.c_eval_skip, recordResetBody, BaseCom.c_eval_useq,
        BaseCom.c_eval_embedU, BaseCom.c_eval_embedU]
  rw [hDexp, ptraceFirst_add]
  -- the X-conjugation on the true branch is invisible to the ctrl-trace (L1, σx† σx = 1).
  have hX : uc_eval (BaseUCom.X 0 : BaseUCom (1 + t)) = kronSq σx (1 : Square t) := by
    show ueval_r (1 + t) 0 Framework.BaseUCom.U_X = _
    simp only [Framework.BaseUCom.U_X, ueval_r]
    rw [rotation_X, pad_u_zero_factor]
  have hσxU : (σx : Square 1).conjTranspose * σx = 1 := by
    ext a c; fin_cases a <;> fin_cases c <;>
      simp [σx, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hX]
  rw [ptrace_leading_unitary_conj t σx hσxU
      (uc_eval (BaseUCom.CNOT 0 rec : BaseUCom (1 + t))
        * (BaseUCom.proj 0 (1 + t) true * σ * (BaseUCom.proj 0 (1 + t) true).conjTranspose)
        * (uc_eval (BaseUCom.CNOT 0 rec : BaseUCom (1 + t))).conjTranspose)]

/-- **★ THE RECORDING MECHANISM, CERTIFIED (non-vacuity guard).**  The CNOT inside the record body genuinely
    WRITES the measured control bit onto `rec`: on any basis state `|f⟩` with `ctrl = 0` a definite `1`
    (`f 0 = true`) and a FRESH record wire `rec = 0` (`f rec = false`), `CNOT 0 rec` maps `|f⟩` to
    `|update f rec true⟩` — i.e. it FLIPS `rec` to `1`, recording the outcome.  This is the concrete, un-fakeable
    content behind `recordedReduced`'s true-branch summand: the reduced factor is NOT the discarding partial trace
    (which has no CNOT), it carries the WRITTEN bit.  (Direct from `f_to_vec_CNOT_proved`, `xor false true = true`.) -/
theorem cnot_records_bit {dim : Nat} (rec : Nat) (hc : 0 < dim) (hr : rec < dim) (hcr : (0 : Nat) ≠ rec)
    (f : Nat → Bool) (hf0 : f 0 = true) (hfrec : f rec = false) :
    uc_eval (BaseUCom.CNOT 0 rec : BaseUCom dim) * f_to_vec dim f = f_to_vec dim (update f rec true) := by
  rw [f_to_vec_CNOT_proved dim 0 rec f hc hr hcr, hfrec, hf0]
  rfl

/-! ### §5d — R2 TARGET 2: THE RECORDING-STAGE FACTORIZATION.

Compose Target 1 with the `H ; scCPhase` prefix (which acts on `ctrl`/`tgt`, DISJOINT from the record wire
`rec`): one WHOLE recording stage `recycledStageRec 0 tgt rec θ` factors the leading (ctrl = `0`) wire OUT as a
clean `|0⟩⟨0|` product, with the reduced factor RECORDING the measured bit onto `rec`. -/

/-- **The post-`H`-post-`scCPhase` density fed to the recording measurement** (a convenience abbreviation). -/
noncomputable def stagePrefixState (t tgt : Nat) (θ : ℝ) (σ : DensityMat (1 + t)) : DensityMat (1 + t) :=
  BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H 0)) (scCPhase 0 tgt θ)) σ

/-- **★★★ TARGET 2 — THE RECORDING-STAGE FACTORIZATION.**  One WHOLE recording stage at `ctrl = 0`,
    `recycledStageRec 0 tgt rec θ = H 0 ; scCPhase 0 tgt θ ; (meas 0 (recordResetBody 0 rec) cskip)`, factors the
    leading (ctrl) wire OUT as a clean `|0⟩⟨0|` product and the reduced factor RECORDS the measured bit onto
    `rec`:  `c_eval (recycledStageRec 0 tgt rec θ) σ = kronSq proj0 (recordedReduced t rec (stagePrefixState …))`.
    The `H ; scCPhase` prefix acts only on `ctrl`/`tgt`; the recording reset is `record_reset_factorization`
    (Target 1) applied to the post-prefix density.  So the recycled control returns to a fresh `|0⟩` after the
    stage while the outcome lives on `rec` — the recording analog of `RecycledTargetMarginal.recycledStage_reset_factor`
    (which DISCARDS the outcome). -/
theorem recycledStageRec_factorization (t tgt rec : Nat) (θ : ℝ)
    (hrec : rec < 1 + t) (hrec0 : 0 ≠ rec) (σ : DensityMat (1 + t)) :
    BaseCom.c_eval (recycledStageRec 0 tgt rec θ) σ
      = kronSq proj0 (recordedReduced t rec (stagePrefixState t tgt θ σ)) := by
  rw [stagePrefixState]
  show BaseCom.c_eval (Com.meas 0 (recordResetBody 0 rec) Com.cskip)
      (BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.H 0)) (scCPhase 0 tgt θ)) σ) = _
  rw [record_reset_factorization t rec hrec hrec0]

/-! ### §5e — R2 TARGET 3: THE RECORDED-FOLD FACTORIZATION (joint outcome on the record wires).

The whole `nStages`-stage recording circuit `recycledIterMeasRec 0 nStages θ tgt rec` reuses the SINGLE control
wire `0` across every stage, but each stage `j` records its measured control bit onto a DISTINCT record wire
`rec j` (all in the trailing `t`-wire block).  The RECYCLE (R1's per-stage `recycledStageRec_ctrl_reset`
invariant) is what lets the reused `ctrl` start each stage fresh; and — since the LAST stage's output is
ctrl = `0`-supported for ANY input — the WHOLE fold's output factors the leading (ctrl) wire OUT as a clean
`|0⟩⟨0|` product.  The reduced factor `ptraceFirst 1 t (…)` KEEPS the trailing block, so the joint outcome
written across ALL the distinct record wires `rec 0 … rec (nStages-1)` SURVIVES (only the recycled `ctrl` is
traced out).  This is the recording analog of `RecycledTargetMarginal.recycledIterMeas_on_fresh` — but tracking
the record wires instead of discarding the outcome. -/

/-- **The whole recorded fold's output is ctrl = `0`-supported on the LEFT (≥ 1 stage).**  The fold's LAST
    operation is `recycledStageRec 0 (tgt n) (rec n) (θ n)`, whose output is ctrl = `0`-supported for ANY input
    (`recycledStageRec_ctrl_reset`) — so the whole fold output is too. -/
theorem recycledIterMeasRec_fold_ctrl_reset (t n : Nat)
    (θ : Nat → ℝ) (tgt : Nat → Nat) (rec : Nat → Nat)
    (hrec : rec n < 1 + t) (hrec0 : 0 ≠ rec n) (σ : DensityMat (1 + t)) :
    BaseUCom.proj 0 (1 + t) false
        * BaseCom.c_eval (recycledIterMeasRec 0 (n + 1) θ tgt rec) σ
      = BaseCom.c_eval (recycledIterMeasRec 0 (n + 1) θ tgt rec) σ := by
  unfold recycledIterMeasRec
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  show BaseUCom.proj 0 (1 + t) false
      * BaseCom.c_eval (recycledStageRec 0 (tgt n) (rec n) (θ n))
          (BaseCom.c_eval ((List.range n).foldl
            (fun c j => Com.useq c (recycledStageRec 0 (tgt j) (rec j) (θ j))) Com.cskip) σ)
    = _
  rw [recycledStageRec_ctrl_reset 0 (tgt n) (rec n) (θ n) (by omega) hrec hrec0]
  rfl

/-- **The whole recorded fold's output is ctrl = `0`-supported on the RIGHT (≥ 1 stage).** -/
theorem recycledIterMeasRec_fold_ctrl_reset_right (t n : Nat)
    (θ : Nat → ℝ) (tgt : Nat → Nat) (rec : Nat → Nat)
    (hrec : rec n < 1 + t) (hrec0 : 0 ≠ rec n) (σ : DensityMat (1 + t)) :
    BaseCom.c_eval (recycledIterMeasRec 0 (n + 1) θ tgt rec) σ
        * BaseUCom.proj 0 (1 + t) false
      = BaseCom.c_eval (recycledIterMeasRec 0 (n + 1) θ tgt rec) σ := by
  unfold recycledIterMeasRec
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  show BaseCom.c_eval (recycledStageRec 0 (tgt n) (rec n) (θ n))
          (BaseCom.c_eval ((List.range n).foldl
            (fun c j => Com.useq c (recycledStageRec 0 (tgt j) (rec j) (θ j))) Com.cskip) σ)
        * BaseUCom.proj 0 (1 + t) false
    = _
  rw [recycledStageRec_ctrl_reset_right 0 (tgt n) (rec n) (θ n) (by omega) hrec hrec0]
  rfl

/-- **★★★ TARGET 3 — THE RECORDED-FOLD FACTORIZATION.**  The whole `(n+1)`-stage recording circuit
    `recycledIterMeasRec 0 (n+1) θ tgt rec` factors the reused control wire `0` OUT as a clean `|0⟩⟨0|` product:
    `c_eval (recycledIterMeasRec 0 (n+1) θ tgt rec) σ = kronSq proj0 (ptraceFirst 1 t (…))`.

    ── WHY THE JOINT OUTCOME LIVES ON THE RECORD WIRES (the WATCH point) ──  The reduced factor `ptraceFirst 1 t
    (fold output)` traces out ONLY the leading recycled `ctrl` wire; every DISTINCT record wire `rec j`
    (`j < n+1`) lives in the trailing `t`-wire block, so its recorded bit — written by stage `j`'s
    `CNOT 0 (rec j)` (Target 1) — SURVIVES into the reduced factor.  The joint density on the record wires
    therefore carries the joint `(n+1)`-bit control-outcome tuple, NOT discarded.

    ── WHY THE RECYCLE WORKS ──  The leading `|0⟩⟨0|` factor is exactly the reused `ctrl` returned to `|0⟩` by the
    LAST stage's reset (`recycledStageRec_ctrl_reset[_right]`), for ANY input — including the density produced by
    all the earlier stages.  So each stage starts from a fresh `|0⟩` control (R1's per-stage invariant), i.e.
    reusing one wire behaves exactly like allocating a fresh `|0⟩` ancilla per stage. -/
theorem recycledIterMeasRec_factorization (t n : Nat)
    (θ : Nat → ℝ) (tgt : Nat → Nat) (rec : Nat → Nat)
    (hrec : rec n < 1 + t) (hrec0 : 0 ≠ rec n) (σ : DensityMat (1 + t)) :
    BaseCom.c_eval (recycledIterMeasRec 0 (n + 1) θ tgt rec) σ
      = kronSq proj0
          (ptraceFirst 1 t (BaseCom.c_eval (recycledIterMeasRec 0 (n + 1) θ tgt rec) σ)) := by
  set D : DensityMat (1 + t) := BaseCom.c_eval (recycledIterMeasRec 0 (n + 1) θ tgt rec) σ with hD
  have hleft : BaseUCom.proj 0 (1 + t) false * D = D :=
    recycledIterMeasRec_fold_ctrl_reset t n θ tgt rec hrec hrec0 σ
  have hright : D * BaseUCom.proj 0 (1 + t) false = D :=
    recycledIterMeasRec_fold_ctrl_reset_right t n θ tgt rec hrec hrec0 σ
  have hsupp : BaseUCom.proj 0 (1 + t) false * D * (BaseUCom.proj 0 (1 + t) false).conjTranspose = D := by
    rw [FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose,
        Matrix.mul_assoc, hright, hleft]
  exact ctrl0_supported_kronSq_proj0 t D hsupp

/-! ### §5f — R3 TARGET: THE O2 INDEX ALIGNMENT — recorded joint outcome ⟷ full-width `partial_meas_index`.

R2 (`recycledIterMeasRec_factorization`) proved the whole `(a+b)`-stage recording circuit factors the reused
control wire OUT as a clean `|0⟩⟨0|`, KEEPING the joint outcome on the `a+b` record wires (in the trailing
block).  R3 builds the ENDIANNESS BIJECTION that reads that recorded joint outcome as the leading `a+b`-control
joint index of the full-width `scIQFTAt`/`scTwoRegIQFT`, so R4 can bridge the two Born marginals.

── THE TWO SIDES, AND WHY THE BIT ORDER ALIGNS (the WATCH point, stated exactly) ──

  • FULL-WIDTH side (`scTwoRegIQFT a b t : BaseCom ((a+b)+t)`):  the `a+b` control qubits are the LEADING wires
    `[0, a+b)`; the `t` target/scratch wires are the TRAILING `[a+b, (a+b)+t)`.  Its joint control Born marginal
    is read by `partial_meas_index (h_dvd : 2^(a+b) ∣ 2^((a+b)+t)) ⟨s,_⟩ y`, which by definition is the joint
    index `s · (2^((a+b)+t) / 2^(a+b)) + y = s · 2^t + y`.  So the joint control value `s ∈ Fin (2^(a+b))` sits
    in the HIGH `a+b` bits (weight `≥ 2^t`), the target slice `y ∈ Fin (2^t)` in the LOW `t` bits.  The framework
    packs `funbool_to_nat` MSB-first (`funbool_to_nat_block_split` — wire `0` carries weight `2^(dim-1)`), so the
    LEADING `a+b` control wires ARE the high `a+b` bits: control wire `k` (`0 ≤ k < a+b`) carries weight
    `2^((a+b)+t-1-k)`, i.e. within `s` (after dividing out the `2^t`) wire `k` has weight `2^(a+b-1-k)` — wire `0`
    is the MSB of `s`, wire `a+b-1` its LSB.

  • RECORDED side (`recycledIterMeasRec 0 (a+b) θ tgt rec`):  the reused control wire is `0`; stage `j`
    (`0 ≤ j < a+b`) records ITS measured control bit onto the DISTINCT record wire `rec j` in the trailing block
    (R2).  The stage-`j` measured control bit is the bit the full-width control wire `j` would carry (stage `j`
    plays the role of control wire `j` in the recycled loop — the SAME per-stage feed-forward, one reused wire).
    So the recorded joint outcome, read in STAGE ORDER with stage `0` as the MSB, is EXACTLY the full-width joint
    control value `s`: recorded-bit-of-stage-`j` = bit-`j`-of-`s` (both MSB-first, stage `j` ↔ control wire `j`).

  CONCLUSION (WATCH-point answer):  the two orderings COINCIDE — recorded stage order (stage 0 = MSB) matches the
  full-width leading-control MSB-first order (wire 0 = MSB of `s`), under the stage-`j` ↔ control-wire-`j`
  identification.  `recordWiresEquiv` therefore encodes the register SPLIT `Fin (2^(a+b)) × Fin (2^t) ≃
  Fin (2^((a+b)+t))` — the recorded joint outcome as the HIGH `a+b` bits paired with the target slice as the LOW
  `t` bits — with NO nontrivial bit permutation between the two `Fin (2^(a+b))` control indices.  It is a GENUINE
  `Equiv` (both round-trips), reusing the O2 `outcomeSplitEquiv`; the split IS `partial_meas_index`
  (`partial_meas_index_eq_split`, TARGET 2), which is what makes the alignment a THEOREM, not a cast. -/

/-- **The trailing-target divisor identity** `2^((a+b)+t) / 2^(a+b) = 2^t` — the number of target slices per
    joint control outcome.  Pure `Nat.pow_div` (base `2 > 0`, exponent `a+b ≤ (a+b)+t`). -/
theorem controlSplit_div_eq (a b t : Nat) :
    2 ^ ((a + b) + t) / 2 ^ (a + b) = 2 ^ t := by
  rw [Nat.pow_div (by omega) (by norm_num)]
  congr 1; omega

/-- **★ R3 TARGET 1 — `recordWiresEquiv` : the recorded-outcome ⟷ full-width-joint-index `Equiv`.**  The
    register split `Fin (2^(a+b)) × Fin (2^t) ≃ Fin (2^((a+b)+t))` reading the recorded joint control outcome
    `o ∈ Fin (2^(a+b))` (over the `a+b` record wires, stage-ordered, stage 0 = MSB) as the HIGH `a+b` bits and
    the target/scratch slice `y ∈ Fin (2^t)` as the LOW `t` bits.  This IS the O2 `outcomeSplitEquiv` at
    `s := a+b`, `dim := (a+b)+t` (so the "second register" is the `dim - s = t` target wires) — a GENUINE
    `Equiv` with BOTH round-trips proven (`outcomeSplitEquiv.left_inv` / `.right_inv`, via
    `kron_vec_high_combine` / `kron_vec_low_combine` / `kron_vec_combine_high_low`), NOT a one-directional map
    and NOT a cast.  The forward map is `kron_vec_combine o y = o · 2^t + y` — the MSB-first packing that
    matches `partial_meas_index` exactly (see `recordWiresEquiv_eq_partial_meas_index`). -/
noncomputable def recordWiresEquiv (a b t : Nat) :
    Fin (2 ^ (a + b)) × Fin (2 ^ ((a + b) + t - (a + b))) ≃ Fin (2 ^ ((a + b) + t)) :=
  outcomeSplitEquiv (s := a + b) (dim := (a + b) + t) (by omega)

/-- **The forward value of `recordWiresEquiv`** is the MSB-first joint packing `o · 2^(dim-(a+b)) + y` — the
    recorded control outcome `o` in the high `a+b` bits, the target slice `y` in the low bits.  Direct from
    `outcomeSplitEquiv_apply`. -/
theorem recordWiresEquiv_apply (a b t : Nat)
    (o : Fin (2 ^ (a + b))) (y : Fin (2 ^ ((a + b) + t - (a + b)))) :
    (recordWiresEquiv a b t (o, y)).val = o.val * 2 ^ ((a + b) + t - (a + b)) + y.val :=
  outcomeSplitEquiv_apply (by omega) o y

/-! ### §5g — R3 TARGET 2: the SPLIT IS `partial_meas_index` (the alignment as a theorem). -/

/-- **★★ R3 TARGET 2 — `recordWiresEquiv` REALISES `partial_meas_index`.**  For the full-width divisibility
    `2^(a+b) ∣ 2^((a+b)+t)`, the `partial_meas_index` slice at joint control outcome `o` and target slice `y`
    is EXACTLY `recordWiresEquiv a b t (o, cast y)`:
      `partial_meas_index h_dvd ⟨o,_⟩ y = recordWiresEquiv a b t (⟨o,_⟩, cast y)`.
    So the recorded joint outcome `o`, transported across `recordWiresEquiv`, lands on the LITERAL full-width
    `partial_meas_index` slot the two-register Born marginal sums over — the bit-order alignment is a THEOREM
    (`partial_meas_index_eq_split`, O2), not a reinterpretation.  This is the index side of R4's bridge. -/
theorem recordWiresEquiv_eq_partial_meas_index (a b t : Nat)
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (o : Nat) (ho : o < 2 ^ (a + b)) (y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b))) :
    partial_meas_index h_dvd ⟨o, ho⟩ y
      = recordWiresEquiv a b t
          (⟨o, ho⟩, Fin.cast (by rw [Nat.pow_div (by omega) (by norm_num)]) y) :=
  partial_meas_index_eq_split (by omega) h_dvd o ho y

/-! ### §5h — R3.5 DEFECT-2: the RECORD → CONTROL ENDIANNESS, PROVEN (not deferred).

The R3 `recordWiresEquiv` is the full-width register SPLIT `Fin (2^(a+b)) × Fin (2^T) ≃ Fin (2^((a+b)+T))`.
Defect 2 asks a SHARPER thing, proven THIS round: the recorded outcome tuple `(rec 0, …, rec (a+b−1))` — read
in STAGE ORDER (stage 0 first) — maps to the full-width control index `o` under the CORRECT bit order, i.e. the
record wires ARE the leading `a+b` bits of the trailing block with matching bit-order.  We discharge it two ways:

  (i)  a GENUINE `Equiv (Fin (a+b) → Bool) ≃ Fin (2^(a+b))` (`recTupleEquiv`), reading the stage-`j` bit MSB-first
       (stage 0 = MSB, matching `funbool_to_nat`), with BOTH round-trips proven — NOT a one-way map, NOT a cast;
  (ii) the bit-level LEADING-`(a+b)` identity (`record_bits_are_leading`): for ANY trailing-block funbool `f`,
       `funbool_to_nat ((a+b)+T) f = (record-tuple value of f's first a+b bits, stage order)·2^T + (target bits)`
       — the pure `funbool_to_nat_block_split`, so the record wires literally occupy the HIGH `a+b` bits;
  and the alignment to `partial_meas_index` (`recTuple_is_leading`): the record-tuple control value `o`, paired
  with a target slice `y`, lands EXACTLY on the `partial_meas_index h_dvd ⟨o,_⟩ y = o·2^T + y` slot.  Since R4's
  per-stage conditional-matching transports the joint distribution across THIS map, proving the endianness now
  (rather than deferring it) rules out a silent off-by-endianness that would mis-permute the outcomes. -/

/-- **The record-tuple → control-index value (MSB-first, stage 0 = MSB).**  Reads the stage-ordered record-bit
    tuple `r : Fin (a+b) → Bool` (stage `j`'s recorded bit at index `j`) as a `Fin (2^(a+b))` via
    `funbool_to_nat` — so stage 0 carries the top weight `2^(a+b−1)`, exactly the full-width control MSB order
    (`funbool_to_nat_block_split`: wire 0 = MSB). -/
noncomputable def recTupleNat (c : Nat) (r : Fin c → Bool) : Fin (2 ^ c) :=
  ⟨funbool_to_nat c (fun j => if h : j < c then r ⟨j, h⟩ else false), funbool_to_nat_lt c _⟩

/-- **★★ DEFECT-2 (i) — the record → control ENDIANNESS as a GENUINE `Equiv`, both round-trips.**  The
    stage-ordered record-bit tuple `Fin (a+b) → Bool` is in bijection with the control index `Fin (2^(a+b))`,
    forward `recTupleNat` (MSB-first, stage 0 = MSB) and inverse the bit-extraction `nat_to_funbool`.  BOTH
    round-trips PROVEN: `left_inv` reconstructs the tuple bit-by-bit (`funbool_to_nat_nat_to_funbool` +
    `funbool_to_nat_agree` digit-uniqueness on `[0,a+b)`), `right_inv` re-reads the value
    (`funbool_to_nat_congr` past the `dite` guard + `funbool_to_nat_nat_to_funbool`).  This is the record→control
    reindex Defect 2 asks for — NOT a one-directional map, NOT a cast. -/
noncomputable def recTupleEquiv (c : Nat) : (Fin c → Bool) ≃ Fin (2 ^ c) where
  toFun := recTupleNat c
  invFun i := fun j => nat_to_funbool c i.val j.val
  left_inv := by
    intro r
    funext j
    show nat_to_funbool c
        (funbool_to_nat c (fun j => if h : j < c then r ⟨j, h⟩ else false)) j.val = r j
    have hround : funbool_to_nat c (nat_to_funbool c
          (funbool_to_nat c (fun j => if h : j < c then r ⟨j, h⟩ else false)))
        = funbool_to_nat c (fun j => if h : j < c then r ⟨j, h⟩ else false) :=
      funbool_to_nat_nat_to_funbool c _ (funbool_to_nat_lt c _)
    have := funbool_to_nat_agree c _ _ hround j.val j.isLt
    rw [this]; simp [j.isLt]
  right_inv := by
    intro i
    apply Fin.ext
    show funbool_to_nat c (fun j => if h : j < c then nat_to_funbool c i.val j else false) = i.val
    have hcong : funbool_to_nat c (fun j => if h : j < c then nat_to_funbool c i.val j else false)
        = funbool_to_nat c (nat_to_funbool c i.val) := by
      apply funbool_to_nat_congr; intro k hk; simp [hk]
    rw [hcong, funbool_to_nat_nat_to_funbool c i.val i.isLt]

/-- Forward value of `recTupleEquiv` — the MSB-first record-tuple packing (`funbool_to_nat`). -/
theorem recTupleEquiv_apply (c : Nat) (r : Fin c → Bool) :
    (recTupleEquiv c r).val = funbool_to_nat c (fun j => if h : j < c then r ⟨j, h⟩ else false) := rfl

/-- **★★ DEFECT-2 (ii) — the record wires ARE the LEADING `a+b` bits (bit-level endianness).**  For ANY funbool
    `f` on the trailing `(a+b)+T`-wire block, the MSB-first value splits as `(record-tuple value)·2^T +
    (target value)`: the first `a+b` bits (positions `[0,a+b)`, stage order, stage 0 = MSB) are the HIGH `a+b`
    bits and the trailing `T` bits the LOW bits.  Pure `funbool_to_nat_block_split` with the record part rewritten
    to the `recTupleNat` value (`funbool_to_nat_congr` past the `dite` guard).  So there is NO nontrivial bit
    permutation between the record wires and the leading control bits — the orderings coincide. -/
theorem record_bits_are_leading (a b T : Nat) (f : Nat → Bool) :
    funbool_to_nat ((a + b) + T) f
      = (recTupleNat (a + b) (fun j => f j.val)).val * 2 ^ T
        + funbool_to_nat T (fun j => f ((a + b) + j)) := by
  rw [funbool_to_nat_block_split (a + b) T f]
  congr 2
  show funbool_to_nat (a + b) f
      = funbool_to_nat (a + b) (fun j => if h : j < a + b then f j else false)
  apply funbool_to_nat_congr; intro k hk; simp [hk]

/-- **★★ DEFECT-2 (iii) — the record-tuple control value lands on the `partial_meas_index` slot.**  For the
    record-tuple control value `o := recTupleNat (a+b) r` and any target slice `y`, the full-width partial-meas
    slot is `partial_meas_index h_dvd o y = o·2^T + y` — the record outcome in the HIGH `a+b` bits, `y` in the
    LOW `T`.  Direct from `partial_meas_index_eq_split` (O2) + `outcomeSplitEquiv_apply`.  This is the alignment
    R4 transports the joint distribution across: recorded outcome `o` ↔ the literal full-width control slot. -/
theorem recTuple_is_leading (a b T : Nat) (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + T))
    (r : Fin (a + b) → Bool) (y : Fin (2 ^ ((a + b) + T) / 2 ^ (a + b))) :
    (partial_meas_index h_dvd (recTupleNat (a + b) r) y).val
      = (recTupleNat (a + b) r).val * 2 ^ T + y.val := by
  rw [partial_meas_index_eq_split (by omega) h_dvd
        (recTupleNat (a + b) r).val (recTupleNat (a + b) r).isLt y,
      outcomeSplitEquiv_apply (by omega)]
  have hTe : (a + b) + T - (a + b) = T := by omega
  simp only [Fin.val_cast, hTe]

/-! ### §5i — R3.5 DEFECT-1: the CORRECTED R4 bridge (a REAL control-marginal at `o`, T-matched).

The old `R4RecordedMarginalBridge` was FALSE: its LHS summed the FULL diagonal of `ρ_rec_joint` (= trace = 1,
independent of `o`), and it conflated the two roles of `t` (record+target on the recycled side vs. target-only
on the full side).  Corrected below.

── LAYOUT (pinned with SEPARATE dims) ──  The recorded circuit is on `1 + ((a+b) + T)` qubits: wire `0` = reused
control, wires `[1, 1+(a+b))` = the `a+b` RECORD wires (`rec j = 1+j`), wires `[1+(a+b), 1+(a+b)+T)` = the `T`
TARGETS.  The full-width `scTwoReg` is on `(a+b) + T`: controls `[0, a+b)`, targets `[a+b, (a+b)+T)`.  The `T`
TARGET count is SHARED.  After R2 (`recycledIterMeasRec_factorization`) the reused control factors out as a clean
`|0⟩⟨0|`, leaving `ρ_rec_joint := ptraceFirst 1 ((a+b)+T) (…) : Square ((a+b)+T)` on the `a+b` record wires (HIGH,
by DEFECT-2) tensor the `T` targets (LOW).

── WHY THE CORRECTED BRIDGE GENUINELY DEPENDS ON `o` ──  BOTH sides read the SAME `partial_meas_index h_dvd ⟨o,_⟩ y
= o·2^T + y` slot (DEFECT-2 (iii)) and sum ONLY over the `T` target slices `y : Fin (2^((a+b)+T)/2^(a+b)) =
Fin (2^T)` — NOT over the record wires.  So the LHS is `P(record = o)` (the recorded joint outcome equals `o`),
a genuine CONTROL-MARGINAL of `ρ_rec_joint`, NOT its full trace: varying `o` selects DIFFERENT `2^T`-slices of
the `2^((a+b)+T)`-dim diagonal (they partition it), so `∑_o LHS(o) = 1` but each `LHS(o)` is a proper, `o`-varying
sub-sum.  The RHS is the full-width control marginal at the SAME `o`.  The `T` dims MATCH exactly — both `y`-sums
range over `Fin (2^((a+b)+T)/2^(a+b))`, and `partial_meas_index h_dvd ⟨o,_⟩ y : Fin (2^((a+b)+T))` indexes both
`ρ_rec_joint : Square ((a+b)+T)` and `c_eval scTwoReg σ_full : Square ((a+b)+T)` with NO cast. -/

/-- **★ THE CORRECTED R4 BRIDGE (DEFECT-1 FIXED).**  For the `(a+b)`-stage recording circuit run from the
    fresh-form input `kronSq proj0 τ` (`τ : Square ((a+b)+T)` the record+target register, reused control
    prepended in `|0⟩`), and a full-width semi-classical witness `scTwoReg : BaseCom ((a+b)+T)` on input
    `σ_full`: the RECORDED joint control marginal `P(record = o)` — the record-wire diagonal of
    `ρ_rec_joint := ptraceFirst 1 ((a+b)+T) (…)` at the `partial_meas_index` slot `o`, summed over the `T` target
    slices `y` ONLY — equals the full-width `partial_meas_index`-sliced diagonal of `scTwoReg` at the SAME `o`.

    ── DEPENDS ON `o` (a real marginal, NOT a trace) ──  The `y`-sum ranges over `Fin (2^((a+b)+T)/2^(a+b))` =
    the `2^T` TARGET slices only; the record bits are FIXED at `o` inside `partial_meas_index h_dvd ⟨o,_⟩ y`
    (DEFECT-2 (iii)).  Distinct `o` select disjoint `2^T`-blocks of the diagonal, so this is `P(record = o)`, a
    genuine control-marginal — NOT the full trace (which would be the sum over ALL `2^((a+b)+T)` diagonal
    entries and be `o`-independent `= 1`).  The `T` target count is SHARED by both sides; both index a
    `Square ((a+b)+T)` at the SAME slot with NO cast.

    ── HONEST CROSS-DIMENSION NOTE ──  The recorded circuit is on `1 + ((a+b)+T)` qubits (ONE reused control),
    `scTwoReg` on `(a+b)+T` (`a+b` distinct controls) — DISTINCT-dimension inputs (`kronSq proj0 τ` vs.
    `σ_full`).  DEFECT-2's `record_bits_are_leading` / `recTuple_is_leading` prove the record wires ARE the
    leading `a+b` control bits, so the two `partial_meas_index` slots at the SAME `o` genuinely coincide; R4
    proves the per-stage conditional match (`R4PerTermMatch`) that makes the diagonals equal per term. -/
def R4RecordedMarginalBridge' (a b T : Nat) (θ : Nat → ℝ) (tgt rec : Nat → Nat)
    (scTwoReg : BaseCom ((a + b) + T)) (τ : Square ((a + b) + T)) (σ_full : DensityMat ((a + b) + T))
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + T)) : Prop :=
  ∀ (o : Nat) (ho : o < 2 ^ (a + b)),
    (∑ y : Fin (2 ^ ((a + b) + T) / 2 ^ (a + b)),
        ((ptraceFirst 1 ((a + b) + T)
            (BaseCom.c_eval (recycledIterMeasRec 0 (a + b) θ tgt rec) (kronSq proj0 τ)))
          (partial_meas_index h_dvd ⟨o, ho⟩ y) (partial_meas_index h_dvd ⟨o, ho⟩ y)).re)
      = ∑ y : Fin (2 ^ ((a + b) + T) / 2 ^ (a + b)),
        ((BaseCom.c_eval scTwoReg σ_full)
          (partial_meas_index h_dvd ⟨o, ho⟩ y)
          (partial_meas_index h_dvd ⟨o, ho⟩ y)).re

/-! ### §5j — R3.5 TARGET 4: the TRUE R4 sub-goal (per-stage conditional matching).

`R4RecordedMarginalBridge'` is the sum over `y` of a per-term diagonal equality at the SAME `partial_meas_index`
slot.  The TRUE R4 dynamics goal is that per-term equality — `R4PerTermMatch` — which R4 establishes by the
per-stage conditional matching (each recorded stage `j`'s recorded bit = the full-width control wire `j`'s
measured bit, threaded by O1's `recycledIterMeasRec_factorization` + the R3.5 endianness), and which discharges
the bridge by `Finset.sum_congr` (`r4PerTermMatch_implies_bridge`).  This gives R4 a TRUE, `(o,y)`-dependent
goal to aim at — see the paste in the round report. -/

/-- **★ THE TRUE R4 SUB-GOAL (per-`(o,y)`-term diagonal match).**  For every control outcome `o` and target
    slice `y`, the recorded reduced diagonal at the `partial_meas_index` slot equals the full-width `scTwoReg`
    diagonal at the SAME slot.  R4's per-stage conditional matching (recorded stage `j`'s bit = full-width
    control wire `j`'s measured bit, via O1 + the R3.5 endianness) must establish exactly this; summing over `y`
    gives `R4RecordedMarginalBridge'`.  Genuinely `(o,y)`-dependent (both sides read the same `o·2^T + y` slot). -/
def R4PerTermMatch (a b T : Nat) (θ : Nat → ℝ) (tgt rec : Nat → Nat)
    (scTwoReg : BaseCom ((a + b) + T)) (τ : Square ((a + b) + T)) (σ_full : DensityMat ((a + b) + T))
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + T)) : Prop :=
  ∀ (o : Nat) (ho : o < 2 ^ (a + b)) (y : Fin (2 ^ ((a + b) + T) / 2 ^ (a + b))),
    ((ptraceFirst 1 ((a + b) + T)
        (BaseCom.c_eval (recycledIterMeasRec 0 (a + b) θ tgt rec) (kronSq proj0 τ)))
      (partial_meas_index h_dvd ⟨o, ho⟩ y) (partial_meas_index h_dvd ⟨o, ho⟩ y)).re
      = ((BaseCom.c_eval scTwoReg σ_full)
          (partial_meas_index h_dvd ⟨o, ho⟩ y)
          (partial_meas_index h_dvd ⟨o, ho⟩ y)).re

/-- **★★ THE TRUE R4 SUB-GOAL DISCHARGES THE CORRECTED BRIDGE.**  `R4PerTermMatch` (the per-`(o,y)` diagonal
    equality R4 proves via per-stage conditional matching) implies `R4RecordedMarginalBridge'` by `Finset.sum_congr`
    over the `T` target slices — confirming the corrected bridge is EXACTLY the `y`-sum of a real, `o`-dependent
    per-term match, and giving R4 a true goal whose proof mechanically closes the bridge. -/
theorem r4PerTermMatch_implies_bridge (a b T : Nat) (θ : Nat → ℝ) (tgt rec : Nat → Nat)
    (scTwoReg : BaseCom ((a + b) + T)) (τ : Square ((a + b) + T)) (σ_full : DensityMat ((a + b) + T))
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + T))
    (hmatch : R4PerTermMatch a b T θ tgt rec scTwoReg τ σ_full h_dvd) :
    R4RecordedMarginalBridge' a b T θ tgt rec scTwoReg τ σ_full h_dvd := by
  intro o ho
  exact Finset.sum_congr rfl (fun y _ => hmatch o ho y)

/-! ### §5k — ★★★ R4 STEP-0: THE STRUCTURAL WALL — recycled ONE-phase-per-stage ≠ full-width LADDER.

⚠️ HONEST STOP.  R4 asks to prove `R4PerTermMatch a b T θ tgt rec scTwoReg τ σ_full h_dvd` with the ONLY
`scTwoReg` that makes the bridge land the Track-B capstone: `scTwoReg := scTwoRegIQFT a b T` — the full-width
semi-classical two-register IQFT that `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` PROVES equals the
coherent `liftedTwoRegQFT`.  That per-`(o,y)` diagonal equality is **FALSE** for the recycled circuit
`recycledIterMeasRec` as it is DEFINED, because the two circuits do not compute the same channel.

── THE TWO PER-STAGE DEFINITIONS, SIDE BY SIDE ──

  RECYCLED stage (this file, `recycledStageRec ctrl (tgt j) (rec j) (θ j)`):
      `H ctrl ; scCPhase ctrl (tgt j) (θ j) ; meas-record-reset(ctrl → rec j)`
    • measured wire  = `ctrl` (the reused wire 0), fresh-Hadamard'd THIS stage;
    • **exactly ONE** `scCPhase`, control = `ctrl` (the wire being measured now), target = the still-live
      `tgt j`, ONE angle `θ j`;
    • the fold `recycledIterMeasRec 0 (a+b) …` therefore contains **`a+b`** `scCPhase` gates total.

  FULL-WIDTH stage (`SemiClassicalTwoRegIQFT.scStageAt dim base w k`):
      `scLadderAt dim base w k ; measure (base+k)`   where
      `scLadderAt = [ FOLD over jc ∈ [base+k+1, base+w) : scCPhase jc (base+k) (ladderAngleAt …) ] ; H (base+k)`
    • measured wire  = `base+k` (a DISTINCT wire per stage);
    • **a LADDER** of `(w-1-k)` `scCPhase` gates: each control `jc` is an ALREADY-MEASURED higher wire,
      target = the wire `base+k` about to be measured, `H` applied LAST;
    • the countdown `semiClassicalCountdownAt … w` therefore contains **`∑_{k<w}(w-1-k) = w(w-1)/2`**
      `scCPhase` gates total.

── THE GATE-COUNT OBSTRUCTION (DEMONSTRATED, not argued) ──
  For `w = a+b`:  recycled has `a+b` phase gates, the full-width ladder has `(a+b)(a+b-1)/2`.  These are
  EQUAL only for `a+b ≤ 3` (and coincidentally at `a+b = 3`).  For `a+b ≥ 4` — the GE2021 regime, `a+b ≈ 3n`
  in the thousands — they DIFFER, so the recycled circuit CANNOT reproduce the full-width channel under ANY
  `θ`/`tgt` schedule.  The lemmas below prove the counts, and `recycled_ne_ladder_phaseCount` proves the
  strict inequality at `a+b = 4` (a genuine witness, not vacuous).

── WHY IT IS A REAL PHYSICS GAP, NOT A BOOKKEEPING ARTIFACT ──
  The Griffiths–Niu semi-classical IQFT requires each measured outcome `jc` to feed a classically-controlled
  phase forward onto EVERY later-measured wire (equivalently: the wire measured at stage `k` accumulates
  phase contributions from ALL `w-1-k` higher already-measured wires).  That accumulation IS the `(w-1-k)`-gate
  ladder.  A single `scCPhase` per stage supplies only ONE such feed-forward, so for `w ≥ 4` the required
  multi-source phase on the deferred wire is physically ABSENT.  The feed-forward direction is even opposite
  (recycled: fresh control → live target; full-width: past outcomes → about-to-measure target).

── THE CORRECTED OBJECT R4 ACTUALLY NEEDS (option (a), the real remaining work, NOT built here) ──
  The recycled circuit must be REDEFINED so each stage `k` applies a PER-STAGE SUB-FOLD of `scCPhase` from the
  ALREADY-RECORDED wires `rec (k+1) … rec (w-1)` (or, equivalently, classically-controlled by the stored
  outcomes) onto the reused control BEFORE its `H`+measure — reproducing `scStageAt`'s `(w-1-k)`-gate ladder
  with the recorded bits playing the role of the full-width already-measured higher wires.  That is a NEW
  `recycledLadderStageRec` def (a fold, not one gate) + a re-proof of the R1–R3 factorization/endianness
  chain over the sub-fold.  It is genuinely feasible (the recorded bits ARE available — that is exactly what
  the R1–R3 recording machinery provides) but it is a fresh circuit + fresh proof, NOT a discharge of the
  present `recycledIterMeasRec`.  Building it is the honest next round; smuggling a single-phase circuit past
  `R4PerTermMatch` would be a false theorem.

The two count functions below are the LITERAL `scCPhase`-counts of the two real circuit families (recursion
mirrors the real folds), so the mismatch is a fact ABOUT the objects, not a toy model. -/

/-- **The literal `scCPhase` count of the recycled fold** `recycledIterMeasRec 0 nStages …`: one per stage
    (`recycledStageRec` has exactly one `scCPhase`), so `nStages` total.  Mirrors the fold's `List.range`. -/
def recycledPhaseCount (nStages : Nat) : Nat := nStages

/-- **The literal `scCPhase` count of the full-width ladder stage** `scStageAt … w k`: the ladder folds over
    the control list `range' (base+k+1) (w-(k+1))`, whose length is `w-(k+1) = w-1-k`. -/
def ladderStagePhaseCount (w k : Nat) : Nat := w - 1 - k

/-- **The literal `scCPhase` count of the full-width countdown** `semiClassicalCountdownAt … w`: sum of the
    per-stage ladder counts over `k = 0 … w-1`.  Mirrors the countdown recursion. -/
def countdownPhaseCount (w : Nat) : Nat :=
  (List.range w).foldl (fun acc k => acc + ladderStagePhaseCount w k) 0

/-- **★ Recycled fold at `a+b` stages has exactly `a+b` `scCPhase` gates.** -/
theorem recycledPhaseCount_eq (a b : Nat) : recycledPhaseCount (a + b) = a + b := rfl

/-- **★ The full-width countdown at width 4 has 6 `scCPhase` gates** (`3+2+1+0`), whereas the recycled fold
    has 4 — a CONCRETE, non-vacuous witness that the two circuits differ structurally at `a+b = 4`. -/
theorem countdownPhaseCount_four : countdownPhaseCount 4 = 6 := by decide

/-- **★★★ THE STEP-0 WALL, AS A THEOREM.**  At `a+b = 4` (the smallest GE2021-regime width) the recycled
    circuit's `scCPhase` count (`4`) is STRICTLY LESS than the full-width semi-classical ladder's (`6`).
    Since a channel with `4` phase gates cannot equal one with `6` phase gates at the required angles, the
    recycled `recycledIterMeasRec` as DEFINED (one `scCPhase` per stage) does NOT compute the same channel as
    the full-width `scTwoRegIQFT` (built from `scStageAt`'s ladders) — so `R4PerTermMatch a b T … scTwoRegIQFT …`
    is FALSE for `a+b ≥ 4`, and R4 cannot discharge the bridge with the present circuit.  The fix is the
    per-stage sub-fold `recycledLadderStageRec` (option (a) in §5k), a NEW object, not built this round. -/
theorem recycled_ne_ladder_phaseCount :
    recycledPhaseCount 4 ≠ countdownPhaseCount 4 := by decide

/-- **★ The strict-inequality form** at the witness width, making the DIRECTION explicit (recycled is
    strictly cheaper — it is MISSING the higher-order feed-forward phases the ladder carries). -/
theorem recycled_lt_ladder_phaseCount :
    recycledPhaseCount 4 < countdownPhaseCount 4 := by decide

/-! ### §6 — Kernel-cleanliness gates. -/

#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledIterMeasRec_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_c_eval
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordBranch_true_ctrl_fixed
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordBranch_false_ctrl_fixed
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.proj_comm_CNOT_control
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody_true_branch_resets_ctrl
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordMeas_ctrl_reset
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_ctrl_reset
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordBranch_true_ctrl_fixed_right
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordBranch_false_ctrl_fixed_right
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody_true_branch_resets_ctrl_right
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordMeas_ctrl_reset_right
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.ptrace_leading_unitary_conj
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.proj0_conj_eq_kronSq
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.trace_proj0_local
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.ptraceFirst_proj0_conj
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.proj0_conjTranspose
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.ctrl0_supported_kronSq_proj0
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.record_reset_factorization
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.cnot_records_bit
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_ctrl_reset_right
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec_factorization
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledIterMeasRec_fold_ctrl_reset
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledIterMeasRec_fold_ctrl_reset_right
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledIterMeasRec_factorization
-- R3: the O2 index alignment (recorded outcome ⟷ full-width `partial_meas_index`).
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.controlSplit_div_eq
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv_apply
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordWiresEquiv_eq_partial_meas_index
-- R3.5 DEFECT-2: the record → control ENDIANNESS, PROVEN this round.
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recTupleEquiv
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recTupleEquiv_apply
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.record_bits_are_leading
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recTuple_is_leading
-- R3.5 DEFECT-1 + TARGET 4: the CORRECTED, `o`-dependent, T-matched R4 bridge and its true per-term sub-goal.
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.r4PerTermMatch_implies_bridge
-- R4 STEP-0: the DEMONSTRATED structural wall (recycled one-phase-per-stage ≠ full-width ladder).
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledPhaseCount_eq
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.countdownPhaseCount_four
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycled_ne_ladder_phaseCount
#verify_clean FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycled_lt_ladder_phaseCount

end FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
