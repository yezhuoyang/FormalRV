/-
  FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder
  ════════════════════════════════════════════════════════════════════════════
  PAPER-ORDER FAITHFULNESS of the recycled faithful QFT stage.

  ── THE GAP THIS FILE CLOSES ──  `RecycledFaithfulQFT.recStageFaithful` places the phase-kick `pk k`
  IMMEDIATELY after the `H 0` prep and BEFORE the feed-forward crz-fold:

      recStageFaithful   =  H 0 ; pk k ; [recycledLadderFold ; H 0 ; meas-record]

  GE2021's Fig. exponent-grouping order is instead: |+⟩-prep (`H 0`); FEED-FORWARD (the classically
  controlled `R_z` fold from the recorded bits); Input `e[…]` (`pk k` = the controlled modular
  multiplication); QFT-Hadamard (`H 0`); meter — i.e. the phase-kick comes AFTER the feed-forward:

      recStagePaperOrder =  H 0 ; recycledLadderFold ; pk k ; H 0 ; meas-record

  NUMERICALLY VALIDATED (`.recycle_design/validate_perstage.py`, test C, worst dev 2.8e-17): the two
  orders agree EXACTLY when `pk` is CONTROLLED on the reused wire `0` (block-diagonal w.r.t. the wire-0
  projectors — true for the physical controlled-modmult), and DIFFER (0.14) for a non-controlled `pk`.

  ── WHAT IS PROVEN ──  Under
    • `hctrl`   : `proj 0 b` commutes with `uc_eval (pk k)` (pk is wire-0-controlled), and
    • `hpk_rec` : `proj (rec jc) b` commutes with `uc_eval (pk k)` for the higher record wires
                  `k+1 ≤ jc < w` (pk does not touch the feed-forward's classical controls),
  the faithful stage and the paper-order stage are CHANNEL-EQUAL on EVERY density (`∀ ρ` — no
  MeasFixed / freshness needed: the commutation is done at the raw `scCPhase` measurement-branch level),
  and hence so are the full countdowns.  Also proven: the matrix-level core `pk_comm_recCrzFold`
  (`[pk, recCrzFold] = 0`) via a projector decomposition of `controlled_Rz`, and a concrete
  NON-VACUITY witness (`pk k := controlled_Rz 0 3 θ`, a genuine wire-0-controlled kick).

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` every theorem.
  Maximal REUSE: `recycledLadderFold` / `recordResetBody` / `scCPhase_c_eval` / `recCrzFold` /
  `proj_comm_controlled_Rz` / `controlled_Rz_acts_on_basis_correct` — only the pk POSITION differs
  between the two stage objects.
-/
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder

open FormalRV.Framework
open FormalRV.Resource (BaseComWellTyped)
open FormalRV.SQIRPort (controlled_Rz controlled_Rz_acts_on_basis_correct
  matrix_eq_of_f_to_vec_action)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase scCPhase_c_eval)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify (proj_comm_controlled_Rz)
open FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
  (recycledLadderStageRec recycledLadderFold recycledLadderFold_wellTyped recCrzFold)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
  (recordResetBody recordResetBody_wellTyped)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
  (recStageFaithful recCountdownFaithful)

/-! ### §1 — the PAPER-ORDER stage and countdown.

Built from the SAME primitives as `recStageFaithful` (`H 0`, `recycledLadderFold`, `pk k`,
`recordResetBody`-measurement) — ONLY the position of `pk k` differs (after the fold instead of
before it). -/

/-- **The PAPER-ORDER recycled faithful ladder stage** — GE2021's Fig. exponent-grouping order:
    1. `H 0`                       — |0⟩→|+⟩ prep of the reused control wire (the "|+⟩-prep");
    2. `recycledLadderFold`        — the FEED-FORWARD: classically controlled `R_z` fold from the
                                     already-recorded bits `rec (k+1) … rec (w−1)` into wire `0`;
    3. `pk k`                      — the "Input `e[…]`" PHASE-KICK (the controlled modular
                                     multiplication, controlled on the reused wire `0`);
    4. `H 0`                       — the QFT-Hadamard;
    5. `meas 0 (recordResetBody 0 (rec k)) cskip` — the meter: record the outcome on `rec k`, reset
                                     wire `0` to |0⟩.
    Compare `recStageFaithful`, which places `pk k` at position 2 (BEFORE the feed-forward).  Every
    sub-object is SHARED with the faithful stage; only the `pk` position differs.  Mirrors
    `.recycle_design/validate_perstage.py`'s `recStage_paperorder`. -/
noncomputable def recStagePaperOrder {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H 0))
    (Com.useq (recycledLadderFold w k ang rec)
      (Com.useq (Com.embedU (pk k))
        (Com.useq (Com.embedU (BaseUCom.H 0))
          (Com.meas 0 (recordResetBody 0 (rec k)) Com.cskip))))

/-- **The PAPER-ORDER faithful countdown** — stages `k = n−1 … 0` in countdown order, mirroring
    `recCountdownFaithful`'s recursion with `recStagePaperOrder` in place of `recStageFaithful`. -/
noncomputable def recCountdownPaperOrder {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) : Nat → BaseCom dim
  | 0 => Com.cskip
  | k + 1 => Com.useq (recStagePaperOrder w k ang rec pk) (recCountdownPaperOrder w ang rec pk k)

/-! ### §2 — well-typedness (same obligations as the faithful objects; only the order changed). -/

/-- Well-typedness of one paper-order stage: `⟨H 0, fold, pk k, H 0, meas-record⟩`, with the same
    hypotheses as `recStageFaithful_wellTyped`. -/
theorem recStagePaperOrder_wellTyped {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) (hdim : 0 < dim)
    (hrec : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim) (hreck : rec k < dim)
    (hreck0 : (0 : Nat) ≠ rec k) (hpk : UCom.WellTyped dim (pk k)) :
    BaseComWellTyped (recStagePaperOrder (dim := dim) w k ang rec pk) :=
  ⟨UCom.WellTyped.app1 hdim, recycledLadderFold_wellTyped w k ang rec hdim hrec, hpk,
    UCom.WellTyped.app1 hdim, hdim, recordResetBody_wellTyped 0 (rec k) hdim hreck hreck0, trivial⟩

/-- Well-typedness of the paper-order countdown — mirror of `recCountdownFaithful_wellTyped`. -/
theorem recCountdownPaperOrder_wellTyped {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) (hdim : 0 < dim) (hrec : ∀ jc, rec jc < dim)
    (hreck0 : ∀ k, (0 : Nat) ≠ rec k) (hpk : ∀ k, UCom.WellTyped dim (pk k)) :
    ∀ n, BaseComWellTyped (recCountdownPaperOrder (dim := dim) w ang rec pk n) := by
  intro n
  induction n with
  | zero => exact trivial
  | succ k ih =>
    exact ⟨recStagePaperOrder_wellTyped w k ang rec pk hdim
      (fun jc _ _ => hrec jc) (hrec k) (hreck0 k) (hpk k), ih⟩

/-! ### §3 — projector decompositions of the diagonal gates.

The route to `[pk, fold] = 0`: each fold factor is built from wire projectors — `Rz θ q` is
`proj q false + e^{iθ} • proj q true`, and `controlled_Rz c tgt θ` is
`proj c false + proj c true · Rz θ tgt` — so ANY matrix commuting with the wire projectors commutes
with the gates.  Proven entrywise against the existing basis-action semantics
(`f_to_vec_Rz_uc_eval` / `controlled_Rz_acts_on_basis_correct` + `f_to_vec_proj`), lifted by
`matrix_eq_of_f_to_vec_action`. -/

/-- **`Rz` projector decomposition**: `uc_eval (Rz θ q) = proj q false + e^{iθ} • proj q true`.
    Both sides scale each basis column `f_to_vec dim f` by `if f q then e^{iθ} else 1`. -/
theorem uc_eval_Rz_proj_decompose {dim : Nat} (q : Nat) (hq : q < dim) (θ : ℝ) :
    uc_eval (BaseUCom.Rz θ q : BaseUCom dim)
      = BaseUCom.proj q dim false
        + Complex.exp ((θ : ℂ) * Complex.I) • BaseUCom.proj q dim true := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [f_to_vec_Rz_uc_eval dim q hq θ f, Matrix.add_mul, Matrix.smul_mul,
      f_to_vec_proj dim q hq false f, f_to_vec_proj dim q hq true f]
  by_cases hf : f q <;> simp [hf]

/-- **`controlled_Rz` projector decomposition**:
    `uc_eval (controlled_Rz c tgt θ) = proj c false + proj c true · uc_eval (Rz θ tgt)` — the
    control-0 block is the identity, the control-1 block is the target `Rz`.  Entrywise against
    `controlled_Rz_acts_on_basis_correct`. -/
theorem uc_eval_controlled_Rz_proj_decompose {dim : Nat} (c tgt : Nat) (hc : c < dim)
    (ht : tgt < dim) (hct : c ≠ tgt) (θ : ℝ) :
    uc_eval (controlled_Rz c tgt θ : BaseUCom dim)
      = BaseUCom.proj c dim false
        + BaseUCom.proj c dim true * uc_eval (BaseUCom.Rz θ tgt : BaseUCom dim) := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [controlled_Rz_acts_on_basis_correct dim c tgt hc ht hct θ f, Matrix.add_mul,
      Matrix.mul_assoc, f_to_vec_Rz_uc_eval dim tgt ht θ f, Matrix.mul_smul,
      f_to_vec_proj dim c hc false f, f_to_vec_proj dim c hc true f]
  by_cases hfc : f c <;> by_cases hft : f tgt <;> simp [hfc, hft]

/-! ### §4 — commutation from projector-commutation (the algebraic engine). -/

/-- A matrix commuting with both wire-`q` projectors commutes with `uc_eval (Rz θ q)` — direct from
    the projector decomposition. -/
theorem comm_Rz_of_proj_comm {dim : Nat} (q : Nat) (hq : q < dim) (θ : ℝ) (M : Square dim)
    (hcomm : ∀ b, BaseUCom.proj q dim b * M = M * BaseUCom.proj q dim b) :
    uc_eval (BaseUCom.Rz θ q : BaseUCom dim) * M
      = M * uc_eval (BaseUCom.Rz θ q : BaseUCom dim) := by
  rw [uc_eval_Rz_proj_decompose q hq θ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hcomm false, hcomm true]

/-- A matrix commuting with the control-wire AND target-wire projectors commutes with
    `uc_eval (controlled_Rz c tgt θ)` — from the projector decomposition + `comm_Rz_of_proj_comm`. -/
theorem comm_controlled_Rz_of_proj_comm {dim : Nat} (c tgt : Nat) (hc : c < dim)
    (ht : tgt < dim) (hct : c ≠ tgt) (θ : ℝ) (M : Square dim)
    (hcomm_c : ∀ b, BaseUCom.proj c dim b * M = M * BaseUCom.proj c dim b)
    (hcomm_t : ∀ b, BaseUCom.proj tgt dim b * M = M * BaseUCom.proj tgt dim b) :
    uc_eval (controlled_Rz c tgt θ : BaseUCom dim) * M
      = M * uc_eval (controlled_Rz c tgt θ : BaseUCom dim) := by
  have hRz := comm_Rz_of_proj_comm tgt ht θ M hcomm_t
  rw [uc_eval_controlled_Rz_proj_decompose c tgt hc ht hct θ, Matrix.add_mul, Matrix.mul_add,
      hcomm_c false]
  congr 1
  rw [Matrix.mul_assoc, hRz, ← Matrix.mul_assoc, hcomm_c true, Matrix.mul_assoc]

/-- **Generic `[M, recCrzFold] = 0`.**  A matrix commuting with the fold's target-wire projectors
    and every control-wire projector commutes with the whole coherent fold matrix
    `recCrzFold g tgt a js`.  Reverse fold induction on `comm_controlled_Rz_of_proj_comm`. -/
theorem comm_recCrzFold_of_proj_comm {dim : Nat} (tgt : Nat) (htgt : tgt < dim)
    (g : Nat → Nat) (a : Nat → ℝ) (js : List Nat) (M : Square dim)
    (hg : ∀ jc ∈ js, g jc < dim ∧ g jc ≠ tgt)
    (hcomm_t : ∀ b, BaseUCom.proj tgt dim b * M = M * BaseUCom.proj tgt dim b)
    (hcomm_g : ∀ jc ∈ js, ∀ b,
      BaseUCom.proj (g jc) dim b * M = M * BaseUCom.proj (g jc) dim b) :
    recCrzFold (dim := dim) g tgt a js * M = M * recCrzFold (dim := dim) g tgt a js := by
  unfold recCrzFold
  induction js using List.reverseRecOn with
  | nil => simp
  | append_singleton l y ih =>
    have hgy := hg y (by simp)
    have hcy := hcomm_g y (by simp)
    have hl := ih (fun jc hjc => hg jc (by simp [hjc]))
                  (fun jc hjc => hcomm_g jc (by simp [hjc]))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc,
        comm_controlled_Rz_of_proj_comm (g y) tgt hgy.1 htgt hgy.2 (a y) M hcy hcomm_t,
        Matrix.mul_assoc]

/-- **★ THE CORE COMMUTATION `[pk, fold] = 0` (matrix level).**  For a phase-kick `pk k` that is
    CONTROLLED on the reused wire `0` (`hctrl`: block-diagonal w.r.t. the wire-0 projectors — true
    for the physical controlled-modmult) and does not touch the higher record wires (`hpk_rec` —
    the same shape the existing `recStageFaithful_eq_cohStage` chain uses), the pk matrix commutes
    with the feed-forward fold matrix `recCrzFold rec 0 (ang k) (range' (k+1) (w−(k+1)))` — i.e.
    `recycledLadderFold`'s coherent form (`recycledLadderFold_coherent`).  `hrec` (record wires in
    range and off the target `0`) is needed by the `controlled_Rz` projector decomposition. -/
theorem pk_comm_recCrzFold {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ) (rec : Nat → Nat)
    (pk : Nat → BaseUCom dim) (hdim : 0 < dim)
    (hrec : ∀ jc, k + 1 ≤ jc → jc < w → rec jc < dim ∧ rec jc ≠ 0)
    (hctrl : ∀ b : Bool,
      BaseUCom.proj 0 dim b * uc_eval (pk k) = uc_eval (pk k) * BaseUCom.proj 0 dim b)
    (hpk_rec : ∀ jc, k + 1 ≤ jc → jc < w → ∀ b,
      BaseUCom.proj (rec jc) dim b * uc_eval (pk k)
        = uc_eval (pk k) * BaseUCom.proj (rec jc) dim b) :
    recCrzFold (dim := dim) rec 0 (ang k) (List.range' (k + 1) (w - (k + 1))) * uc_eval (pk k)
      = uc_eval (pk k)
        * recCrzFold (dim := dim) rec 0 (ang k) (List.range' (k + 1) (w - (k + 1))) :=
  comm_recCrzFold_of_proj_comm 0 hdim rec (ang k) (List.range' (k + 1) (w - (k + 1)))
    (uc_eval (pk k))
    (fun jc hjc => by rw [List.mem_range'_1] at hjc; exact hrec jc (by omega) (by omega))
    hctrl
    (fun jc hjc => by rw [List.mem_range'_1] at hjc; exact hpk_rec jc (by omega) (by omega))

/-! ### §5 — the CHANNEL-level commutation (no MeasFixed, no freshness — raw densities).

The stage equality must hold on EVERY density, where the fold is NOT coherent (its `scCPhase`
measurements are real).  So we commute pk past the fold at the raw measurement-branch level: each
`scCPhase c tgt θ` branch is a projector/`Rz` conjugation, and pk commutes with both. -/

/-- **Conjugation swap**: if `U` and `V` commute, the conjugations `·↦U·Uᴴ` and `·↦V·Vᴴ` commute:
    `U (V ρ Vᴴ) Uᴴ = V (U ρ Uᴴ) Vᴴ`.  (Adjoint side via `(UV)ᴴ = VᴴUᴴ`.) -/
theorem conj_conj_swap {dim : Nat} (U V ρ : Square dim) (h : U * V = V * U) :
    U * (V * ρ * V.conjTranspose) * U.conjTranspose
      = V * (U * ρ * U.conjTranspose) * V.conjTranspose := by
  have hT : V.conjTranspose * U.conjTranspose = U.conjTranspose * V.conjTranspose := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, h]
  calc U * (V * ρ * V.conjTranspose) * U.conjTranspose
      = (U * V) * ρ * (V.conjTranspose * U.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (V * U) * ρ * (U.conjTranspose * V.conjTranspose) := by rw [h, hT]
    _ = V * (U * ρ * U.conjTranspose) * V.conjTranspose := by simp only [Matrix.mul_assoc]

/-- **A unitary commutes past one `scCPhase` CHANNEL.**  If `uc_eval U` commutes with the control
    projectors (`hcomm_c`) and with the fed-forward target `Rz` (`hRz`), then conjugation by `U`
    commutes with the `scCPhase c tgt θ` measure-and-feed-forward channel on EVERY density — both
    measurement branches swap by `conj_conj_swap`.  No wire bounds needed (they live inside the
    hypotheses). -/
theorem scCPhase_embedU_comm {dim : Nat} (c tgt : Nat) (θ : ℝ) (U : BaseUCom dim)
    (hcomm_c : ∀ b,
      BaseUCom.proj c dim b * uc_eval U = uc_eval U * BaseUCom.proj c dim b)
    (hRz : uc_eval (BaseUCom.Rz θ tgt : BaseUCom dim) * uc_eval U
      = uc_eval U * uc_eval (BaseUCom.Rz θ tgt : BaseUCom dim))
    (ρ : DensityMat dim) :
    BaseCom.c_eval (scCPhase (dim := dim) c tgt θ) (BaseCom.c_eval (Com.embedU U) ρ)
      = BaseCom.c_eval (Com.embedU U) (BaseCom.c_eval (scCPhase (dim := dim) c tgt θ) ρ) := by
  simp only [scCPhase_c_eval, BaseCom.c_eval_embedU]
  rw [Matrix.mul_add, Matrix.add_mul,
      conj_conj_swap (BaseUCom.proj c dim true) (uc_eval U) ρ (hcomm_c true),
      conj_conj_swap (BaseUCom.proj c dim false) (uc_eval U) ρ (hcomm_c false),
      conj_conj_swap (uc_eval (BaseUCom.Rz θ tgt : BaseUCom dim)) (uc_eval U)
        (BaseUCom.proj c dim true * ρ * (BaseUCom.proj c dim true).conjTranspose) hRz]

/-- **★ A wire-0-controlled unitary commutes past the whole FEED-FORWARD FOLD channel.**  For `U`
    commuting with the wire-0 projectors (`hctrl`) and the higher record-wire projectors
    (`hrec_comm`), conjugation by `U` commutes with the full `recycledLadderFold w k ang rec`
    channel on EVERY density.  Fold induction on `scCPhase_embedU_comm`; the per-gate `Rz` on wire
    `0` commutes with `U` by `comm_Rz_of_proj_comm` from `hctrl` alone.  NOTE the minimal
    hypotheses: NO record-wire bounds, NO injectivity, NO MeasFixed — only `0 < dim` (to decompose
    the wire-0 `Rz`) and the two commutation families. -/
theorem embedU_comm_recycledLadderFold {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (U : BaseUCom dim) (hdim : 0 < dim)
    (hctrl : ∀ b : Bool,
      BaseUCom.proj 0 dim b * uc_eval U = uc_eval U * BaseUCom.proj 0 dim b)
    (hrec_comm : ∀ jc, k + 1 ≤ jc → jc < w → ∀ b,
      BaseUCom.proj (rec jc) dim b * uc_eval U = uc_eval U * BaseUCom.proj (rec jc) dim b)
    (ρ : DensityMat dim) :
    BaseCom.c_eval (recycledLadderFold (dim := dim) w k ang rec)
        (BaseCom.c_eval (Com.embedU U) ρ)
      = BaseCom.c_eval (Com.embedU U)
          (BaseCom.c_eval (recycledLadderFold (dim := dim) w k ang rec) ρ) := by
  have hRz0 : ∀ θ : ℝ, uc_eval (BaseUCom.Rz θ 0 : BaseUCom dim) * uc_eval U
      = uc_eval U * uc_eval (BaseUCom.Rz θ 0 : BaseUCom dim) :=
    fun θ => comm_Rz_of_proj_comm 0 hdim θ (uc_eval U) hctrl
  have hgen : ∀ (l : List Nat), (∀ jc ∈ l, k + 1 ≤ jc ∧ jc < w) → ∀ σ : DensityMat dim,
      BaseCom.c_eval
          ((l.foldl (fun c jc => Com.useq c (scCPhase (rec jc) 0 (ang k jc))) Com.cskip
            : BaseCom dim))
          (BaseCom.c_eval (Com.embedU U) σ)
        = BaseCom.c_eval (Com.embedU U)
            (BaseCom.c_eval
              ((l.foldl (fun c jc => Com.useq c (scCPhase (rec jc) 0 (ang k jc))) Com.cskip
                : BaseCom dim)) σ) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ σ; rfl
    | append_singleton l x ih =>
      intro hmem σ
      have hx := hmem x (by simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [BaseCom.c_eval_useq]
      rw [ih (fun jc hjc => hmem jc (by simp [hjc])) σ]
      exact scCPhase_embedU_comm (rec x) 0 (ang k x) U
        (fun b => hrec_comm x hx.1 hx.2 b) (hRz0 (ang k x)) _
  unfold recycledLadderFold
  exact hgen (List.range' (k + 1) (w - (k + 1)))
    (fun jc hjc => by rw [List.mem_range'_1] at hjc; omega) ρ

/-! ### §6 — ★★ THE HEADLINE: faithful order = paper order (channel equality, every density). -/

/-- **★★ PAPER-ORDER FAITHFULNESS (per stage).**  Under the AMBIENT CONTROLLED hypothesis `hctrl`
    (the pk is block-diagonal w.r.t. the wire-0 projectors — true for the physical
    controlled-modmult, the GE2021 "Input `e[…]`") and the record-wire locality `hpk_rec` (same
    shape as `recStageFaithful_eq_cohStage`'s `hpk_comm`), the faithful stage (`H0 ; pk ; fold ;
    H0 ; meas-record`) and the PAPER-ORDER stage (`H0 ; fold ; pk ; H0 ; meas-record`) are
    CHANNEL-EQUAL on EVERY density.  Matrix content: `H0·[fold]·pk·H0 = H0·pk·[fold]·H0` — exactly
    the fold/pk commutation conjugated into the channel; the outer `H0`s and the measure-record are
    IDENTICAL on both sides, so the equality reduces to `embedU_comm_recycledLadderFold` at the
    post-prep density.  HYPOTHESES (all minimal): `hdim : 0 < dim` (wire `0` exists — needed only
    to decompose the fed-forward `Rz` on wire `0`); `hctrl` (WITHOUT it the claim is FALSE —
    `.recycle_design/validate_perstage.py` test C shows 0.14 divergence for a non-controlled pk);
    `hpk_rec` (pk must not touch the fold's classical controls; holds by wire-disjointness for the
    canonical `pkRec` embedding).  NO record-wire bounds / injectivity / MeasFixed needed. -/
theorem recStageFaithful_eq_paperOrder {dim : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) (hdim : 0 < dim)
    (hctrl : ∀ b : Bool,
      BaseUCom.proj 0 dim b * uc_eval (pk k) = uc_eval (pk k) * BaseUCom.proj 0 dim b)
    (hpk_rec : ∀ jc, k + 1 ≤ jc → jc < w → ∀ b,
      BaseUCom.proj (rec jc) dim b * uc_eval (pk k)
        = uc_eval (pk k) * BaseUCom.proj (rec jc) dim b) :
    ∀ ρ : DensityMat dim,
      BaseCom.c_eval (recStageFaithful (dim := dim) w k ang rec pk) ρ
        = BaseCom.c_eval (recStagePaperOrder (dim := dim) w k ang rec pk) ρ := by
  intro ρ
  unfold recStageFaithful recStagePaperOrder recycledLadderStageRec
  simp only [BaseCom.c_eval_useq]
  rw [embedU_comm_recycledLadderFold w k ang rec (pk k) hdim hctrl hpk_rec]

/-- **★★ PAPER-ORDER FAITHFULNESS (countdown).**  Same hypotheses for every stage `k` ⇒ the FULL
    faithful countdown and the full paper-order countdown are channel-equal on every density, for
    every stage count `n`.  Induction on `n`; stages are equal pointwise
    (`recStageFaithful_eq_paperOrder`), so the composed channels agree. -/
theorem recCountdownFaithful_eq_paperOrder {dim : Nat} (w : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) (pk : Nat → BaseUCom dim) (hdim : 0 < dim)
    (hctrl : ∀ k, ∀ b : Bool,
      BaseUCom.proj 0 dim b * uc_eval (pk k) = uc_eval (pk k) * BaseUCom.proj 0 dim b)
    (hpk_rec : ∀ k jc, k + 1 ≤ jc → jc < w → ∀ b,
      BaseUCom.proj (rec jc) dim b * uc_eval (pk k)
        = uc_eval (pk k) * BaseUCom.proj (rec jc) dim b) :
    ∀ n, ∀ ρ : DensityMat dim,
      BaseCom.c_eval (recCountdownFaithful (dim := dim) w ang rec pk n) ρ
        = BaseCom.c_eval (recCountdownPaperOrder (dim := dim) w ang rec pk n) ρ := by
  intro n
  induction n with
  | zero => intro ρ; rfl
  | succ k ih =>
    intro ρ
    show BaseCom.c_eval (recCountdownFaithful (dim := dim) w ang rec pk k)
          (BaseCom.c_eval (recStageFaithful (dim := dim) w k ang rec pk) ρ)
        = BaseCom.c_eval (recCountdownPaperOrder (dim := dim) w ang rec pk k)
          (BaseCom.c_eval (recStagePaperOrder (dim := dim) w k ang rec pk) ρ)
    rw [recStageFaithful_eq_paperOrder w k ang rec pk hdim (hctrl k) (hpk_rec k) ρ, ih]

/-! ### §7 — NON-VACUITY: a concrete nontrivial CONTROLLED pk satisfying `hctrl`.

`pk k := controlled_Rz 0 tgt θ` is a genuine wire-0-CONTROLLED two-qubit kick (the physical shape:
control = the reused wire `0`, target = a work wire) — for generic `θ` it is entangling and ≠ 1.
Its wire-0 block-diagonality is EXACTLY `proj_comm_controlled_Rz` (diagonal gate), so `hctrl` is
demonstrably satisfiable by a physical-shaped kick. -/

/-- **The controlled-kick witness satisfies `hctrl`**: `proj 0 b` commutes with
    `controlled_Rz 0 tgt θ` (a diagonal gate controlled ON wire `0`).  Direct
    `proj_comm_controlled_Rz`. -/
theorem controlledRz_kick_satisfies_hctrl {dim : Nat} (tgt : Nat) (hdim : 0 < dim)
    (ht : tgt < dim) (h0t : (0 : Nat) ≠ tgt) (θ : ℝ) (b : Bool) :
    BaseUCom.proj 0 dim b * uc_eval (controlled_Rz 0 tgt θ : BaseUCom dim)
      = uc_eval (controlled_Rz 0 tgt θ : BaseUCom dim) * BaseUCom.proj 0 dim b :=
  proj_comm_controlled_Rz 0 0 tgt hdim hdim ht h0t b θ

/-- **★ NON-VACUITY WITNESS (headline instantiated).**  On the concrete 4-wire frame (wire `0` =
    reused control, wires `1,2` = records `rec j = 1+j` at `w = 2`, wire `3` = work), with the
    genuine wire-0-controlled phase-kick `pk k := controlled_Rz 0 3 θ` (entangling for generic
    `θ`), the faithful and paper-order countdowns are channel-equal for EVERY `n`, `ρ`, `ang`,
    `θ` — all hypotheses of `recCountdownFaithful_eq_paperOrder` DISCHARGED
    (`proj_comm_controlled_Rz` for both `hctrl` and `hpk_rec`).  So the controlled hypothesis is
    satisfiable by a physical-shaped kick and the headline is non-vacuous. -/
theorem recCountdown_paperOrder_nonvacuous (ang : Nat → Nat → ℝ) (θ : ℝ) :
    ∀ n, ∀ ρ : DensityMat 4,
      BaseCom.c_eval (recCountdownFaithful (dim := 4) 2 ang (fun j => 1 + j)
          (fun _ => controlled_Rz 0 3 θ) n) ρ
        = BaseCom.c_eval (recCountdownPaperOrder (dim := 4) 2 ang (fun j => 1 + j)
            (fun _ => controlled_Rz 0 3 θ) n) ρ :=
  recCountdownFaithful_eq_paperOrder 2 ang (fun j => 1 + j) (fun _ => controlled_Rz 0 3 θ)
    (by omega)
    (fun _ b => proj_comm_controlled_Rz 0 0 3 (by omega) (by omega) (by omega) (by omega) b θ)
    (fun _ jc h1 h2 b =>
      proj_comm_controlled_Rz (1 + jc) 0 3 (by omega) (by omega) (by omega) (by omega) b θ)

end FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder

/-! ### §8 — Kernel-cleanliness gates. -/

namespace FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder

#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.recStagePaperOrder_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.recCountdownPaperOrder_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.uc_eval_Rz_proj_decompose
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.uc_eval_controlled_Rz_proj_decompose
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.comm_Rz_of_proj_comm
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.comm_controlled_Rz_of_proj_comm
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.comm_recCrzFold_of_proj_comm
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.pk_comm_recCrzFold
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.conj_conj_swap
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.scCPhase_embedU_comm
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.embedU_comm_recycledLadderFold
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.recStageFaithful_eq_paperOrder
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.recCountdownFaithful_eq_paperOrder
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.controlledRz_kick_satisfies_hctrl
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder.recCountdown_paperOrder_nonvacuous

end FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulPaperOrder
