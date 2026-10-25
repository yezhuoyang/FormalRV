/-
  **(G2-1), THE MATRIX LIFT — `Com.control?` GETS ITS CHANNEL, ON ITS WELL-TYPED DOMAIN.**

  `ProgramRow.lean` §13c names the missing step of (G2-1) as the MATRIX `useq` lift

      (P₀ + P₁·B) · (P₀ + P₁·A)  =  P₀ + P₁·(B·A)

  needing `P₀P₁ = 0`, `Pᵢ² = Pᵢ`, `P₀ + P₁ = I`, and that `A`, `B` COMMUTE with both
  projectors (they are fresh at the control wire).  This file proves exactly that and
  ships the resulting `ChannelDecomp`:

      Com.control? q C = some C'   ⇒   ∀ ρ, c_eval C' ρ = M ρ Mᴴ,
      M = pad_u dim q proj0 + pad_u dim q proj1 * comMat C

  where `comMat` is the composite unitary MATRIX of a measurement-free `BaseCom`.

  ## WHY `comMat` AND NOT THE SHIPPED `comUnitary`
  `SignedCircBridge.comUnitary` maps `Com.cskip ↦ BaseUCom.SKIP = ID 0` — a GATE AT WIRE 0
  (`Core/ControlCompile.lean:228` records exactly this trap).  Its `support` therefore
  contains `0`, and the freshness hypothesis `pad_u_comm_uc_eval_of_fresh` consumes would be
  UNSATISFIABLE at `q = 0` over any `cskip`-carrying body — i.e. over every unrolled loop.
  `comMat Com.cskip = 1` has no wire at all, so the commutation goes through on the compiler's
  ACTUAL domain.  ⚠ This is not a cosmetic choice: it is the difference between a theorem that
  fires on `Shor`'s loop bodies and one that is vacuous there.

  ## WHAT IS DERIVED, NOT ASSUMED
  `Com.control? q C = some C'` ALREADY forces `q ∉ u.support` at every `embedU` leaf and forbids
  `meas` everywhere.  So `q ∉ C.leafWires`, `MeasFree C` and `MeasFree C'` are all CONCLUSIONS
  (§2).  The theorem's only hypotheses are `q < dim`, the compile itself, and `Com.LeafWT C`
  (which `control_compile_adequate` needs at the leaves).

  ## ★ IT SUBSUMES `Relabels` (§6), AND REACHES WHERE `Relabels` CANNOT (§7)
  `ControlLift.lean` §Z proves `Relabels` is STRICTLY narrower than `Com.control?`'s domain:
  `negI_not_relabels_any` (no `g` works for `negI = Z;X;Z;X`, a global `-I`) and `h_in_domain`
  (a Hadamard leaf is not a basis permutation at all).  §6 re-derives
  `OuterRelabel dim C' (ctrlRelabel q g)` from the matrix theorem — so nothing downstream is
  lost — and §7 ships the two bodies `Relabels` provably cannot reach WITH their channels in
  closed form:

    * `c_eval (ctrl₁ negI) ρ = Z₁ ρ Z₁`  — **the controlled global `-I` IS a `Z` on the
      control wire.**  Exactly the relative phase that made `outerRelabel_is_NOT_enough` true,
      now IDENTIFIED instead of merely refuted.
    * `c_eval (ctrl₁ (H 0)) ρ = CH ρ CHᴴ` with `CH = pad_ctrl 2 1 0 hMatrix` — the compiled
      term IS the textbook controlled-Hadamard.

  ## ⚠ WHAT THIS RETIRES (for whoever lands it)
  `Core/ControlCompile.lean:242-249` says "no theorem anywhere says the term `Com.control? c C`
  MEANS the controlled channel of `C`.  Do not cite this compile as adequate."  After this file
  that sentence is FALSE: `channelDecomp_control?` is that theorem.
  ⚠⚠ **BUT NOT ON THE COMPILER'S *WHOLE* DOMAIN — AN EARLIER DRAFT OF THIS HEADER SAID SO AND WAS
  WRONG BY ONE HYPOTHESIS.**  `channelDecomp_control?` also needs `Com.LeafWT C`, which
  `Com.control? q C = some C'` does NOT imply: at `dim = 2`, `q = 0`, `C = Com.embedU (BaseUCom.X 5)`
  the compile SUCCEEDS (`0 ∉ (X 5).support = [5]`) while `UCom.WellTyped 2 (X 5)` is false.
  `LeafWT` is a syntactic wire-bound check and is discharged in every witness here, so this is a
  real but cheap side condition — not a reason to doubt the theorem, and not something to omit
  when quoting it.
  ⚠ AND IT IS NOT YET WIRED: nothing in the tree imports this file, so the three docstrings named
  below still stand as written.  Retiring them is a follow-up edit, not a consequence of landing.  `ProgramRow.lean` §13c's "(G2-1) `Com.control?` HAS NO SEMANTICS" and
  `QParamSpec/FormalRV.Examples.Shor.R.lean:828`'s open item 3 want the same edit.  `ControlLift.lean`'s ⚠⚠⚠ header
  ("THIS DOES NOT CLOSE (G2-1) AS THE TREE RECORDS IT") is likewise superseded — its §Z coverage
  limit is now a limit of `Relabels`, not of the lane (§6, §7 here).
  ⚠ (G2-2) and (G2-3) are UNTOUCHED; Goal 2 is not closed by this file.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Textbook.Semantic.Composition.ControlLift
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge

namespace FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.BQAlgo
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (OuterRelabel)
open FormalRV.Shor.MeasuredStageCoherence (conj_outer_product₂)
open Matrix

/-! # §1  THE COMPOSITE MATRIX, THE MEASUREMENT-FREE FRAGMENT, AND `ChannelDecomp` -/

/-- **THE COMPOSITE UNITARY MATRIX of a `BaseCom`.**  `cskip ↦ 1` (NOT `SKIP = ID 0`; see the
    header), `embedU u ↦ uc_eval u`, `useq a b ↦ (matrix of b) * (matrix of a)` — matrix
    multiplication is right-to-left, and `c_eval (useq a b) ρ = c_eval b (c_eval a ρ)`.
    `meas ↦ 0`: junk on an arm every consumer excludes (`MeasFree`). -/
noncomputable def comMat {dim : Nat} : BaseCom dim → Square dim
  | Com.cskip => 1
  | Com.embedU u => uc_eval u
  | Com.useq a b => comMat b * comMat a
  | Com.meas _ _ _ => 0

@[simp] theorem comMat_cskip {dim : Nat} : comMat (Com.cskip : BaseCom dim) = 1 := rfl

@[simp] theorem comMat_embedU {dim : Nat} (u : BaseUCom dim) :
    comMat (Com.embedU u) = uc_eval u := rfl

@[simp] theorem comMat_useq {dim : Nat} (a b : BaseCom dim) :
    comMat (Com.useq a b) = comMat b * comMat a := rfl

/-- The measurement-free fragment — the exact domain on which `comMat` is the channel. -/
def MeasFree {dim : Nat} : BaseCom dim → Prop
  | Com.cskip => True
  | Com.embedU _ => True
  | Com.useq a b => MeasFree a ∧ MeasFree b
  | Com.meas _ _ _ => False

theorem measFree_useq_iff {dim : Nat} (a b : BaseCom dim) :
    MeasFree (Com.useq a b) ↔ (MeasFree a ∧ MeasFree b) := Iff.rfl

theorem measFree_meas_iff {dim : Nat} (n : Nat) (a b : BaseCom dim) :
    MeasFree (Com.meas n a b) ↔ False := Iff.rfl

/-- **THE DELIVERABLE'S SHAPE.**  `C`'s channel is conjugation by the single matrix `M`. -/
def ChannelDecomp {dim : Nat} (C : BaseCom dim) (M : Square dim) : Prop :=
  ∀ ρ : DensityMat dim, c_eval C ρ = M * ρ * Mᴴ

/-- On the measurement-free fragment, `comMat` IS the channel. -/
theorem channelDecomp_comMat {dim : Nat} :
    ∀ (C : BaseCom dim), MeasFree C → ChannelDecomp C (comMat C) := by
  intro C
  induction C with
  | cskip => intro _ ρ; show ρ = _; simp
  | embedU u => intro _ ρ; rfl
  | useq a b iha ihb =>
      intro hmf ρ
      obtain ⟨ha, hb⟩ := (measFree_useq_iff a b).mp hmf
      show c_eval b (c_eval a ρ) = _
      rw [iha ha ρ, ihb hb _, comMat_useq, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  | meas n a b _ _ => intro hmf; exact ((measFree_meas_iff n a b).mp hmf).elim

/-! # §2  ★★★ EVERY SIDE CONDITION IS A **CONCLUSION** OF THE COMPILE

`Com.control? q C = some C'` is not merely a syntactic fact: the `embedU` arm is GUARDED by
`q ∉ u.support` and the `meas` arm returns `none`.  So the three hypotheses one would be
tempted to assume — leaf freshness, `MeasFree C`, `MeasFree C'` — are all derivable. -/

theorem not_mem_leafWires_of_control? {dim q : Nat} :
    ∀ (C C' : BaseCom dim), Com.control? q C = some C' → q ∉ C.leafWires := by
  intro C
  induction C with
  | cskip => intro _ _; simp
  | embedU u =>
      intro C' h
      by_cases hm : q ∈ u.support
      · rw [Com.control?_embedU_of_mem q u hm] at h; exact absurd h (by simp)
      · simpa using hm
  | useq a b iha ihb =>
      intro C' h
      obtain ⟨a', b', ha, hb, _⟩ := Com.control?_useq_inv q h
      simp only [Com.leafWires_useq, List.mem_append, not_or]
      exact ⟨iha a' ha, ihb b' hb⟩
  | meas n a b _ _ => intro C' h; exact absurd h (by simp)

theorem measFree_src_of_control? {dim q : Nat} :
    ∀ (C C' : BaseCom dim), Com.control? q C = some C' → MeasFree C := by
  intro C
  induction C with
  | cskip => intro _ _; trivial
  | embedU u => intro _ _; trivial
  | useq a b iha ihb =>
      intro C' h
      obtain ⟨a', b', ha, hb, _⟩ := Com.control?_useq_inv q h
      exact ⟨iha a' ha, ihb b' hb⟩
  | meas n a b _ _ => intro C' h; exact absurd h (by simp)

theorem measFree_tgt_of_control? {dim q : Nat} :
    ∀ (C C' : BaseCom dim), Com.control? q C = some C' → MeasFree C' := by
  intro C
  induction C with
  | cskip => intro C' h; cases Option.some.inj h; trivial
  | embedU u =>
      intro C' h
      by_cases hm : q ∈ u.support
      · rw [Com.control?_embedU_of_mem q u hm] at h; exact absurd h (by simp)
      · rw [Com.control?_embedU_of_not_mem q u hm] at h
        cases Option.some.inj h; trivial
  | useq a b iha ihb =>
      intro C' h
      obtain ⟨a', b', ha, hb, rfl⟩ := Com.control?_useq_inv q h
      exact ⟨iha a' ha, ihb b' hb⟩
  | meas n a b _ _ => intro C' h; exact absurd h (by simp)

/-! # §3  ★★★★★ **THE LOAD-BEARING COMMUTATION** — a body fresh at `q` commutes with `pad_u q _`

This is `SQIRPort.pad_u_comm_uc_eval_of_fresh` lifted from a `BaseUCom` to a whole
measurement-free `BaseCom`, along `Com.leafWires`.  ⚠ It is exactly where `comMat cskip = 1`
(rather than `uc_eval SKIP`) pays: the `cskip` arm needs NO freshness at all. -/

theorem pad_u_comm_comMat {dim q : Nat} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (C : BaseCom dim), MeasFree C → q ∉ C.leafWires →
      pad_u dim q U * comMat C = comMat C * pad_u dim q U := by
  intro C
  induction C with
  | cskip => intro _ _; simp
  | embedU u =>
      intro _ hfr
      exact FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u
        ((not_mem_support_iff_is_fresh q u).mp (by simpa using hfr)) U
  | useq a b iha ihb =>
      intro hmf hfr
      obtain ⟨ha, hb⟩ := (measFree_useq_iff a b).mp hmf
      simp only [Com.leafWires_useq, List.mem_append, not_or] at hfr
      rw [comMat_useq, ← Matrix.mul_assoc, ihb hb hfr.2, Matrix.mul_assoc,
          iha ha hfr.1, ← Matrix.mul_assoc]
  | meas n a b _ _ => intro hmf; exact ((measFree_meas_iff n a b).mp hmf).elim

/-! ### §3.1 the projector algebra at one wire (the `P₀P₁ = 0`, `Pᵢ² = Pᵢ`, `P₀+P₁ = I` block) -/

theorem padq_p0_p0 (dim q : Nat) : pad_u dim q proj0 * pad_u dim q proj0 = pad_u dim q proj0 := by
  rw [pad_u_mul_pad_u dim q proj0 proj0, proj0_mul_proj0]

theorem padq_p1_p1 (dim q : Nat) : pad_u dim q proj1 * pad_u dim q proj1 = pad_u dim q proj1 := by
  rw [pad_u_mul_pad_u dim q proj1 proj1, proj1_mul_proj1]

theorem padq_p0_p1 (dim q : Nat) : pad_u dim q proj0 * pad_u dim q proj1 = 0 := by
  rw [pad_u_mul_pad_u dim q proj1 proj0, proj0_mul_proj1, pad_u_zero]

theorem padq_p1_p0 (dim q : Nat) : pad_u dim q proj1 * pad_u dim q proj0 = 0 := by
  rw [pad_u_mul_pad_u dim q proj0 proj1, proj1_mul_proj0, pad_u_zero]

theorem padq_p0_add_p1 {dim q : Nat} (hq : q < dim) :
    pad_u dim q proj0 + pad_u dim q proj1 = (1 : Square dim) := by
  rw [← pad_u_add, proj0_add_proj1_eq_id, pad_u_id hq]

/-! # §4  ★★★★★★ **THE MATRIX LIFT (G2-1)** — `(P₀+P₁B)(P₀+P₁A) = P₀+P₁(BA)`, LIFTED OVER `Com` -/

/-- **THE `useq` STEP, ISOLATED.**  This is the identity `ProgramRow.lean` §13c names as the
    missing half of (G2-1), on bare matrices, with its hypotheses explicit.

    ★ **FINDING — THE HYPOTHESIS IS ASYMMETRIC.**  §13c's sketch asks that *both* `A` and `B`
    commute with the projectors.  Only `B` does any work: `A` never has to move past a
    projector, because it already sits to the RIGHT of everything.  The two cross terms are
    `P₀·(P₁A) = (P₀P₁)A = 0` (pure projector algebra, `A` untouched) and `(P₁B)·P₀ = P₁(BP₀)`
    (needs `hB0`).  So the freshness demand is on the LATER half of a `useq` only — an `A`
    that touches the control wire is harmless *at this step* (it is not harmless overall: the
    compiler refuses it at the leaf, and `Framework.control_formula_fails_on_support_wire`
    shows why).  `hA0` was in the first draft of this lemma and is DELETED, not kept as decor. -/
theorem proj_decomp_mul {dim q : Nat} (A B : Square dim)
    (hB0 : pad_u dim q proj0 * B = B * pad_u dim q proj0)
    (hB1 : pad_u dim q proj1 * B = B * pad_u dim q proj1) :
    (pad_u dim q proj0 + pad_u dim q proj1 * B) * (pad_u dim q proj0 + pad_u dim q proj1 * A)
      = pad_u dim q proj0 + pad_u dim q proj1 * (B * A) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, padq_p0_p0]
  rw [show pad_u dim q proj0 * (pad_u dim q proj1 * A) = 0 from by
        rw [← Matrix.mul_assoc, padq_p0_p1, Matrix.zero_mul]]
  rw [show pad_u dim q proj1 * B * pad_u dim q proj0 = 0 from by
        rw [Matrix.mul_assoc, ← hB0, ← Matrix.mul_assoc, padq_p1_p0, Matrix.zero_mul]]
  rw [show pad_u dim q proj1 * B * (pad_u dim q proj1 * A)
          = pad_u dim q proj1 * (B * A) from by
        rw [Matrix.mul_assoc (pad_u dim q proj1) B (pad_u dim q proj1 * A),
            ← Matrix.mul_assoc B (pad_u dim q proj1) A, ← hB1,
            Matrix.mul_assoc (pad_u dim q proj1) B A,
            ← Matrix.mul_assoc (pad_u dim q proj1) (pad_u dim q proj1) (B * A),
            padq_p1_p1]]
  abel

/-- ★★★★★★ **(G2-1), THE MATRIX HALF.**  The compiled term's composite matrix IS the projector
    decomposition of the SOURCE's composite matrix.  Four arms mirroring `Com.control?`:
    `cskip` closes on `P₀ + P₁ = I`, `embedU` on the shipped LEAF adequacy
    (`SQIRPort.control_compile_adequate`), `useq` on `proj_decomp_mul` fed by §3, and `meas`
    is unreachable (the compiler returns `none`). -/
theorem comMat_control? {dim q : Nat} (hq : q < dim) :
    ∀ (C C' : BaseCom dim), Com.control? q C = some C' → Com.LeafWT C →
      comMat C' = pad_u dim q proj0 + pad_u dim q proj1 * comMat C := by
  intro C
  induction C with
  | cskip =>
      intro C' h _
      cases Option.some.inj h
      show (1 : Square dim) = _
      rw [comMat_cskip, Matrix.mul_one, padq_p0_add_p1 hq]
  | embedU u =>
      intro C' h hwt
      by_cases hm : q ∈ u.support
      · rw [Com.control?_embedU_of_mem q u hm] at h; exact absurd h (by simp)
      · rw [Com.control?_embedU_of_not_mem q u hm] at h
        cases Option.some.inj h
        exact FormalRV.SQIRPort.control_compile_adequate q u hq hm
          ((leafWT_embedU_iff u).mp hwt)
  | useq a b iha ihb =>
      intro C' h hwt
      obtain ⟨a', b', ha, hb, rfl⟩ := Com.control?_useq_inv q h
      obtain ⟨hwa, hwb⟩ := (leafWT_useq_iff a b).mp hwt
      -- ⚠ only the LATER half `b` needs the commutation; see `proj_decomp_mul`'s FINDING.
      have hmfb : MeasFree b := measFree_src_of_control? b b' hb
      have hfrb : q ∉ b.leafWires := not_mem_leafWires_of_control? b b' hb
      rw [comMat_useq, comMat_useq, iha a' ha hwa, ihb b' hb hwb]
      exact proj_decomp_mul (comMat a) (comMat b)
        (pad_u_comm_comMat proj0 b hmfb hfrb)
        (pad_u_comm_comMat proj1 b hmfb hfrb)
  | meas n a b _ _ => intro C' h; exact absurd h (by simp)

/-! # §5  ★★★★★★ **THE `ChannelDecomp` DELIVERABLE** -/

/-- ★★★★★★ **(G2-1).**  `Com.control? q C = some C'` ⇒ the compiled term's CHANNEL is
    conjugation by `M = |0⟩⟨0|_q ⊗ I + |1⟩⟨1|_q ⊗ (composite unitary of C)`.
    Hypotheses: `q < dim`, the compile, and `Com.LeafWT C`.  Freshness and
    measurement-freeness are DERIVED (§2). -/
theorem channelDecomp_control? {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (h : Com.control? q C = some C') (hwt : Com.LeafWT C) :
    ChannelDecomp C' (pad_u dim q proj0 + pad_u dim q proj1 * comMat C) := by
  have hM := comMat_control? hq C C' h hwt
  have hch := channelDecomp_comMat C' (measFree_tgt_of_control? C C' h)
  intro ρ
  rw [hch ρ, hM]

/-- The same statement spelled out (no `ChannelDecomp` abbreviation), for citing sites that
    want the raw equation. -/
theorem c_eval_control?_eq {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (h : Com.control? q C = some C') (hwt : Com.LeafWT C)
    (ρ : DensityMat dim) :
    c_eval C' ρ
      = (pad_u dim q proj0 + pad_u dim q proj1 * comMat C) * ρ
          * (pad_u dim q proj0 + pad_u dim q proj1 * comMat C)ᴴ :=
  channelDecomp_control? hq C C' h hwt ρ

/-! # §6  ★★★★★ **IT SUBSUMES `Relabels`** — §4 of `ControlLift.lean`, RE-DERIVED FROM THE MATRIX

Nothing downstream is lost by moving to the matrix statement: on a body that IS a basis
permutation, `channelDecomp_control?` re-proves `OuterRelabel dim C' (ctrlRelabel q g)`, which is
exactly the `hrel` slot of `WorkBandLinearity.shorWorkClean_wire_of_R2`. -/

/-- `Relabels` is a statement about `comMat` (the two definitions agree arm by arm). -/
theorem relabels_comMat {dim : Nat} :
    ∀ (C : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool)), Relabels C g →
      ∀ f, comMat C * f_to_vec dim f = f_to_vec dim (g f) := by
  intro C
  induction C with
  | cskip => intro g hg f; rw [comMat_cskip, Matrix.one_mul, (relabels_cskip_iff g).mp hg f]
  | embedU u => intro g hg f; exact (relabels_embedU_iff u g).mp hg f
  | useq a b iha ihb =>
      intro g hg f
      obtain ⟨g1, g2, h1, h2, hcomp⟩ := (relabels_useq_iff a b g).mp hg
      rw [comMat_useq, Matrix.mul_assoc, iha g1 h1 f, ihb g2 h2 (g1 f), hcomp f]
  | meas n a b _ _ => intro g hg; exact ((relabels_meas_iff n a b g).mp hg).elim

/-- **THE MATRIX ACTS BY `ctrlRelabel`.**  ⚠ the `q`-off branch is killed by
    `ControlLift.relabels_fixesWire`: `g f q = f q = false`, so `proj1` annihilates the body's
    output.  (That fact is itself a CONCLUSION of the compile, not a hypothesis.) -/
theorem matrix_acts_ctrlRelabel {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool))
    (h : Com.control? q C = some C') (hrel : Relabels C g) :
    ∀ f, (pad_u dim q proj0 + pad_u dim q proj1 * comMat C) * f_to_vec dim f
      = f_to_vec dim (ctrlRelabel q g f) := by
  intro f
  have hfix : ∀ x, g x q = x q := relabels_fixesWire hq C C' h g hrel
  rw [Matrix.add_mul, Matrix.mul_assoc, relabels_comMat C g hrel f,
      pad_u_proj0_on_f_to_vec dim q hq f,
      pad_u_proj1_on_f_to_vec dim q hq (g f), hfix f]
  simp only [ctrlRelabel]
  cases hf : f q with
  | false => simp
  | true => simp

/-- ★★★★★ **SUBSUMPTION.**  `ControlLift.outerRelabel_control?`'s conclusion, re-derived from
    the MATRIX theorem rather than from the `Relabels` induction.  Same hypotheses, same
    conclusion — so the matrix statement is at least as strong on the `Relabels` fragment. -/
theorem outerRelabel_control?_via_matrix {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool))
    (h : Com.control? q C = some C') (hwt : Com.LeafWT C) (hrel : Relabels C g) :
    OuterRelabel dim C' (ctrlRelabel q g) := by
  intro f f'
  rw [channelDecomp_control? hq C C' h hwt (f_to_vec dim f * (f_to_vec dim f')ᴴ),
      conj_outer_product₂ (pad_u dim q proj0 + pad_u dim q proj1 * comMat C)
        (f_to_vec dim f) (f_to_vec dim f'),
      matrix_acts_ctrlRelabel hq C C' g h hrel f,
      matrix_acts_ctrlRelabel hq C C' g h hrel f']

/-- ★ …and the `hfix` conjunct too, so this is LITERALLY `ControlLift.outerRelabel_control?`'s
    statement, reproved through the matrix.  (Nothing is lost by replacing the `Relabels`
    induction with §5; §7 shows something is GAINED.) -/
theorem outerRelabel_control?_full_via_matrix {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool))
    (h : Com.control? q C = some C') (hwt : Com.LeafWT C) (hrel : Relabels C g) :
    OuterRelabel dim C' (ctrlRelabel q g) ∧ (∀ f, ctrlRelabel q g f q = f q) := by
  refine ⟨outerRelabel_control?_via_matrix hq C C' g h hwt hrel, fun f => ?_⟩
  simp only [ctrlRelabel]
  cases hf : f q with
  | false => simp [hf]
  | true => simp only [if_true, relabels_fixesWire hq C C' h g hrel f, hf]

/-- …and the `Gate` feed still lands: every well-typed `Gate` tree whose wires avoid `q`. -/
theorem outerRelabel_control?_gate_via_matrix {dim q : Nat} (hq : q < dim) (G : Gate)
    (hwt : Gate.WellTyped dim G) (C' : BaseCom dim)
    (h : Com.control? q (FormalRV.QParamSpec.BasisRail.gateCom dim G) = some C') :
    OuterRelabel dim C' (ctrlRelabel q (Gate.applyNat G)) :=
  outerRelabel_control?_via_matrix hq _ C' (Gate.applyNat G) h
    (leafWT_gateCom G hwt) (relabels_gateCom G hwt)

/-! # §7  ★★★★★★ **THE TWO BODIES `Relabels` CANNOT REACH** — now with channels in closed form

`ControlLift.lean` §Z proves both are inside `Com.control?`'s domain and outside `Relabels`'.
Below they get their channels. -/

/-! ## §7a  `negI` — the controlled global `-I` IS a `Z` on the CONTROL wire -/

theorem uc_eval_Z0 : uc_eval (BaseUCom.Z 0 : BaseUCom 2) = pad_u 2 0 σz := by
  show pad_u 2 0 (rotation 0 0 Real.pi) = _
  rw [rotation_Z]

theorem uc_eval_X0 : uc_eval (BaseUCom.X 0 : BaseUCom 2) = pad_u 2 0 σx := by
  show pad_u 2 0 (rotation Real.pi 0 Real.pi) = _
  rw [rotation_X]

theorem σx_σz_σx_σz : σx * (σz * (σx * σz)) = -σi := by
  unfold σx σz σi
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- ★★★ **`negI` IS `-1` AS A MATRIX** (not merely `-|f⟩` on every basis state). -/
theorem uc_eval_negI_eq_neg_one : uc_eval negI = -(1 : Square 2) := by
  show uc_eval (BaseUCom.X 0 : BaseUCom 2)
      * (uc_eval (BaseUCom.Z 0 : BaseUCom 2)
        * (uc_eval (BaseUCom.X 0 : BaseUCom 2) * uc_eval (BaseUCom.Z 0 : BaseUCom 2))) = _
  rw [uc_eval_Z0, uc_eval_X0, pad_u_mul_pad_u, pad_u_mul_pad_u, pad_u_mul_pad_u,
      σx_σz_σx_σz, pad_u_neg, pad_u_id (by norm_num : (0:Nat) < 2)]

/-- The compiled `ctrl₁ negI` matrix IS `σz` on the CONTROL wire. -/
theorem cnegI_matrix :
    pad_u 2 1 proj0 + pad_u 2 1 proj1 * comMat (Com.embedU negI) = pad_u 2 1 σz := by
  rw [comMat_embedU, uc_eval_negI_eq_neg_one, Matrix.mul_neg, Matrix.mul_one, ← pad_u_neg,
      ← pad_u_add]
  congr 1
  unfold proj0 proj1 σz
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem negI_leafWT : Com.LeafWT (Com.embedU negI) := negI_wt

/-- ★★★★★★ **WITNESS 1 — A CHANNEL WHERE `Relabels` SAYS NOTHING.**
    `Com.control? 1` ACCEPTS `negI` (`ControlLift.negI_in_domain`) and NO relabel describes it
    (`ControlLift.negI_not_relabels_any`), yet the matrix lift identifies the compiled term's
    channel exactly: **controlling a global `-I` produces a `Z` on the control wire.** -/
theorem witness_negI_channel :
    ∀ ρ : DensityMat 2,
      c_eval (Com.embedU (control 1 negI)) ρ = pad_u 2 1 σz * ρ * (pad_u 2 1 σz)ᴴ := by
  intro ρ
  have h := c_eval_control?_eq (by norm_num : (1:Nat) < 2) (Com.embedU negI)
    (Com.embedU (control 1 negI)) negI_control? negI_leafWT ρ
  rw [h, cnegI_matrix]

/-! ### §7a.1  ANTI-VACUITY for witness 1 — the channel is NOT the identity channel -/

theorem σz_eq_p0_sub_p1 : σz = proj0 - proj1 := by
  unfold σz proj0 proj1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem padZ_on_f_to_vec {dim q : Nat} (hq : q < dim) (f : Nat → Bool) :
    pad_u dim q σz * f_to_vec dim f
      = if f q then -(f_to_vec dim f) else f_to_vec dim f := by
  rw [σz_eq_p0_sub_p1, pad_u_sub, Matrix.sub_mul,
      pad_u_proj0_on_f_to_vec dim q hq f, pad_u_proj1_on_f_to_vec dim q hq f]
  cases hf : f q with
  | false => simp
  | true => simp

private def wOn : Nat → Bool := fun k => decide (k = 1)
private def wOff : Nat → Bool := fun _ => false

private theorem wOn1 : wOn 1 = true := by simp [wOn]
private theorem wOff1 : wOff 1 = false := by simp [wOff]

/-- ⚠⚠ **ANTI-VACUITY.**  The identified channel is genuinely non-trivial: on the coherence
    `|wOn⟩⟨wOff|` (control set on the left, clear on the right) it produces the NEGATION, and
    that is a different matrix.  So `witness_negI_channel` is not the identity map in disguise —
    and this relative sign is precisely what `OuterRelabel` could not survive
    (`ControlLift.outerRelabel_is_NOT_enough`). -/
theorem witness_negI_nonvacuous :
    c_eval (Com.embedU (control 1 negI)) (f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ)
        = -(f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ)
      ∧ c_eval (Com.embedU (control 1 negI)) (f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ)
          ≠ f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ := by
  have hact : c_eval (Com.embedU (control 1 negI)) (f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ)
      = -(f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ) := by
    rw [witness_negI_channel,
        conj_outer_product₂ (pad_u 2 1 σz) (f_to_vec 2 wOn) (f_to_vec 2 wOff),
        padZ_on_f_to_vec (by norm_num : (1:Nat) < 2) wOn,
        padZ_on_f_to_vec (by norm_num : (1:Nat) < 2) wOff, wOn1, wOff1]
    simp
  refine ⟨hact, ?_⟩
  rw [hact]
  intro hbad
  have hvT : f_to_vec 2 wOn ⟨funbool_to_nat 2 wOn, funbool_to_nat_lt 2 wOn⟩ 0 = 1 := by
    rw [f_to_vec_apply]; simp
  have hvF : f_to_vec 2 wOff ⟨funbool_to_nat 2 wOff, funbool_to_nat_lt 2 wOff⟩ 0 = 1 := by
    rw [f_to_vec_apply]; simp
  have hprod : (f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ)
      ⟨funbool_to_nat 2 wOn, funbool_to_nat_lt 2 wOn⟩
      ⟨funbool_to_nat 2 wOff, funbool_to_nat_lt 2 wOff⟩ = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, hvT, hvF]
    simp
  have hentry := congrArg
    (fun M : Square 2 => M ⟨funbool_to_nat 2 wOn, funbool_to_nat_lt 2 wOn⟩
      ⟨funbool_to_nat 2 wOff, funbool_to_nat_lt 2 wOff⟩) hbad
  simp only [Matrix.neg_apply, hprod] at hentry
  norm_num at hentry

/-! ## §7b  A HADAMARD BODY — the compiled term IS the textbook controlled-Hadamard -/

theorem uc_eval_H0 : uc_eval (BaseUCom.H 0 : BaseUCom 2) = pad_u 2 0 hMatrix := by
  show pad_u 2 0 (rotation (Real.pi / 2) 0 Real.pi) = _
  rw [rotation_H]

theorem h_leafWT : Com.LeafWT (Com.embedU (BaseUCom.H 0 : BaseUCom 2)) :=
  UCom.WellTyped.app1 (by norm_num)

/-- The compiled matrix is `pad_ctrl 2 1 0 hMatrix` — the standard CH gate. -/
theorem cH_matrix :
    pad_u 2 1 proj0 + pad_u 2 1 proj1 * comMat (Com.embedU (BaseUCom.H 0 : BaseUCom 2))
      = pad_ctrl 2 1 0 hMatrix := by
  rw [comMat_embedU, uc_eval_H0]
  rfl

/-- ★★★★★★ **WITNESS 2 — A NON-PERMUTATION BODY.**  A Hadamard leaf is in `Com.control?`'s
    domain (`ControlLift.h_in_domain`) and is not a basis permutation at all, so `Relabels`
    cannot speak about it (`h_not_relabels_any` below).  The matrix lift identifies the compiled
    channel as conjugation by the textbook controlled-Hadamard. -/
theorem witness_H_channel :
    ∀ ρ : DensityMat 2,
      c_eval (Com.embedU (control 1 (BaseUCom.H 0))) ρ
        = pad_ctrl 2 1 0 hMatrix * ρ * (pad_ctrl 2 1 0 hMatrix)ᴴ := by
  intro ρ
  have h := c_eval_control?_eq (by norm_num : (1:Nat) < 2)
    (Com.embedU (BaseUCom.H 0 : BaseUCom 2))
    (Com.embedU (control 1 (BaseUCom.H 0))) h_in_domain h_leafWT ρ
  rw [h, cH_matrix]

/-! ### §7b.1  `Relabels` provably cannot reach the Hadamard body -/

private def hF : Nat → Bool := fun _ => false

/-- **A BASIS VECTOR IS NOT A NON-TRIVIAL TWO-TERM SUPERPOSITION.**  If
    `c•|a⟩ + d•|b⟩ = |e⟩` with `a`, `b` DIFFERENT basis labels, one of the coefficients is `0`.
    (Entry at `a`'s index gives `c = 0 ∨ c = 1`; if `c = 1` then `e = a`, so `e ≠ b` and the
    entry at `b`'s index gives `d = 0`.)  Reusable; the Hadamard is one instance. -/
theorem two_term_not_basis {dim : Nat} (c d : ℂ) (fa fb fe : Nat → Bool)
    (hne : funbool_to_nat dim fa ≠ funbool_to_nat dim fb)
    (h : c • f_to_vec dim fa + d • f_to_vec dim fb = f_to_vec dim fe) :
    c = 0 ∨ d = 0 := by
  set ia : Fin (2 ^ dim) := ⟨funbool_to_nat dim fa, funbool_to_nat_lt dim fa⟩ with hiaDef
  set ib : Fin (2 ^ dim) := ⟨funbool_to_nat dim fb, funbool_to_nat_lt dim fb⟩ with hibDef
  have hia : (ia : Fin (2 ^ dim)).val = funbool_to_nat dim fa := rfl
  have hib : (ib : Fin (2 ^ dim)).val = funbool_to_nat dim fb := rfl
  have ea := congrArg (fun M : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ => M ia 0) h
  have eb := congrArg (fun M : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ => M ib 0) h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ea eb
  rw [f_to_vec_apply_eq dim fa ia 0 hia,
      f_to_vec_apply_ne dim fb ia 0 (by rw [hia]; exact hne),
      f_to_vec_apply, mul_one, mul_zero, add_zero] at ea
  rw [f_to_vec_apply_ne dim fa ib 0 (by rw [hib]; exact Ne.symm hne),
      f_to_vec_apply_eq dim fb ib 0 hib,
      f_to_vec_apply, mul_zero, mul_one, zero_add] at eb
  by_cases hA : (ia : Fin (2 ^ dim)).val = funbool_to_nat dim fe
  · -- `c = 1`, so `fe` carries `fa`'s label, hence NOT `fb`'s, hence `d = 0`
    refine Or.inr ?_
    have hAfa : funbool_to_nat dim fa = funbool_to_nat dim fe := by rw [← hia]; exact hA
    have hB : (ib : Fin (2 ^ dim)).val ≠ funbool_to_nat dim fe := by
      rw [hib]; intro hb; exact hne (hAfa.trans hb.symm)
    rw [if_neg hB] at eb
    exact eb
  · refine Or.inl ?_
    rw [if_neg hA] at ea
    exact ea

/-- ★ the analogue of `ControlLift.negI_not_relabels_any` for a HADAMARD leaf: no relabel
    whatsoever describes it, because `H|00⟩` is a genuine superposition — `√2/2` at BOTH the
    label `00` and the label `10`, while a `f_to_vec` is `1` at one label and `0` elsewhere. -/
theorem h_not_relabels_any :
    ∀ g : (Nat → Bool) → (Nat → Bool), ¬ Relabels (Com.embedU (BaseUCom.H 0 : BaseUCom 2)) g := by
  intro g hrel
  have hact := (relabels_embedU_iff (BaseUCom.H 0 : BaseUCom 2) g).mp hrel hF
  rw [uc_eval_H0, f_to_vec_H_proved 2 0 (by norm_num) hF] at hact
  have hf0 : hF 0 = false := rfl
  have hfalse : update hF 0 false = hF := by
    funext k; by_cases hk : k = 0 <;> simp [hF, update, hk]
  rw [hfalse, hf0] at hact
  have hne : funbool_to_nat 2 hF ≠ funbool_to_nat 2 (update hF 0 true) := by
    simp [hF, update]
  have hs2 : ((Real.sqrt 2 : ℂ) / 2) ≠ 0 := by
    refine div_ne_zero ?_ (by norm_num)
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  rcases two_term_not_basis _ _ hF (update hF 0 true) (g hF) hne hact with hc | hd
  · exact hs2 hc
  · simp at hd

/-- ⚠⚠ **ANTI-VACUITY for witness 2**, in ONE statement: the Hadamard body is in the compiler's
    domain, `Relabels` says nothing about it at ANY relabel, and the compiled channel is
    nevertheless pinned in closed form. -/
theorem witness_H_nonvacuous :
    Com.control? 1 (Com.embedU (BaseUCom.H 0 : BaseUCom 2))
        = some (Com.embedU (control 1 (BaseUCom.H 0)))
      ∧ (∀ g, ¬ Relabels (Com.embedU (BaseUCom.H 0 : BaseUCom 2)) g)
      ∧ (∀ ρ : DensityMat 2, c_eval (Com.embedU (control 1 (BaseUCom.H 0))) ρ
            = pad_ctrl 2 1 0 hMatrix * ρ * (pad_ctrl 2 1 0 hMatrix)ᴴ) :=
  ⟨h_in_domain, h_not_relabels_any, witness_H_channel⟩

/-- ⚠⚠ **ANTI-VACUITY for witness 1**, in the same shape. -/
theorem witness_negI_nonvacuous_bundle :
    Com.control? 1 (Com.embedU negI) = some (Com.embedU (control 1 negI))
      ∧ (∀ g, ¬ Relabels (Com.embedU negI) g)
      ∧ (∀ ρ : DensityMat 2, c_eval (Com.embedU (control 1 negI)) ρ
            = pad_u 2 1 σz * ρ * (pad_u 2 1 σz)ᴴ)
      ∧ c_eval (Com.embedU (control 1 negI)) (f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ)
          ≠ f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ :=
  ⟨negI_control?, negI_not_relabels_any, witness_negI_channel, witness_negI_nonvacuous.2⟩

/-! # §8  SATISFIABILITY OF THE GENERAL THEOREM ON A `useq` — the arm (G2-1) is ABOUT

⚠ Both §7 witnesses are single `embedU` leaves, so on their own they exercise only
`control_compile_adequate`.  The `useq` arm — the actual missing step — needs a COMPOSITE body,
and it must be one `Relabels` cannot reach or the exercise is circular.  `negI ⨾ H 0` is both. -/

/-- The composite body: a global phase THEN a Hadamard, both at wire 0, control at wire 1. -/
noncomputable def mixBody : BaseCom 2 :=
  Com.useq (Com.embedU negI) (Com.embedU (BaseUCom.H 0))

theorem mixBody_leafWT : Com.LeafWT mixBody := ⟨negI_wt, h_leafWT⟩

theorem mixBody_control? :
    Com.control? 1 mixBody
      = some (Com.useq (Com.embedU (control 1 negI)) (Com.embedU (control 1 (BaseUCom.H 0)))) :=
  Com.control?_useq 1 negI_control? h_in_domain

theorem comMat_mixBody : comMat mixBody = pad_u 2 0 hMatrix * -(1 : Square 2) := by
  rw [show mixBody = Com.useq (Com.embedU negI) (Com.embedU (BaseUCom.H 0)) from rfl,
      comMat_useq, comMat_embedU, comMat_embedU, uc_eval_negI_eq_neg_one, uc_eval_H0]

/-- ★★★★★ **THE `useq` ARM FIRES.**  A two-leaf body, neither leaf reachable by `Relabels`,
    compiled through the `useq` arm, gets its channel from the matrix lift. -/
theorem witness_mixBody_channel :
    ∀ ρ : DensityMat 2,
      c_eval (Com.useq (Com.embedU (control 1 negI)) (Com.embedU (control 1 (BaseUCom.H 0)))) ρ
        = (pad_u 2 1 proj0 + pad_u 2 1 proj1 * (pad_u 2 0 hMatrix * -(1 : Square 2))) * ρ
          * (pad_u 2 1 proj0 + pad_u 2 1 proj1 * (pad_u 2 0 hMatrix * -(1 : Square 2)))ᴴ := by
  intro ρ
  have h := c_eval_control?_eq (by norm_num : (1:Nat) < 2) mixBody _
    mixBody_control? mixBody_leafWT ρ
  rw [h, comMat_mixBody]

/-- ⚠⚠ **ANTI-VACUITY for §8** — the composite body is in the compiler's domain and is
    UNREACHABLE by `Relabels` (its FIRST leaf already is: `Relabels` on a `useq` demands a
    relabel for each half, and `negI` has none). -/
theorem mixBody_not_relabels_any : ∀ g, ¬ Relabels mixBody g := by
  intro g hg
  obtain ⟨g1, _, h1, _, _⟩ :=
    (relabels_useq_iff (Com.embedU negI) (Com.embedU (BaseUCom.H 0)) g).mp hg
  exact negI_not_relabels_any g1 h1

/-! # §9  ⚠⚠ THE WITNESS ON A **LOWERING OUTPUT**, NOT A HAND-BUILT LOOKALIKE

§7/§8's bodies are hand-written `BaseCom`s.  This one is not: `gateCom 3 (Gate.CX 0 1)` is the
corpus's own `Gate → BaseCom` lowering, and `ControlLift.cx_control?` shows the compiler turns it
into the SHIPPED 15-gate `CCX 2 0 1` tree.  The matrix lift then identifies that tree's channel. -/

theorem comMat_gateCom_CX :
    comMat (FormalRV.QParamSpec.BasisRail.gateCom 3 (Gate.CX 0 1))
      = uc_eval (BaseUCom.CNOT 0 1 : BaseUCom 3) := rfl

/-- ★★★★★ **THE 15-GATE `CCX` TREE'S CHANNEL, FROM THE LOWERING.**  `Com.control? 2` applied to
    the LOWERED `Gate.CX 0 1` yields `CCX 2 0 1`, and its channel is conjugation by the projector
    decomposition of `CNOT 0 1` at wire 2. -/
theorem witness_gateCom_cCNOT_channel :
    ∀ ρ : DensityMat 3,
      c_eval (Com.embedU (BaseUCom.CCX 2 0 1)) ρ
        = (pad_u 3 2 proj0 + pad_u 3 2 proj1 * uc_eval (BaseUCom.CNOT 0 1 : BaseUCom 3)) * ρ
          * (pad_u 3 2 proj0 + pad_u 3 2 proj1 * uc_eval (BaseUCom.CNOT 0 1 : BaseUCom 3))ᴴ := by
  intro ρ
  have h := c_eval_control?_eq (by norm_num : (2:Nat) < 3)
    (FormalRV.QParamSpec.BasisRail.gateCom 3 (Gate.CX 0 1))
    (Com.embedU (BaseUCom.CCX 2 0 1)) cx_control? (leafWT_gateCom (Gate.CX 0 1) cx_wt) ρ
  rw [h, comMat_gateCom_CX]

end FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift

namespace FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
-- §1 the composite matrix and the channel on the measurement-free fragment
#print axioms comMat_cskip
#print axioms comMat_embedU
#print axioms comMat_useq
#print axioms channelDecomp_comMat
-- §2 every side condition is a CONCLUSION
#print axioms not_mem_leafWires_of_control?
#print axioms measFree_src_of_control?
#print axioms measFree_tgt_of_control?
-- §3 the load-bearing commutation + the projector algebra
#print axioms pad_u_comm_comMat
#print axioms padq_p0_add_p1
-- §4 THE MATRIX LIFT
#print axioms proj_decomp_mul
#print axioms comMat_control?
-- §5 THE DELIVERABLE
#print axioms channelDecomp_control?
#print axioms c_eval_control?_eq
-- §6 subsumption of Relabels
#print axioms relabels_comMat
#print axioms matrix_acts_ctrlRelabel
#print axioms outerRelabel_control?_via_matrix
#print axioms outerRelabel_control?_full_via_matrix
#print axioms outerRelabel_control?_gate_via_matrix
-- §7 the two witnesses Relabels cannot reach
#print axioms uc_eval_negI_eq_neg_one
#print axioms cnegI_matrix
#print axioms witness_negI_channel
#print axioms witness_negI_nonvacuous
#print axioms witness_negI_nonvacuous_bundle
#print axioms cH_matrix
#print axioms witness_H_channel
#print axioms h_not_relabels_any
#print axioms witness_H_nonvacuous
-- §8 the useq arm fires on a body Relabels cannot reach
#print axioms witness_mixBody_channel
#print axioms mixBody_not_relabels_any
-- §9 the witness on a LOWERING output
#print axioms comMat_gateCom_CX
#print axioms witness_gateCom_cCNOT_channel
-- remaining public lemmas of this file
#print axioms measFree_useq_iff
#print axioms measFree_meas_iff
#print axioms padq_p0_p0
#print axioms padq_p1_p1
#print axioms padq_p0_p1
#print axioms padq_p1_p0
#print axioms uc_eval_Z0
#print axioms uc_eval_X0
#print axioms σx_σz_σx_σz
#print axioms negI_leafWT
#print axioms σz_eq_p0_sub_p1
#print axioms padZ_on_f_to_vec
#print axioms uc_eval_H0
#print axioms h_leafWT
#print axioms two_term_not_basis
#print axioms mixBody_leafWT
#print axioms mixBody_control?
#print axioms comMat_mixBody
end FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
