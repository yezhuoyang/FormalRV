import FormalRV.QPE.ControlCompileAdequacy
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge

/-!
# The channel of `Com.control?` on its well-typed domain

The whole-program adequacy of the control compiler `Com.control?` (`Core/ControlCompile`), from the
leaf adequacy `SQIRPort.control_compile_adequate`. `comMat` is the composite unitary matrix of a
measurement-free `BaseCom`; the matrix lift `(P₀ + P₁·B) · (P₀ + P₁·A) = P₀ + P₁·(B·A)`
(`proj_decomp_mul`, lifted over `Com` as `comMat_control?`) gives the `ChannelDecomp`
`channelDecomp_control?`: if `Com.control? q C = some C'` then `c_eval C' ρ = M ρ Mᴴ` for every `ρ`,
with `M = pad_u dim q proj0 + pad_u dim q proj1 * comMat C`. `c_eval_control?_eq` states the channel
directly. The P2b contract (`Descent/Passes/P2bContract`) and Textbook's `ControlMatrixLift` use it.

## Why `comMat` and not `comUnitary`

`SignedCircBridge.comUnitary` maps `Com.cskip` to `BaseUCom.SKIP = ID 0`, a gate at wire 0, so its
`support` contains `0` and the freshness hypothesis `pad_u_comm_uc_eval_of_fresh` consumes would be
unsatisfiable at `q = 0` over any `cskip`-carrying body, that is over every unrolled loop.
`comMat Com.cskip = 1` has no wire at all, so the commutation goes through on the compiler's actual
domain.

## What is derived and what is assumed

`Com.control? q C = some C'` forces `q ∉ u.support` at every `embedU` leaf and forbids `meas` everywhere, so
`q ∉ C.leafWires`, `MeasFree C` and `MeasFree C'` are conclusions (§2). The theorem's hypotheses are
`q < dim`, the compile itself, and `Com.LeafWT C`, which `control_compile_adequate` needs at the leaves
(`leafWT_useq_iff`, `leafWT_embedU_iff` unfold it). `Com.LeafWT C` is not implied by the compile: at
`dim = 2`, `q = 0`, `C = Com.embedU (BaseUCom.X 5)` the compile succeeds while `UCom.WellTyped 2 (X 5)` is
false. It is a syntactic wire-bound check and must be quoted with the theorem.
-/

namespace FormalRV.SQIRPort.ControlChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open Matrix

/-! # §0  The leaf well-typedness of a `Com`, unfolded -/

theorem leafWT_useq_iff {dim : Nat} (a b : BaseCom dim) :
    Com.LeafWT (Com.useq a b) ↔ (Com.LeafWT a ∧ Com.LeafWT b) := Iff.rfl

theorem leafWT_embedU_iff {dim : Nat} (u : BaseUCom dim) :
    Com.LeafWT (Com.embedU u) ↔ UCom.WellTyped dim u := Iff.rfl

/-! # §1  The composite matrix, the measurement-free fragment, and `ChannelDecomp` -/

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

/-! # §2  Every side condition is a conclusion of the compile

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

/-! # §3  **THE LOAD-BEARING COMMUTATION** — a body fresh at `q` commutes with `pad_u q _`

This is `SQIRPort.pad_u_comm_uc_eval_of_fresh` lifted from a `BaseUCom` to a whole
measurement-free `BaseCom`, along `Com.leafWires`.  It is exactly where `comMat cskip = 1`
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

/-! # §4  The matrix lift (G2-1) — `(P₀+P₁B)(P₀+P₁A) = P₀+P₁(BA)`, lifted over `Com` -/

/-- **THE `useq` STEP, ISOLATED.**  This is the identity `ProgramRow.lean` §13c names as the
    missing half of (G2-1), on bare matrices, with its hypotheses explicit.

    **FINDING — THE HYPOTHESIS IS ASYMMETRIC.**  §13c's sketch asks that *both* `A` and `B`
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

/-- **(G2-1), THE MATRIX HALF.**  The compiled term's composite matrix IS the projector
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
      -- only the LATER half `b` needs the commutation; see `proj_decomp_mul`'s FINDING.
      have hmfb : MeasFree b := measFree_src_of_control? b b' hb
      have hfrb : q ∉ b.leafWires := not_mem_leafWires_of_control? b b' hb
      rw [comMat_useq, comMat_useq, iha a' ha hwa, ihb b' hb hwb]
      exact proj_decomp_mul (comMat a) (comMat b)
        (pad_u_comm_comMat proj0 b hmfb hfrb)
        (pad_u_comm_comMat proj1 b hmfb hfrb)
  | meas n a b _ _ => intro C' h; exact absurd h (by simp)

/-! # §5  The `ChannelDecomp` deliverable -/

/-- **(G2-1).**  `Com.control? q C = some C'` ⇒ the compiled term's CHANNEL is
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

#print axioms leafWT_useq_iff
#print axioms leafWT_embedU_iff
#print axioms comMat_cskip
#print axioms comMat_embedU
#print axioms comMat_useq
#print axioms channelDecomp_comMat
#print axioms not_mem_leafWires_of_control?
#print axioms measFree_src_of_control?
#print axioms measFree_tgt_of_control?
#print axioms pad_u_comm_comMat
#print axioms padq_p0_add_p1
#print axioms proj_decomp_mul
#print axioms comMat_control?
#print axioms channelDecomp_control?
#print axioms c_eval_control?_eq
#print axioms measFree_useq_iff
#print axioms measFree_meas_iff
#print axioms padq_p0_p0
#print axioms padq_p1_p1
#print axioms padq_p0_p1
#print axioms padq_p1_p0

end FormalRV.SQIRPort.ControlChannel
