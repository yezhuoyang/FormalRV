import FormalRV.Audit.Textbook.Semantic.Composition.ControlLift
import FormalRV.QPE.ControlCompileChannel
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge

/-!
# The channel of `Com.control?`, against `Relabels` and on witnesses

The channel of the control compiler, `channelDecomp_control?` and `c_eval_control?_eq` with the
composite matrix `comMat`, is proved in `QPE/ControlCompileChannel` (namespace
`FormalRV.SQIRPort.ControlChannel`): if `Com.control? q C = some C'` then `c_eval C' ρ = M ρ Mᴴ`
with `M = pad_u dim q proj0 + pad_u dim q proj1 * comMat C`, for `q < dim` and `Com.LeafWT C`. This
module relates it to `ControlLift`'s `Relabels` and evaluates it on the bodies `Relabels` cannot
reach.

## Relation to `Relabels` (§6, §7)

`ControlLift` §Z shows `Relabels` is strictly narrower than `Com.control?`'s domain
(`negI_not_relabels_any`; `h_in_domain`, a Hadamard leaf is not a basis permutation). §6 re-derives
`OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem q g)` from the matrix theorem
(`outerRelabel_control?_via_matrix` and its variants), and §7 gives the channels of bodies
`Relabels` cannot reach: `witness_negI_channel` (`c_eval (ctrl₁ negI) ρ = Z₁ ρ Z₁`, the controlled
global `-I` is a `Z` on the control wire), `witness_H_channel` (the compiled term is the textbook
controlled-Hadamard `pad_ctrl 2 1 0 hMatrix`), `witness_mixBody_channel` and
`witness_gateCom_cCNOT_channel`, with anti-vacuity checks (`witness_negI_nonvacuous`,
`h_not_relabels_any`, `witness_H_nonvacuous`, `mixBody_not_relabels_any`).
-/

namespace FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom
open FormalRV.Arithmetic
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.SQIRPort.ControlChannel
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (OuterRelabel)
open Matrix

/-! # §6  It subsumes `Relabels` — §4 of `ControlLift.lean`, re-derived from the matrix

Nothing downstream is lost by moving to the matrix statement: on a body that is a basis
permutation, `channelDecomp_control?` re-proves
`OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem q g)`, which is exactly the `hrel`
slot of `WorkBandLinearity.shorWorkClean_wire_of_R2`. -/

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

/-- **The matrix acts by `Shor.ProgramAdapters.CircPairRail.cifSem`.**  the `q`-off branch is killed
    by `ControlLift.relabels_fixesWire`: `g f q = f q = false`, so `proj1` annihilates the body's
    output.  (That fact is itself a conclusion of the compile, not a hypothesis.) -/
theorem matrix_acts_ctrlRelabel {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool))
    (h : Com.control? q C = some C') (hrel : Relabels C g) :
    ∀ f, (pad_u dim q proj0 + pad_u dim q proj1 * comMat C) * f_to_vec dim f
      = f_to_vec dim (Shor.ProgramAdapters.CircPairRail.cifSem q g f) := by
  intro f
  have hfix : ∀ x, g x q = x q := relabels_fixesWire hq C C' h g hrel
  rw [Matrix.add_mul, Matrix.mul_assoc, relabels_comMat C g hrel f,
      pad_u_proj0_on_f_to_vec dim q hq f,
      pad_u_proj1_on_f_to_vec dim q hq (g f), hfix f]
  simp only [Shor.ProgramAdapters.CircPairRail.cifSem]
  cases hf : f q with
  | false => simp
  | true => simp

/-- **Subsumption.**  `ControlLift.outerRelabel_control?`'s conclusion, re-derived from
    the matrix theorem rather than from the `Relabels` induction.  Same hypotheses, same
    conclusion — so the matrix statement is at least as strong on the `Relabels` fragment. -/
theorem outerRelabel_control?_via_matrix {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool))
    (h : Com.control? q C = some C') (hwt : Com.LeafWT C) (hrel : Relabels C g) :
    OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem q g) := by
  intro f f'
  rw [channelDecomp_control? hq C C' h hwt (f_to_vec dim f * (f_to_vec dim f')ᴴ),
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product₂
      (pad_u dim q proj0 + pad_u dim q proj1 * comMat C) (f_to_vec dim f) (f_to_vec dim f'),
      matrix_acts_ctrlRelabel hq C C' g h hrel f,
      matrix_acts_ctrlRelabel hq C C' g h hrel f']

/-- …and the `hfix` conjunct too, so this is literally `ControlLift.outerRelabel_control?`'s
    statement, reproved through the matrix.  (Nothing is lost by replacing the `Relabels`
    induction with §5; §7 shows something is gained.) -/
theorem outerRelabel_control?_full_via_matrix {dim q : Nat} (hq : q < dim)
    (C C' : BaseCom dim) (g : (Nat → Bool) → (Nat → Bool))
    (h : Com.control? q C = some C') (hwt : Com.LeafWT C) (hrel : Relabels C g) :
    OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem q g) ∧
    (∀ f, Shor.ProgramAdapters.CircPairRail.cifSem q g f q = f q) := by
  refine ⟨outerRelabel_control?_via_matrix hq C C' g h hwt hrel, fun f => ?_⟩
  simp only [Shor.ProgramAdapters.CircPairRail.cifSem]
  cases hf : f q with
  | false => simp [hf]
  | true => simp only [ite_true, relabels_fixesWire hq C C' h g hrel f, hf]

/-- …and the `Gate` feed still lands: every well-typed `Gate` tree whose wires avoid `q`. -/
theorem outerRelabel_control?_gate_via_matrix {dim q : Nat} (hq : q < dim) (G : Gate)
    (hwt : Gate.WellTyped dim G) (C' : BaseCom dim)
    (h : Com.control? q (FormalRV.QParamSpec.BasisRail.gateCom dim G) = some C') :
    OuterRelabel dim C' (Shor.ProgramAdapters.CircPairRail.cifSem q (Gate.applyNat G)) :=
  outerRelabel_control?_via_matrix hq _ C' (Gate.applyNat G) h
    (leafWT_gateCom G hwt) (relabels_gateCom G hwt)

/-! # §7  The two bodies `Relabels` cannot reach — now with channels in closed form

`ControlLift.lean` §Z proves both are inside `Com.control?`'s domain and outside `Relabels`'.
Below they get their channels. -/

/-! ## §7a  `negI` — the controlled global `-I` is a `Z` on the control wire -/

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

/-- **`negI` is `-1` as a matrix** (not merely `-|f⟩` on every basis state). -/
theorem uc_eval_negI_eq_neg_one : uc_eval negI = -(1 : Square 2) := by
  show uc_eval (BaseUCom.X 0 : BaseUCom 2)
      * (uc_eval (BaseUCom.Z 0 : BaseUCom 2)
        * (uc_eval (BaseUCom.X 0 : BaseUCom 2) * uc_eval (BaseUCom.Z 0 : BaseUCom 2))) = _
  rw [uc_eval_Z0, uc_eval_X0, pad_u_mul_pad_u, pad_u_mul_pad_u, pad_u_mul_pad_u,
      σx_σz_σx_σz, pad_u_neg, pad_u_id (by norm_num : (0:Nat) < 2)]

/-- The compiled `ctrl₁ negI` matrix is `σz` on the control wire. -/
theorem cnegI_matrix :
    pad_u 2 1 proj0 + pad_u 2 1 proj1 * comMat (Com.embedU negI) = pad_u 2 1 σz := by
  rw [comMat_embedU, uc_eval_negI_eq_neg_one, Matrix.mul_neg, Matrix.mul_one, ← pad_u_neg,
      ← pad_u_add]
  congr 1
  unfold proj0 proj1 σz
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem negI_leafWT : Com.LeafWT (Com.embedU negI) := negI_wt

/-- **Witness 1 — A channel where `Relabels` says nothing.**
    `Com.control? 1` accepts `negI` (`ControlLift.negI_in_domain`) and no relabel describes it
    (`ControlLift.negI_not_relabels_any`), yet the matrix lift identifies the compiled term's
    channel exactly: **controlling a global `-I` produces a `Z` on the control wire.** -/
theorem witness_negI_channel :
    ∀ ρ : DensityMat 2,
      c_eval (Com.embedU (control 1 negI)) ρ = pad_u 2 1 σz * ρ * (pad_u 2 1 σz)ᴴ := by
  intro ρ
  have h := c_eval_control?_eq (by norm_num : (1:Nat) < 2) (Com.embedU negI)
    (Com.embedU (control 1 negI)) negI_control? negI_leafWT ρ
  rw [h, cnegI_matrix]

/-! ### §7a.1  Anti-vacuity for witness 1 — the channel is not the identity channel -/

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

/-- **Anti-vacuity.**  The identified channel is genuinely non-trivial: on the coherence
    `|wOn⟩⟨wOff|` (control set on the left, clear on the right) it produces the negation, and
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
        FormalRV.Shor.MeasuredANDUncompute.conj_outer_product₂ (pad_u 2 1 σz) (f_to_vec 2 wOn)
        (f_to_vec 2 wOff), padZ_on_f_to_vec (by norm_num : (1:Nat) < 2) wOn,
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

/-! ## §7b  A Hadamard body — the compiled term is the textbook controlled-Hadamard -/

theorem h_leafWT : Com.LeafWT (Com.embedU (BaseUCom.H 0 : BaseUCom 2)) :=
  UCom.WellTyped.app1 (by norm_num)

/-- The compiled matrix is `pad_ctrl 2 1 0 hMatrix` — the standard CH gate. -/
theorem cH_matrix :
    pad_u 2 1 proj0 + pad_u 2 1 proj1 * comMat (Com.embedU (BaseUCom.H 0 : BaseUCom 2))
      = pad_ctrl 2 1 0 hMatrix := by
  rw [comMat_embedU, SQIRPort.uc_eval_H_zero_two_eq_pad_u]
  rfl

/-- **Witness 2 — A non-permutation body.**  A Hadamard leaf is in `Com.control?`'s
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

/-- **A basis vector is not a non-trivial two-term superposition.**  If
    `c•|a⟩ + d•|b⟩ = |e⟩` with `a`, `b` different basis labels, one of the coefficients is `0`.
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
  · -- `c = 1`, so `fe` carries `fa`'s label, hence not `fb`'s, hence `d = 0`
    refine Or.inr ?_
    have hAfa : funbool_to_nat dim fa = funbool_to_nat dim fe := by rw [← hia]; exact hA
    have hB : (ib : Fin (2 ^ dim)).val ≠ funbool_to_nat dim fe := by
      rw [hib]; intro hb; exact hne (hAfa.trans hb.symm)
    rw [ite_eq_right hB] at eb
    exact eb
  · refine Or.inl ?_
    rw [ite_eq_right hA] at ea
    exact ea

/-- the analogue of `ControlLift.negI_not_relabels_any` for a Hadamard leaf: no relabel
    whatsoever describes it, because `H|00⟩` is a genuine superposition — `√2/2` at both the
    label `00` and the label `10`, while a `f_to_vec` is `1` at one label and `0` elsewhere. -/
theorem h_not_relabels_any :
    ∀ g : (Nat → Bool) → (Nat → Bool), ¬ Relabels (Com.embedU (BaseUCom.H 0 : BaseUCom 2)) g := by
  intro g hrel
  have hact := (relabels_embedU_iff (BaseUCom.H 0 : BaseUCom 2) g).mp hrel hF
  rw [SQIRPort.uc_eval_H_zero_two_eq_pad_u, f_to_vec_H_proved 2 0 (by norm_num) hF] at hact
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

/-- **Anti-vacuity for witness 2**, in one statement: the Hadamard body is in the compiler's
    domain, `Relabels` says nothing about it at any relabel, and the compiled channel is
    nevertheless pinned in closed form. -/
theorem witness_H_nonvacuous :
    Com.control? 1 (Com.embedU (BaseUCom.H 0 : BaseUCom 2))
        = some (Com.embedU (control 1 (BaseUCom.H 0)))
      ∧ (∀ g, ¬ Relabels (Com.embedU (BaseUCom.H 0 : BaseUCom 2)) g)
      ∧ (∀ ρ : DensityMat 2, c_eval (Com.embedU (control 1 (BaseUCom.H 0))) ρ
            = pad_ctrl 2 1 0 hMatrix * ρ * (pad_ctrl 2 1 0 hMatrix)ᴴ) :=
  ⟨h_in_domain, h_not_relabels_any, witness_H_channel⟩

/-- **Anti-vacuity for witness 1**, in the same shape. -/
theorem witness_negI_nonvacuous_bundle :
    Com.control? 1 (Com.embedU negI) = some (Com.embedU (control 1 negI))
      ∧ (∀ g, ¬ Relabels (Com.embedU negI) g)
      ∧ (∀ ρ : DensityMat 2, c_eval (Com.embedU (control 1 negI)) ρ
            = pad_u 2 1 σz * ρ * (pad_u 2 1 σz)ᴴ)
      ∧ c_eval (Com.embedU (control 1 negI)) (f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ)
          ≠ f_to_vec 2 wOn * (f_to_vec 2 wOff)ᴴ :=
  ⟨negI_control?, negI_not_relabels_any, witness_negI_channel, witness_negI_nonvacuous.2⟩

/-! # §8  Satisfiability of the general theorem on a `useq` — the arm (G2-1) is about

Both §7 witnesses are single `embedU` leaves, so on their own they exercise only
`control_compile_adequate`.  The `useq` arm — the actual missing step — needs a composite body,
and it must be one `Relabels` cannot reach or the exercise is circular.  `negI ⨾ H 0` is both. -/

/-- The composite body: a global phase then a Hadamard, both at wire 0, control at wire 1. -/
noncomputable def mixBody : BaseCom 2 :=
  Com.useq (Com.embedU negI) (Com.embedU (BaseUCom.H 0))

theorem mixBody_leafWT : Com.LeafWT mixBody := ⟨negI_wt, h_leafWT⟩

theorem mixBody_control? :
    Com.control? 1 mixBody
      = some (Com.useq (Com.embedU (control 1 negI)) (Com.embedU (control 1 (BaseUCom.H 0)))) :=
  Com.control?_useq 1 negI_control? h_in_domain

theorem comMat_mixBody : comMat mixBody = pad_u 2 0 hMatrix * -(1 : Square 2) := by
  rw [show mixBody = Com.useq (Com.embedU negI) (Com.embedU (BaseUCom.H 0)) from rfl,
      comMat_useq, comMat_embedU, comMat_embedU, uc_eval_negI_eq_neg_one,
      SQIRPort.uc_eval_H_zero_two_eq_pad_u]

/-- **The `useq` arm fires.**  A two-leaf body, neither leaf reachable by `Relabels`,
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

/-- **Anti-vacuity for §8** — the composite body is in the compiler's domain and is
    unreachable by `Relabels` (its first leaf already is: `Relabels` on a `useq` demands a
    relabel for each half, and `negI` has none). -/
theorem mixBody_not_relabels_any : ∀ g, ¬ Relabels mixBody g := by
  intro g hg
  obtain ⟨g1, _, h1, _, _⟩ :=
    (relabels_useq_iff (Com.embedU negI) (Com.embedU (BaseUCom.H 0)) g).mp hg
  exact negI_not_relabels_any g1 h1

/-! # §9  The witness on a lowering output, not a hand-built lookalike

§7/§8's bodies are hand-written `BaseCom`s.  This one is not: `gateCom 3 (Gate.CX 0 1)` is the
corpus's own `Gate → BaseCom` lowering, and `ControlLift.cx_control?` shows the compiler turns it
into the shipped 15-gate `CCX 2 0 1` tree.  The matrix lift then identifies that tree's channel. -/

theorem comMat_gateCom_CX :
    comMat (FormalRV.QParamSpec.BasisRail.gateCom 3 (Gate.CX 0 1))
      = uc_eval (BaseUCom.CNOT 0 1 : BaseUCom 3) := rfl

/-- **The 15-gate `CCX` tree's channel, from the lowering.**  `Com.control? 2` applied to
    the lowered `Gate.CX 0 1` yields `CCX 2 0 1`, and its channel is conjugation by the projector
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
open FormalRV.SQIRPort.ControlChannel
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
-- §9 the witness on a lowering output
#print axioms comMat_gateCom_CX
#print axioms witness_gateCom_cCNOT_channel
-- remaining public lemmas of this file
#print axioms uc_eval_Z0
#print axioms uc_eval_X0
#print axioms σx_σz_σx_σz
#print axioms negI_leafWT
#print axioms σz_eq_p0_sub_p1
#print axioms padZ_on_f_to_vec
#print axioms h_leafWT
#print axioms two_term_not_basis
#print axioms mixBody_leafWT
#print axioms mixBody_control?
#print axioms comMat_mixBody
end FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
