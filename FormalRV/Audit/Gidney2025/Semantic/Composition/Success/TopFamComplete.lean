import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopFamChain
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopRow3
import FormalRV.QParamSpec.Basis.Probability.PureEventSqrt

/-!
# Completeness of the top's readout

This module proves the completeness of the top's readout (finding S2, stage 6, towards theorem T6).
After the approximate modexp the top runs four commands: the measured accumulator, the gradient
preparation and the two readouts. `TopFamChain.fam_chain_inv` gives, for any family `(S, a, L)` of
admitted labels, the family of each branch `M` of the two readout words, whose vector is
`famVec u S a L M`. `fam_complete` shows that, summed over the readout words, the squared norms of the
branch vectors are the squared norm of the family's own vector.

## The proof

The four commands are run on the family's pure state. Each preserves the trace (`readout_trace`: the
measured accumulator and the two readouts are well-formed programs, `c_eval_trace_preserving`; the
gradient preparation is a unitary, `trace_gpCom`), and the output's trace is the sum of its branches'
traces (`TopDist.event_branches`), each the trace of the branch's family (`fam_branch_trace`). No
property of the readout phases is used, and the labels need not be distinct: this is the statement
that the readout is a complete measurement, on every vector the labels span.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisPureEventDistance (trace_mul_conjTranspose_re)
open FormalRV.QParamSpec.BasisPhaseBand (gradAngle c_eval_rzCom)
open FormalRV.QParam.Ex1W (c_eval_hBandComW)
open HoareLoop3Coherent (BrInv keyL keyBranch)
open ResourceProof (gDefs)
open QftMeasureFramed (Wr Bn)

/-! ### Where the records are -/

section layout
variable (u : String → Nat) (N : TopNum u)
include N

/-- the two readout words' records are on the device -/
theorem W6_lt : ∀ w ∈ W6 u, w < u "dim" := by
  have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hmy := N.my1; have hg2 := N.g2; have hcb := cb_eq u N; have hmx := N.mx1
  intro w hw
  unfold W6 at hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ w).mp (by simpa using! h)
    simp only [Q1, HoareQftMeasureValues.inst, v1, q1B] at hj ⊢; simp at hj ⊢; omega
  · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ w).mp h
    simp only [Q2, HoareQftMeasureValues.inst, v2, q2B, q1B] at hj ⊢; simp at hj ⊢; omega

/-- the two readout words' records are off the gradient band -/
theorem W6_off_grad : ∀ q ∈ W6 u, ∀ i, i < u "gradBits" → u "gradBase" + 1 + 3 * i ≠ q := by
  have hed := N.expDlog; have hda := N.dlogAcc; have har := N.accRes
  have hrt := res_top u N; have hgb := N.gb; have hgD := N.gD
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  intro q hq i hi
  unfold W6 at hq
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ q).mp (by simpa using! h)
    simp only [Q1, HoareQftMeasureValues.inst, v1] at hj ⊢; simp at hj ⊢; omega
  · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ q).mp h
    simp only [Q2, HoareQftMeasureValues.inst, v2] at hj ⊢; simp at hj ⊢; omega

/-- the gradient band is on the device -/
theorem grad_fit : ∀ i, i < u "gradBits" → u "gradBase" + 1 + 3 * i < u "dim" := by
  have hgb := N.gb; have hgD := N.gD; have hdd := N.dlogDim
  intro i hi; omega

/-- the trace of branch `M` of a state that satisfies the branch invariant in the gradient
frame is the trace of the branch's family (`TopDist.branch_trace` is this at the program's
state) -/
theorem fam_branch_trace {ι : Type} (S : Finset ι) (amp : Nat → ι → ℂ)
    (lab : Nat → ι → Nat → Bool) (σ : DensityMat (u "dim"))
    (I : BrInv (W6 u) (B6 u) S amp lab
      ((gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ * σ *
        gU (u "dim") (u "gradBase") (u "gradBits")))
    (M : Nat) (hM : M < 2 ^ (u "mx" + u "my")) :
    Matrix.trace (keyBranch (u "dim") (W6 u) M σ) =
      Matrix.trace (superOf (u "dim") S (amp M) (lab M)) := by
  obtain ⟨-, hUU'⟩ := gU_unitary (u "dim") (u "gradBase") (u "gradBits") (grad_fit u N)
  have ht := congrArg Matrix.trace (I.br M (by rw [W6_length]; exact hM))
  rw [FormalRV.QParamSpec.BasisForget.trace_forgetRest _ _ (B6_lt u N),
    FormalRV.QParamSpec.BasisForget.trace_forgetRest _ _ (B6_lt u N),
    gU_keyBranch' _ _ _ _ (W6_off_grad u N)] at ht
  rw [← ht, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]

end layout

/-! ### The readout preserves the trace -/

/-- the gradient preparation is a unitary on its band: it preserves the trace -/
theorem trace_gpCom (dim A M : Nat) (hfit : ∀ i, i < M → A + 1 + 3 * i < dim)
    (ρ : DensityMat dim) :
    Matrix.trace (c_eval (SemanticProof.gpCom dim A M) ρ) = Matrix.trace ρ := by
  have hw : ∀ i, i < M → SemanticProof.gpWire A i < dim := fun i hi ↦ hfit i hi
  have conj : ∀ (U X : Square dim), Uᴴ * U = 1 → Matrix.trace (U * X * Uᴴ) = Matrix.trace X := by
    intro U X hU
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [SemanticProof.gpCom, c_eval_useq, c_eval_hBandComW, c_eval_rzCom,
    conj _ _ (gU_rzMat_unitary dim _ _ M hw), conj _ _ (gU_bandMatW_unitary dim _ M hw)]

section readout
variable (u : String → Nat) (N : TopNum u)
include N

/-- the first readout's command is on the device -/
theorem q1_geometry : HoareQftMeasureLowering.Geometry (u "dim") (u "expBase") (u "mx")
    (u "gradBase") (u "gradBits") (q1B u) := by
  have hed := N.expDlog; have hda := N.dlogAcc; have har := N.accRes
  have hrt := res_top u N; have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hgb := N.gb; have hgD := N.gD; have hmxy := N.mxy
  have hq1 : q1B u = u "top" + u "cb" := rfl
  exact ⟨N.mx1, N.g2, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩

/-- the second readout's command is on the device -/
theorem q2_geometry : HoareQftMeasureLowering.Geometry (u "dim") (u "expBase" + u "mx") (u "my")
    (u "gradBase") (u "gradBits") (q2B u) := by
  have hed := N.expDlog; have hda := N.dlogAcc; have har := N.accRes
  have hrt := res_top u N; have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hgb := N.gb; have hgD := N.gD; have hmxy := N.mxy
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  exact ⟨N.my1, N.g2, Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩

/-- **Completeness of the readout.** The four commands after the approximate modexp (the
measured accumulator, the gradient preparation, the two readouts) preserve the trace of every
state: each is a well-formed program (`c_eval_trace_preserving`), the gradient preparation a
unitary. -/
theorem readout_trace (ρ : DensityMat (u "dim")) :
    Matrix.trace (c_eval (HoareQftMeasureLowering.command (u "dim") (u "expBase" + u "mx")
        (u "my") (u "gradBase") (u "gradBits") (q2B u))
      (c_eval (HoareQftMeasureLowering.command (u "dim") (u "expBase") (u "mx") (u "gradBase")
          (u "gradBits") (q1B u))
        (c_eval (SemanticProof.gpCom (u "dim") (u "gradBase") (u "gradBits"))
          (c_eval (MzOutcomes.mzChain (u "dim") (u "accBase" + 1) 3 (mzB u) (u "f" + 1)) ρ)))) =
      Matrix.trace ρ := by
  have hM : ComOK (MzOutcomes.mzChain (u "dim") (u "accBase" + 1) 3 (mzB u) (u "f" + 1)) :=
    HoareReadoutContracts.mz_comOK (vM u) (vM_geo u N)
  rw [c_eval_trace_preserving (HoareQftMeasureLowering.command_comOK _ _ _ _ _ _
      (q2_geometry u N)),
    c_eval_trace_preserving (HoareQftMeasureLowering.command_comOK _ _ _ _ _ _
      (q1_geometry u N)),
    trace_gpCom _ _ _ (grad_fit u N), c_eval_trace_preserving hM]

end readout

/-! ### The branches of a family carry its whole weight -/

/-- the branch vector of a family at the readout words `M` -/
noncomputable def famVec (u : String → Nat) {ι : Type} (S : Finset ι) (a : ι → ℂ)
    (L : ι → Nat → Bool) (M : Nat) : Matrix (Fin (2 ^ u "dim")) (Fin 1) ℂ :=
  ∑ x ∈ S, ampK u a L M x • f_to_vec (u "dim") (labK u L M x)

/-- the trace of a family's density matrix is the squared norm of its vector -/
theorem trace_superOf_re (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (F : ι → Nat → Bool) :
    (Matrix.trace (superOf dim S α F)).re =
      ∑ i, Complex.normSq ((∑ x ∈ S, α x • f_to_vec dim (F x)) i 0) := by
  rw [superOf_eq_ket, trace_mul_conjTranspose_re]

section complete
variable (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hrb : c.recBase = u "top") (N : TopNum u)
include hu hrb N

/-- **The readout's branches carry the whole weight of any admitted family.** Summed over
the two readout words, the squared norms of the branch vectors of a family `(S, a, L)` of
admitted labels add up to the squared norm of the family's own vector: no weight is lost and
none is created, whatever the amplitudes and whether or not the labels are distinct. -/
theorem fam_complete {ι : Type} (S : Finset ι) (a : ι → ℂ) (L : ι → Nat → Bool)
    (hL : ∀ x ∈ S, Clean u (L x)) :
    ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")), ∑ i, Complex.normSq (famVec u S a L M i 0) =
      ∑ i, Complex.normSq ((∑ x ∈ S, a x • f_to_vec (u "dim") (L x)) i 0) := by
  set ρ0 := superOf (u "dim") S a L with hρ0
  have I2 : BrInv [] (RAw u) S (fun _ ↦ a) (fun _ ↦ L) ρ0 :=
    HoareLoop1Coherent.brInv_start (RAw u) S a L ρ0
      (HoareUnloop3Coherent.superOf_psd S a L) rfl
  have I := fam_chain_inv u N _ _ _ _ 0 (cM c u) (cM_values c u hu) (mz_block 0 c u hu)
    0 (cP c u) (cP_vals c u hu)
    (GradientPrepFramed.block 0 (u "dim") (u "gradBase") (u "gradBits") (cP c u) (cP_vals c u hu))
    0 (cQ1 c u) (cQ1_row c u hu hrb) (q1_row 0 c u hu hrb)
    0 (cQ2 c u) (cQ2_row c u hu hrb) (q2_row 0 c u hu hrb) S a L hL ρ0 I2
  have htr := readout_trace u N ρ0
  revert I htr
  generalize c_eval (HoareQftMeasureLowering.command (u "dim") (u "expBase" + u "mx")
        (u "my") (u "gradBase") (u "gradBits") (q2B u))
      (c_eval (HoareQftMeasureLowering.command (u "dim") (u "expBase") (u "mx") (u "gradBase")
          (u "gradBits") (q1B u))
        (c_eval (SemanticProof.gpCom (u "dim") (u "gradBase") (u "gradBits"))
          (c_eval (MzOutcomes.mzChain (u "dim") (u "accBase" + 1) 3 (mzB u) (u "f" + 1)) ρ0))) = σ
  intro I htr
  have hsum := event_branches (W6 u) (W6_lt u N) (fun _ ↦ True) σ
  simp only [ite_true] at hsum
  rw [W6_length] at hsum
  calc ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")), ∑ i, Complex.normSq (famVec u S a L M i 0)
      = ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
          (Matrix.trace (keyBranch (u "dim") (W6 u) M σ)).re :=
        Finset.sum_congr rfl fun M hM ↦ by
          rw [fam_branch_trace u N S _ _ σ I M (Finset.mem_range.mp hM), trace_superOf_re]
          rfl
    _ = ∑ i : Fin (2 ^ u "dim"), (σ i i).re := hsum.symm
    _ = (Matrix.trace σ).re := by rw [Matrix.trace, Complex.re_sum]; rfl
    _ = (Matrix.trace ρ0).re := by rw [htr]
    _ = _ := trace_superOf_re _ _ _ _

end complete

#verify_clean fam_branch_trace
#verify_clean trace_gpCom
#verify_clean readout_trace
#verify_clean fam_complete

end FormalRV.Audit.Gidney2025.TopFramed
