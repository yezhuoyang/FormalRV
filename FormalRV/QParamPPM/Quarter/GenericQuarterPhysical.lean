import FormalRV.QParamPPM.Quarter.GenericQuarterBranch
import FormalRV.QParamPPM.RecordedBranchJunk

/-!
# The generic quarter channel with the existing resource-junk witness

Only resource-wire separation and a data involution enter this proof. The input is an arbitrary
full-register matrix; the reset permits a dirty rotation ancilla. The parity-measurement adapter
separately supplies its actual `BaseCom` equality on a clean syndrome wire.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericQuarterChannel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamSpecPPM.Junk
open FormalRV.PauliRotation
open Matrix

theorem pad_commutesAt {dim q r : Nat} (hqr : q ≠ r) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    CommutesAt (pad_u dim q V) r :=
  fun N ↦ pad_u_disjoint_comm' dim q r V N hqr

/-- The joint data/rotation-ancilla Pauli projector after the syndrome wire is eliminated. -/
noncomputable def jointProj {dim : Nat} (C : Square dim) (A : Nat) (b : Bool) : Square dim :=
  halfProj dim (signOf b) (pad_u dim A σz * C)

theorem quarter_after_prep {dim A r0 r1 : Nat}
    (hA : A < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hA0 : A ≠ r0) (hA1 : A ≠ r1) (hr01 : r0 ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hCA : CommutesAt C A) (hC0 : CommutesAt C r0) (hC1 : CommutesAt C r1)
    (ρ : DensityMat dim) (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    corrected C r1 (corrected C r0
      (recorded r1 (projX dim A)
        (recorded r0 (jointProj C A) (conjBy (pad_u dim A prepY) ρ)))) =
      conjBy (rotOf (Real.pi / 4) C)
        (mixOn dim r0 (recorded r1 (projX dim A) (conjBy (pad_u dim A prepY) ρ))) := by
  obtain ⟨hAA, hAB, hCA', hY⟩ := physical_relations hA C hC hCA
  apply recorded_four_branches_junk hr0 hr1 hr01 C C _ _ _ hC0 hC1 hC0 hC1
    (hC0.rotOf _) (hC1.rotOf _)
  · intro b
    exact ((pad_commutesAt hA0 σz).mul hC0).halfProj _
  · intro b
    exact ((pad_commutesAt hA1 σz).mul hC1).halfProj _
  · intro b
    exact (pad_commutesAt hA0 σx).halfProj _
  · intro b
    exact (pad_commutesAt hA1 σx).halfProj _
  · exact suppAt_conjBy _ ((pad_commutesAt hA0 prepY).proj false) h0
  · exact suppAt_conjBy _ ((pad_commutesAt hA1 prepY).proj false) h1
  · intro b b'
    exact quarter_branch_channel _ _ _ _ hAA hC hAB hCA' hY b b' ρ

/-- Any data operator commuting with the resource pads commutes with the existing junk channel. -/
theorem qrJunk_resourceLocal {dim A rr r0 r1 : Nat} (U : Square dim)
    (hUA : CommutesAt U A) (hUr : CommutesAt U rr)
    (hU0 : CommutesAt U r0) (hU1 : CommutesAt U r1) :
    ResourceLocal U (qrJunk dim A rr r0 r1) := by
  have hc : ResourceLocal U (c_eval (qrJunkCom dim A rr r1)) := by
    apply resourceLocal_c_eval
    simp only [qrJunkCom, mzIntoComC, prepYComC, measXrecComC, ComCommutesOp,
      uc_eval_X_eq, uc_eval_H_eq, uc_eval_Rz_lit0, uc_eval_Rz_lit1]
    refine ⟨⟨⟨(hUA.proj true).symm, (hUA.proj false).symm, (hUr σx).symm, trivial⟩,
      ⟨(hUr.proj true).symm, (hUr.proj false).symm, (hUA σx).symm, trivial⟩⟩,
      ⟨⟨(hUA hMatrix).symm, (hUA σz).symm, (hUA sdgMatrix).symm⟩,
        ⟨(hUA hMatrix).symm,
          ⟨(hUA.proj true).symm, (hUA.proj false).symm, (hU1 σx).symm, trivial⟩,
          (hUA hMatrix).symm⟩⟩⟩
  intro ρ
  change conjBy U (mixOn dim r0 (c_eval (qrJunkCom dim A rr r1) ρ)) =
    mixOn dim r0 (c_eval (qrJunkCom dim A rr r1) (conjBy U ρ))
  exact (mixOn_resourceLocal_of_comm U (hU0 σx) _).trans
    (congrArg (mixOn dim r0) (hc ρ))

/-- Reset, Y preparation, two recorded measurements, and both applied frame corrections. -/
noncomputable def quarterReduced {dim : Nat} (C : Square dim) (A rr r0 r1 : Nat)
    (ρ : DensityMat dim) : DensityMat dim :=
  corrected C r1 (corrected C r0 (recorded r1 (projX dim A)
    (recorded r0 (jointProj C A)
      (c_eval (prepYComC dim A) (c_eval (mzIntoComC dim A rr) ρ)))))

/-- The same `qrJunk` used by the concrete Z theorem works for every data involution. -/
theorem quarterReduced_eq_junk {dim A rr r0 r1 : Nat}
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hAr : A ≠ rr) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (hr0' : rr ≠ r0) (hr1' : rr ≠ r1) (hr01 : r0 ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hCA : CommutesAt C A) (hCr : CommutesAt C rr)
    (hC0 : CommutesAt C r0) (hC1 : CommutesAt C r1)
    (ρ : DensityMat dim) (hr : SuppAt dim rr false ρ)
    (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    quarterReduced C A rr r0 r1 ρ =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 4) C) ρ) := by
  have hclean := mzInto_lands_clean dim A rr hA hrr hAr ρ hr
  have hclean0 := suppAt_c_eval_of_fresh hr0 _
    (mzInto_fresh (Ne.symm hA0) (Ne.symm hr0')) h0
  have hclean1 := suppAt_c_eval_of_fresh hr1 _
    (mzInto_fresh (Ne.symm hA1) (Ne.symm hr1')) h1
  rw [quarterReduced, prepY_channel dim A _ hclean,
    quarter_after_prep hA hr0 hr1 hA0 hA1 hr01 C hC hCA hC0 hC1 _ hclean0 hclean1]
  have hlocal : conjBy (rotOf (Real.pi / 4) C) (qrJunk dim A rr r0 r1 ρ) =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 4) C) ρ) :=
    qrJunk_resourceLocal _ (hCA.rotOf _) (hCr.rotOf _) (hC0.rotOf _) (hC1.rotOf _) ρ
  rw [← hlocal]
  refine congrArg (conjBy (rotOf (Real.pi / 4) C)) ?_
  simp only [qrJunk, Function.comp_apply, qrJunkCom, c_eval_useq]
  rw [prepY_channel dim A _ hclean, measXrec_channel dim A r1 hA (Ne.symm hA1)]
  rfl

/-- Applying the local frame once more changes the quarter rotation's sign. -/
theorem frame_quarter_inverse {dim : Nat} (C : Square dim) (hC : C * C = 1)
    (ρ : DensityMat dim) :
    conjBy C (conjBy (rotOf (Real.pi / 4) C) ρ) =
      conjBy (rotOf (-(Real.pi / 4)) C) ρ := by
  have h : C * rotOf (Real.pi / 4) C =
      (-Complex.I) • rotOf (-(Real.pi / 4)) C := by
    simp only [rotOf, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      hC, smul_sub, smul_smul]
    push_cast
    match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [← conjBy_mul, h, conjBy_smul]
  have hs : (-Complex.I) * star (-Complex.I) = 1 := by simp
  rw [hs, one_smul]

/-- The compiler's appended negative-arm frame is applied before the gadget boundary. -/
theorem quarterReduced_negative_eq_junk {dim A rr r0 r1 : Nat}
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hAr : A ≠ rr) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (hr0' : rr ≠ r0) (hr1' : rr ≠ r1) (hr01 : r0 ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hCA : CommutesAt C A) (hCr : CommutesAt C rr)
    (hC0 : CommutesAt C r0) (hC1 : CommutesAt C r1)
    (ρ : DensityMat dim) (hr : SuppAt dim rr false ρ)
    (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    conjBy C (quarterReduced C A rr r0 r1 ρ) =
      qrJunk dim A rr r0 r1 (conjBy (rotOf (-(Real.pi / 4)) C) ρ) := by
  rw [quarterReduced_eq_junk hA hrr hr0 hr1 hAr hA0 hA1 hr0' hr1' hr01
    C hC hCA hCr hC0 hC1 ρ hr h0 h1]
  have hlocal : ∀ σ, conjBy C (qrJunk dim A rr r0 r1 σ) =
      qrJunk dim A rr r0 r1 (conjBy C σ) :=
    qrJunk_resourceLocal C hCA hCr hC0 hC1
  rw [hlocal, frame_quarter_inverse C hC]

end FormalRV.QParamPPM.GenericQuarterChannel

#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.quarter_after_prep
#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.qrJunk_resourceLocal
#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.quarterReduced_eq_junk
#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.quarterReduced_negative_eq_junk
