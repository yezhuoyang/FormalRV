import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation
import FormalRV.PauliRotation.Semantics.Core
import FormalRV.Verifier.ProofGate

/-!
# Arbitrary-axis quarter-rotation channels

The existing four-branch operator identities are lifted to full density matrices. The recorded
branch assembly is shared with T injection: it allows two different correction operators and
consumes an explicit local branch identity. The channels below abbreviate sums of conjugations;
the actual emitted circuit is connected through the separately checked measurement/frame pins.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericQuarterChannel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamSpecPPM.Junk
open FormalRV.PauliRotation
open Matrix

/-- Commutation with every operation on one resource wire. -/
def CommutesAt {dim : Nat} (N : Square dim) (r : Nat) : Prop :=
  ∀ V : Matrix (Fin 2) (Fin 2) ℂ, N * pad_u dim r V = pad_u dim r V * N

theorem CommutesAt.proj {dim r : Nat} {N : Square dim} (h : CommutesAt N r) (b : Bool) :
    N * BaseUCom.proj r dim b = BaseUCom.proj r dim b * N := h _

theorem commutesAt_one {dim : Nat} (r : Nat) : CommutesAt (1 : Square dim) r := fun V ↦ by simp

/-- The Born branches with the outcome stored by flipping a fresh record. -/
noncomputable def recorded {dim : Nat} (r : Nat) (P : Bool → Square dim)
    (τ : DensityMat dim) : DensityMat dim :=
  conjBy (pad_u dim r σx) (conjBy (P true) τ) + conjBy (P false) τ

/-- A software correction applied when its classical record is one. -/
noncomputable def corrected {dim : Nat} (D : Square dim) (r : Nat)
    (τ : DensityMat dim) : DensityMat dim :=
  conjBy D (conjBy (BaseUCom.proj r dim true) τ) +
    conjBy (BaseUCom.proj r dim false) τ

noncomputable def chosen {dim : Nat} (D : Square dim) (b : Bool) : Square dim :=
  if b then D else 1

theorem corrected_split {dim r : Nat} (D : Square dim) (σt σf : DensityMat dim)
    (ht : SuppAt dim r true σt) (hf : SuppAt dim r false σf) :
    corrected D r (σt + σf) = conjBy D σt + σf :=
  corr_on_split _ _ _ σt σf (suppAt_conjBy_eq ht) (suppAt_conjBy_kill_tf ht)
    (suppAt_conjBy_kill_ft hf) (suppAt_conjBy_eq hf)

/-- Four recorded branches assemble independently of the data axis or correction alphabet. -/
theorem recorded_four_branches {dim r0 r1 : Nat}
    (hr0 : r0 < dim) (hr1 : r1 < dim) (hr01 : r0 ≠ r1)
    (D0 D1 : Square dim) (P0 P1 : Bool → Square dim)
    (hD00 : CommutesAt D0 r0) (hD01 : CommutesAt D0 r1)
    (hD10 : CommutesAt D1 r0) (hD11 : CommutesAt D1 r1)
    (hP00 : ∀ b, CommutesAt (P0 b) r0) (hP01 : ∀ b, CommutesAt (P0 b) r1)
    (hP10 : ∀ b, CommutesAt (P1 b) r0) (hP11 : ∀ b, CommutesAt (P1 b) r1)
    (τ : DensityMat dim) (h0 : SuppAt dim r0 false τ) (h1 : SuppAt dim r1 false τ)
    (out : Bool → DensityMat dim)
    (hb : ∀ b b', conjBy (chosen D1 b')
      (conjBy (chosen D0 b) (conjBy (P1 b') (conjBy (P0 b) τ))) =
        (1 / 2 : ℂ) • out b') :
    corrected D1 r1 (corrected D0 r0 (recorded r1 P1 (recorded r0 P0 τ))) =
      (1 / 2 : ℂ) •
        (conjBy (pad_u dim r1 σx) (conjBy (pad_u dim r0 σx) (out true)) +
          conjBy (pad_u dim r1 σx) (out true) +
          conjBy (pad_u dim r0 σx) (out false) + out false) := by
  have htt0 : SuppAt dim r0 true (conjBy (pad_u dim r0 σx) (conjBy (P0 true) τ)) :=
    suppAt_conjBy_flip_ft hr0 (suppAt_conjBy _ ((hP00 true).proj false) h0)
  have htt1 : SuppAt dim r1 false (conjBy (pad_u dim r0 σx) (conjBy (P0 true) τ)) :=
    suppAt_conjBy _ (pad_comm_proj dim r0 r1 hr01 σx false)
      (suppAt_conjBy _ ((hP01 true).proj false) h1)
  have hff0 : SuppAt dim r0 false (conjBy (P0 false) τ) :=
    suppAt_conjBy _ ((hP00 false).proj false) h0
  have hff1 : SuppAt dim r1 false (conjBy (P0 false) τ) :=
    suppAt_conjBy _ ((hP01 false).proj false) h1
  unfold recorded
  generalize heT : conjBy (pad_u dim r0 σx) (conjBy (P0 true) τ) = T at htt0 htt1 ⊢
  generalize heF : conjBy (P0 false) τ = F at hff0 hff1 ⊢
  have hs : conjBy (pad_u dim r1 σx) (conjBy (P1 true) (T + F)) +
      conjBy (P1 false) (T + F) =
      (conjBy (pad_u dim r1 σx) (conjBy (P1 true) T) + conjBy (P1 false) T) +
        (conjBy (pad_u dim r1 σx) (conjBy (P1 true) F) + conjBy (P1 false) F) := by
    simp only [conjBy_add]
    abel
  have htT0 := suppAt_conjBy (pad_u dim r1 σx)
    (pad_comm_proj dim r1 r0 (Ne.symm hr01) σx true)
    (suppAt_conjBy _ ((hP10 true).proj true) htt0)
  have hfT0 := suppAt_conjBy _ ((hP10 false).proj true) htt0
  have htF0 := suppAt_conjBy (pad_u dim r1 σx)
    (pad_comm_proj dim r1 r0 (Ne.symm hr01) σx false)
    (suppAt_conjBy _ ((hP10 true).proj false) hff0)
  have hfF0 := suppAt_conjBy _ ((hP10 false).proj false) hff0
  have htT1 := suppAt_conjBy_flip_ft hr1
    (suppAt_conjBy _ ((hP11 true).proj false) htt1)
  have hfT1 := suppAt_conjBy _ ((hP11 false).proj false) htt1
  have htF1 := suppAt_conjBy_flip_ft hr1
    (suppAt_conjBy _ ((hP11 true).proj false) hff1)
  have hfF1 := suppAt_conjBy _ ((hP11 false).proj false) hff1
  rw [hs, corrected_split D0 _ _ (suppAt_add htT0 hfT0) (suppAt_add htF0 hfF0)]
  have hs2 : conjBy D0
      (conjBy (pad_u dim r1 σx) (conjBy (P1 true) T) + conjBy (P1 false) T) +
      (conjBy (pad_u dim r1 σx) (conjBy (P1 true) F) + conjBy (P1 false) F) =
      (conjBy D0 (conjBy (pad_u dim r1 σx) (conjBy (P1 true) T)) +
        conjBy (pad_u dim r1 σx) (conjBy (P1 true) F)) +
      (conjBy D0 (conjBy (P1 false) T) + conjBy (P1 false) F) := by
    rw [conjBy_add]
    abel
  rw [hs2, corrected_split D1 _ _
    (suppAt_add (suppAt_conjBy _ (hD01.proj true) htT1) htF1)
    (suppAt_add (suppAt_conjBy _ (hD01.proj false) hfT1) hfF1), conjBy_add]
  subst T F
  have htt := hb true true
  have htf := hb true false
  have hft := hb false true
  have hff := hb false false
  simp [chosen, conjBy_one] at htt htf hft hff
  simp only [conjBy_comm_of (hP10 true σx), conjBy_comm_of (hP10 false σx),
    conjBy_comm_of (hD00 σx), conjBy_comm_of (hD01 σx),
    conjBy_comm_of (hD10 σx), conjBy_comm_of (hD11 σx), htt, htf, hft, hff,
    conjBy_smul_arg, smul_add, one_div]
  abel

end FormalRV.QParamPPM.GenericQuarterChannel

#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.recorded_four_branches
