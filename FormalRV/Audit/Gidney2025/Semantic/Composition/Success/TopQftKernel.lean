import FormalRV.Audit.Gidney2025.Semantic.Composition.TopStages.TopQftVec
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftReadPhaseBanded

/-!
# Readout phase of the top's branch weights at full precision

This module evaluates the readout phase `qφ` of the top's branch weights at full precision (finding S2,
stage 6: the exact part of theorem T7; finding S14). `qφ Q r f` is the weight a readout gives the reading
`r` on a label whose data word is `xw Q f` (`TopQftVec`). With at least as many gradient bits as data
bits it is the Fourier kernel at the frequency `r`: `qφ Q r f = exp(2πi · xw · r / 2^w) / √(2^w)`
(`qφ_kernel`, from `QftReadPhaseKernel.ω_P_kernel`). The reading is the frequency itself, not its bit
reversal.

## Branch weights and the event

The branch weights `amp6`/`ampK` use `qφ (Q1 u) (M % 2^mx)` and `qφ (Q2 u) (M / 2^mx)`, and the parsed
event `TopDist.goodM` tests the same two words, `M % 2^mx` and `M / 2^mx`, as recorded; the program's
`outcomes` column applies no `wordRev` to them (finding S14, docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md).
For every `g ≥ 1`, banded or not, `qφ Q r f` is the adaptive kernel of the readout's stage phases at the
reading and the data word (`qφ_eq_kern`, from `QftReadPhaseBanded.ω_P_eq_kern`); that kernel is within
`w · 2π/2^g` of the exact Fourier transform (`QftReadPhaseBanded.readout_fourier_distLe`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareQftMeasureState (Inst ω P ω_P_kernel stageC ω_P_eq_kern)
open QftMeasureFramed (Qr)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisAdaptiveReadout (kern)

/-- **At full precision the readout weight is the Fourier kernel of the reading.** For a
readout with `w ≤ g`, the weight of the reading `r` on a label with the data word `xw Q f` is
`exp(2πi · xw · r / 2^w) / √(2^w)`. -/
theorem qφ_kernel (Q : Inst) (r : Nat) (f : Nat → Bool) (hg : Q.w ≤ Q.g) :
    qφ Q r f =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((xw Q f * r : ℕ) : ℂ) / (2 : ℂ) ^ Q.w) /
        (Real.sqrt ((2 : ℝ) ^ Q.w) : ℂ) := by
  have hx : xw Q f % 2 ^ Q.w = xw Q f := Nat.mod_eq_of_lt (bitWord_lt _ _)
  have h := ω_P_kernel (Qr Q r) (xw Q f) hg
  rw [show (Qr Q r).w = Q.w from rfl, show (Qr Q r).r = r from rfl, hx] at h
  unfold qφ
  rw [show ω Q (P (Qr Q r) 0 (xw Q f) : ℤ) = ω (Qr Q r) (P (Qr Q r) 0 (xw Q f) : ℤ) from rfl, h]

/-- **The readout weight is the adaptive kernel of the stage phases**, for every `g ≥ 1`: the
weight of the reading `r` on a label with the data word `xw Q f` is `kern w (stageC Q) r (xw Q f)`. -/
theorem qφ_eq_kern (Q : Inst) (hg : 1 ≤ Q.g) (r : Nat) (f : Nat → Bool) :
    qφ Q r f = kern Q.w (stageC Q) r (xw Q f) :=
  ω_P_eq_kern (Qr Q r) hg (xw Q f)

#verify_clean qφ_kernel
#verify_clean qφ_eq_kern

end FormalRV.Audit.Gidney2025.TopFramed
