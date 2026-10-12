import FormalRV.Audit.Gidney2025.Semantic.Composition.TopAssumption2
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopQftKernel

/-!
# The top's two readouts against the exact Fourier transform (Finding S2, stage 6: theorem T7)

`TopAssumption2.ReadoutGap u` is the statement the top theorems still take as a hypothesis:
`√(maskedIdealMass u) − readoutEta u ≤ √(wordMass u (eI u))`, with
`readoutEta u = 2π(mx + my)/2^gradBits`. This module proves the part of it that is about the
readouts and names what is left.

Proved here, for the top's two readout instances `Q1 u` (`mx` data bits) and `Q2 u` (`my` data bits),
both on `gradBits` gradient bits:

* `ampK_eq_kern`: the weight the program gives a member in the branch of the readout words `M` is its
  amplitude times the two adaptive kernels `kern mx (stageC (Q1 u))` and `kern my (stageC (Q2 u))`, at
  the readings `M % 2^mx` and `M / 2^mx` and at the two data words of the member's label.
* `top_readout_dist`: on any joint input `ψ` of the two data words, those two kernels differ from the
  two exact Fourier kernels `fourierK mx`, `fourierK my` by at most `readoutEta u` times the norm of
  `ψ`. The number `readoutEta u` of `ReadoutGap` is this operator bound.

Not proved (what `ReadoutGap u` still needs; docs/design/GIDNEY2025_S2_REPAIR.md, progress):

1. the closed form of a branch of the ideal word: for `M < 2^(mx+my)`,
   `Σ_i |wordVec u (eI u) M i 0|² = Σ_{e0 < tModN u} |Σ_{x ∈ S2 u, eI u x = e0}
   c0 u · kern mx (stageC (Q1 u)) (M % 2^mx) (x.1 % 2^mx) · kern my (stageC (Q2 u)) (M / 2^mx)
   (x.1 / 2^mx)|²`: the two data words of the label `L2 u y e` are `y % 2^mx` and `y / 2^mx`, and the
   label after the readouts depends on the member only through its accumulator word, injectively;
2. `maskedIdealMassOn` in the same form with `fourierK` in place of `kern` (arithmetic on `kappa`,
   `c0` and `m = mx + my`);
3. the step from `top_readout_dist` to the two square roots (the triangle inequality in `ℓ²` over the
   good readout words and the accumulator words, with `Σ |ψ|² = 1`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators
open Finset
open HoareQftMeasureState (stageC two_readout_dist)
open FormalRV.QParamSpec.BasisAdaptiveReadout (kern fourierK)

theorem Q1_w (u : String → Nat) : (Q1 u).w = u "mx" := rfl
theorem Q1_g (u : String → Nat) : (Q1 u).g = u "gradBits" := rfl
theorem Q2_w (u : String → Nat) : (Q2 u).w = u "my" := rfl
theorem Q2_g (u : String → Nat) : (Q2 u).g = u "gradBits" := rfl

/-- ★ **The program's branch weight through the two readout kernels.** -/
theorem ampK_eq_kern (u : String → Nat) (hg : 1 ≤ u "gradBits") {ι : Type} (a : ι → ℂ)
    (L : ι → Nat → Bool) (M : Nat) (x : ι) :
    ampK u a L M x =
      a x * kern (u "mx") (stageC (Q1 u)) (M % 2 ^ u "mx") (xw (Q1 u) (mzOut (vM u) (L x))) *
        kern (u "my") (stageC (Q2 u)) (M / 2 ^ u "mx")
          (xw (Q2 u) (qπ (Q1 u) (M % 2 ^ u "mx") (mzOut (vM u) (L x)))) := by
  unfold ampK
  rw [qφ_eq_kern (Q1 u) hg, qφ_eq_kern (Q2 u) hg, Q1_w, Q2_w]

/-- ★★ **Theorem T7, the readout part, at the top's two readouts.** On any joint input `ψ` of the
`mx`-bit and the `my`-bit data word, the program's two readouts differ from the two exact Fourier
transforms by at most `readoutEta u = 2π(mx + my)/2^gradBits` times the norm of `ψ`. -/
theorem top_readout_dist (u : String → Nat) (ψ : ℕ → ℕ → ℂ) :
    ∑ r1 ∈ range (2 ^ u "mx"), ∑ r2 ∈ range (2 ^ u "my"),
        Complex.normSq (∑ x1 ∈ range (2 ^ u "mx"), ∑ x2 ∈ range (2 ^ u "my"),
          (kern (u "mx") (stageC (Q1 u)) r1 x1 * kern (u "my") (stageC (Q2 u)) r2 x2 -
            fourierK (u "mx") r1 x1 * fourierK (u "my") r2 x2) * ψ x1 x2) ≤
      readoutEta u ^ 2 *
        ∑ x1 ∈ range (2 ^ u "mx"), ∑ x2 ∈ range (2 ^ u "my"), Complex.normSq (ψ x1 x2) := by
  have h := two_readout_dist (Q1 u) (Q2 u) ψ
  rw [Q1_w, Q2_w, Q1_g, Q2_g] at h
  have he : ((u "mx" : ℕ) : ℝ) * (2 * Real.pi / 2 ^ u "gradBits") +
      ((u "my" : ℕ) : ℝ) * (2 * Real.pi / 2 ^ u "gradBits") = readoutEta u := by
    unfold readoutEta
    push_cast
    ring
  rwa [he] at h

#verify_clean ampK_eq_kern
#verify_clean top_readout_dist

end FormalRV.Audit.Gidney2025.TopFramed
