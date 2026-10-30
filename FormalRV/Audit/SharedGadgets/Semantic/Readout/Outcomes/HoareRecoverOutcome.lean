import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.QParamSpec.Hoare.Basis.BasisOutcome
import FormalRV.Shor.EkeraHastad.Recover
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.HoareCosetIQFT

/-!
# A recoverable outcome with probability `≥ 1 − ehTail`

Whenever a state of trace one reads each outcome `v` of the exponent band with the Ekerå–Håstad
probability `ehProb ℓ m d (v mod 2^{ℓ+m}) (v div 2^{ℓ+m})`, the recoverable outcomes
(`Recover.Recoverable`) carry probability at least `1 − ehTail` (`recoverable_ge_of_ehProb`): the
outcome probabilities sum to the trace, and the others carry at most `ehTail`
(`Recover.eh_unrecoverable_le`). The maintained inverse QFT on the ideal two-coset reference reads
that distribution (`parsed_iqft_coset_probability`), so it reads a recoverable outcome with
probability at least `1 − ehTail` (`ideal_iqft_recoverable_ge`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIdealOutcome

open scoped BigOperators Classical
open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.HoareCosetIQFT
open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqftCom)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail eh_unrecoverable_le)

/-- A sum over the packed outcomes `v < 2^{(ℓ+m)+ℓ}` of a function of `(v mod 2^{ℓ+m},
v div 2^{ℓ+m})` is the double sum over the two words. -/
theorem sum_packed_words (ℓ m : Nat) (f : Nat → Nat → ℝ) :
    ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)), f (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) =
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ), f j k := by
  rw [← Fin.sum_univ_eq_sum_range (fun v ↦ f (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)))]
  have hpack :
      (∑ v : Fin (2 ^ ((ℓ + m) + ℓ)), f (v.val % 2 ^ (ℓ + m)) (v.val / 2 ^ (ℓ + m))) =
        ∑ v : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ), f v.1.val v.2.val := by
    symm
    apply Fintype.sum_equiv (packedOutputEquiv (ℓ + m) ℓ)
    intro v
    rw [(packedOutputEquiv_values (ℓ + m) ℓ v).2.1, (packedOutputEquiv_values (ℓ + m) ℓ v).2.2]
  rw [hpack, Fintype.sum_prod_type,
    Fin.sum_univ_eq_sum_range (fun j ↦ ∑ k : Fin (2 ^ ℓ), f j k.val) (2 ^ (ℓ + m))]
  exact Finset.sum_congr rfl (fun j _ ↦ Fin.sum_univ_eq_sum_range (f j) (2 ^ ℓ))

/-- **The packed Ekerå–Håstad distribution puts mass `≥ 1 − ehTail` on the recoverable
outcomes**, the two words read as the sources read them, when its total mass is one. -/
theorem packed_recoverable_ge (ℓ m d A r₀ : Nat) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A)
    (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m) (hd : d < 2 ^ m)
    (htot : ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) = 1) :
    1 - ehTail ℓ m A r₀ ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
      then ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) else 0 := by
  have hdec : ∀ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      (if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
        then ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) else 0) =
      ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) -
        (if Recoverable ℓ m d A r₀ (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) then 0
          else ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m))) := by
    intro v hv
    rw [QParamSpec.Hoare.bitWord_testBit_mod, bitWord_testBit_high _ _ _ (Finset.mem_range.mp hv)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hdec, Finset.sum_sub_distrib, htot,
    sum_packed_words ℓ m (fun j k ↦ if Recoverable ℓ m d A r₀ j k then 0 else ehProb ℓ m d j k)]
  linarith [eh_unrecoverable_le ℓ m d A r₀ hℓm hA hr0 hr hd]

/-- **A trace-one state whose exponent band reads the Ekerå–Håstad distribution reads a
recoverable outcome with probability at least `1 − ehTail`.** -/
theorem recoverable_ge_of_ehProb (dim EW ℓ m d A r₀ : Nat) (ρ : DensityMat dim)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀)
    (hr : r₀ ≤ 2 ^ m) (hd : d < 2 ^ m)
    (hp : ∀ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v ρ).re =
        ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)))
    (htr : (Matrix.trace ρ).re = 1) :
    1 - ehTail ℓ m A r₀ ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v ρ).re
      else 0 := by
  have htot : ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) = 1 := by
    rw [← htr, ← Finset.sum_congr rfl hp, ← Complex.re_sum,
      ← FormalRV.QParamSpec.Hoare.sum_bandReadsProb_eq_trace hfit,
      FormalRV.QParamSpec.Hoare.strideWires_one_eq]
  refine (packed_recoverable_ge ℓ m d A r₀ hℓm hA hr0 hr hd htot).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  split_ifs
  · exact (hp v hv).symm
  · rfl

/-- **The maintained inverse QFT on the ideal two-coset reference reads a recoverable outcome
with probability at least `1 − ehTail`**, whenever its output has trace one. -/
theorem ideal_iqft_recoverable_ge (activeHigh : Bool)
    (dim bits cm N pBase wBase EW we nm g ℓ m d A r₀ : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N) (hd : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m) :
    let ψ := idealCosetKet activeHigh dim bits cm N pBase wBase EW g ℓ m d bg hg
    (Matrix.trace (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ))).re = 1 →
    1 - ehTail ℓ m A r₀ ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v
        (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ))).re else 0 := by
  intro ψ htr
  exact recoverable_ge_of_ehProb dim EW ℓ m d A r₀ _ hfit hℓm hA hr0 hr hd
    (fun v hv ↦ congrArg Complex.re (parsed_iqft_coset_probability activeHigh dim bits cm N
      pBase wBase EW we nm g ℓ m d bg hg hN hd hguard hsep hbefore hfit hcap hwe hna hmod
      hsize hℓ ⟨v, Finset.mem_range.mp hv⟩)) htr

#verify_clean sum_packed_words
#verify_clean packed_recoverable_ge
#verify_clean recoverable_ge_of_ehProb
#verify_clean ideal_iqft_recoverable_ge

end FormalRV.Audit.GidneyEkera2021.HoareIdealOutcome