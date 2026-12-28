import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwIdeal
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareRecoverOutcome

/-!
# The ideal runway state's inverse QFT: a recoverable outcome with probability `≥ 1 − ehTail`

The maintained inverse QFT on the runway reference state reads outcome `v` with the Ekerå–Håstad
probability `ehProb ℓ m d (v mod 2^{ℓ+m}) (v div 2^{ℓ+m})` (`rw_parsed_iqft_coset_probability`),
so a trace-one output reads a recoverable outcome with probability at least `1 − ehTail`
(`HoareIdealOutcome.recoverable_ge_of_ehProb`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Runway

open scoped BigOperators Classical
open Matrix
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.HoareIdealOutcome (recoverable_ge_of_ehProb)
open FormalRV.Audit.SharedGadgets.SemanticProof (giqftCom)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)

/-- **The ideal runway state's inverse QFT reads a recoverable outcome with probability at
least `1 − ehTail`**, whenever the output state has trace one. -/
theorem rw_ideal_iqft_recoverable_ge (activeHigh : Bool)
    (dim P G cm N pBase wBase EW we nm g ℓ m d A r₀ : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N) (hP : 0 < P) (hd : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hbefore : wBase + P * (G + cm) ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N ≤ 2 ^ (P * G))
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m) :
    let ψ := rwIdealKet activeHigh dim P G cm N pBase wBase EW g ℓ m d bg hg
    (Matrix.trace (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ))).re = 1 →
    1 - ehTail ℓ m A r₀ ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ)
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v
        (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ))).re else 0 := by
  intro ψ htr
  exact recoverable_ge_of_ehProb dim EW ℓ m d A r₀ _ hfit hℓm hA hr0 hr hd
    (fun v hv ↦ congrArg Complex.re (rw_parsed_iqft_coset_probability activeHigh dim P G cm N
      pBase wBase EW we nm g ℓ m d bg hg hN hd hP hguard hsep hbefore hfit hcap hwe hna hmod
      hsize hℓ ⟨v, Finset.mem_range.mp hv⟩)) htr

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_ideal_iqft_recoverable_ge