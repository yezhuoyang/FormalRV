import FormalRV.Audit.AliceBob.Semantic.Success.TopClauses
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopReadoutGap

/-!
# The readout gap, from the `requires` of `alicebob`

This module proves theorem T7 of Gidney2025's success bound
(`Composition/Success/TopReadoutGap.readoutGapOn_of_top`) from the `requires` of `alicebob`
(`abtrow.requires`): reading the ideal masked state with the program's two banded readouts instead
of the exact Fourier transform loses at most `readoutEta u = 2π(mx + my)/2^gradBits` in the root of
the mass of any event on the two readout words (`ab_readoutGapOn`), and so of the parsed `outcomes`
event (`ab_readoutGap`).

The masses by classes, the readout distance and the class inputs are Gidney2025's
(`maskedIdealMassOn_eq_class`, `wordMassOn_eq_class`, `top_readout_dist`, `psiW_sum_le`), which need
the layout `TopNum u` alone. Of the `requires` the proof reads that layout (`ab_top_num`) and the
mask clauses 11, 12, 59 and 60 (`ab_mask_fits`, `ab_trunc_eq`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Success

open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs)
open FormalRV.QParamSpec.BasisAdaptiveReadout (sqrt_classMass_sub_le)

/-- **Theorem T7 for any event: the readout gap, from the `requires` of `alicebob`.** Reading
the ideal masked state with the program's two banded readouts instead of the exact Fourier
transform loses at most `readoutEta u = 2π(mx + my)/2^gradBits` in the root of the mass of any
event on the two readout words. -/
theorem ab_readoutGapOn (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 1 ≤ FL) (good : Nat → Prop) : ReadoutGapOn good u := by
  have N := ab_top_num FL c u hu hr
  obtain ⟨hT0, hWT, hTf⟩ := ab_mask_fits FL c u hu hr hFL
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" := ab_trunc_eq F c u hu (hF ▸ hr)
  have htm : u "trunc" = tModN u := htr
  rw [htm] at hT0 hWT hTf
  have hTf' : tModN u ≤ 2 ^ (u "f" + 1) :=
    hTf.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have he : ∀ x, eI u x < tModN u := fun x => Nat.mod_lt _ hT0
  have hinj : ∀ y s s', s < 2 ^ u "maskBits" → s' < 2 ^ u "maskBits" →
      eI u (y, s) = eI u (y, s') → s = s' := by
    intro y s s' hs hs' h
    have h2 : (s + fExact u y / 2 ^ u "shT") % tModN u =
        (s' + fExact u y / 2 ^ u "shT") % tModN u := h
    have h3 : s ≡ s' [MOD tModN u] := Nat.ModEq.add_right_cancel' _ h2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le hs hWT),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hs' hWT)] at h3
  have hη : 0 ≤ readoutEta u := by unfold readoutEta; positivity
  unfold ReadoutGapOn
  rw [maskedIdealMassOn_eq_class u N,
    wordMassOn_eq_class u N (eI u) (tModN u) hTf' (fun x _ => he x)]
  exact sqrt_classMass_sub_le (u "mx") (u "my") (tModN u) _ _ _ _ (readoutEta u) hη
    (top_readout_dist u) (psiW u (eI u))
    (psiW_sum_le u N (eI u) (tModN u) (fun y s => he (y, s)) hinj) good

/-- **Theorem T7: the readout gap, from the `requires` of `alicebob`**, at the parsed
`outcomes` event: the instance `ab_readoutGapOn … (goodM u)`. -/
theorem ab_readoutGap (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 1 ≤ FL) : ReadoutGap u :=
  (readoutGap_iff u).mpr (ab_readoutGapOn FL c u hu hr hFL (goodM u))

#verify_clean ab_readoutGapOn
#verify_clean ab_readoutGap

end FormalRV.Audit.AliceBob.Semantic.Success
