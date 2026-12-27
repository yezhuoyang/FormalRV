import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopFamComplete
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.MaskedStateDistance

/-!
# Program success mass against the ideal word's (theorem T6)

This module proves theorem T6 of finding S2, stage 6: the program's success mass against the ideal
word's, under the program's own readout. `wordMassOn good u e` is the mass of an event `good` on the two
readout words for the masked state holding the word `e` (`MaskedStateDistance.wordKet`), read by the
top's measured accumulator, gradient preparation and two readouts: the same branch weights as
`TopDist.topDist`, with the word and the event left free. `wordMass u e` is its value at the parsed
`outcomes` event `goodM`; at the program's word it is `TopRow3.progMass` by definition
(`progMass_eq_wordMass`), and at the ideal word `eI` it is the mass the design calls `mass_K(eI)`.

## The transfer

`sqrt_wordMassOn_sub_le`: for any two words and any event,
`√(mass of e) ≥ √(mass of e') − √(wordDist e e')`. The difference of the two masked states is one signed
family (`diff_ket`), whose branch vectors are the differences of the branch vectors (`diff_famVec`); the
readout's branches carry exactly its weight (`TopFamComplete.fam_complete`), and the root of an event's
mass is Lipschitz in the vector (`PureEventSqrt.sqrt_branch_event_sub_le`). `sqrt_progMass_ge` is that
statement at `e = eA`, `e' = eI` and the event `goodM` (T6); `sqrt_progMass_ge_of_top` adds T5,
`√progMass ≥ √(wordMass eI) − √(2δ/W)`, and `progMass_ge_sq_of_top` squares it.

The event `goodM` reads the two readout words as recorded, the two measured frequencies (finding S14);
nothing in this module depends on which event it is (`sqrt_wordMassOn_sub_le` holds for every event on
the readout words).

## Hypotheses

T6 needs the layout facts `TopNum u` (read off the `requires`) and a context that realises the values,
for the callees' rows; nothing about the words or the event. The combined statements come in two forms.
`sqrt_progMass_ge_of_top` and `progMass_ge_sq_of_top` read the parsed `requires` and nothing else: the
reconstruction law `CrtUnits` is its 65th conjunct (finding S12, `AccumulatorDeviation.crtUnits_of_top`).
`sqrt_progMass_ge_of_crtUnits` and `progMass_ge_sq_of_crtUnits` carry the law as a hypothesis on the
tables.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.BasisPureEventDistance (sqrt_branch_event_sub_le)
open ResourceProof (gDefs)
open HoareResidueReconstruction (CrtUnits)

/-- **The mass of an event on the two readout words, for the masked state holding a word.**
The masked state that holds the word `e` (`wordKet u e`) is read by the top's own measured
accumulator, gradient preparation and two readouts; `wordMassOn good u e` is the weight of the
readout words `M` that the event `good` accepts. -/
noncomputable def wordMassOn (good : Nat → Prop) (u : String → Nat) (e : Nat × Nat → Nat) : ℝ :=
  ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
    if good M then
      (Matrix.trace (superOf (u "dim") (PrimesFramed.SxQ u) (ampK u (fun _ ↦ c0 u) (fun x ↦ L2 u x.1 (e x)) M)
        (labK u (fun x ↦ L2 u x.1 (e x)) M))).re
    else 0

/-- **The good-outcome mass of a word under the program's readout**: the event is the parsed
`outcomes` event `goodM`. It is `progMass` at the program's word (`progMass_eq_wordMass`) and is
defined for every word, the ideal one included. -/
noncomputable def wordMass (u : String → Nat) (e : Nat × Nat → Nat) : ℝ :=
  wordMassOn (goodM u) u e

/-- the program's good-outcome mass is the mass of its own word -/
theorem progMass_eq_wordMass (T : Tables) (u : String → Nat) :
    progMass T u = wordMass u (eA T u) := rfl

/-- **The program's mass of an event on the two readout words**: `wordMassOn` at the program's
masked word `eA`. The parsed event gives `progMass` (`progMass_eq_progMassOn`). -/
noncomputable def progMassOn (good : Nat → Prop) (T : Tables) (u : String → Nat) : ℝ :=
  wordMassOn good u (eA T u)

theorem progMass_eq_progMassOn (T : Tables) (u : String → Nat) :
    progMass T u = progMassOn (goodM u) T u :=
  rfl

/-- the branch vector of the masked state holding the word `e` -/
noncomputable def wordVec (u : String → Nat) (e : Nat × Nat → Nat) (M : Nat) :
    Matrix (Fin (2 ^ u "dim")) (Fin 1) ℂ :=
  famVec u (PrimesFramed.SxQ u) (fun _ ↦ c0 u) (fun x ↦ L2 u x.1 (e x)) M

theorem wordMassOn_eq_sum (good : Nat → Prop) (u : String → Nat) (e : Nat × Nat → Nat) :
    wordMassOn good u e = ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
      if good M then ∑ i, Complex.normSq (wordVec u e M i 0) else 0 := by
  unfold wordMassOn
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [trace_superOf_re]
  rfl

/-- an event's mass is not negative -/
theorem wordMassOn_nonneg (good : Nat → Prop) (u : String → Nat) (e : Nat × Nat → Nat) :
    0 ≤ wordMassOn good u e := by
  rw [wordMassOn_eq_sum]
  refine Finset.sum_nonneg fun M _ ↦ ?_
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  · exact le_rfl

/-! ### The difference of two masked states as one signed family -/

/-- member `(x, true)` weighs `c0`, member `(x, false)` weighs `-c0` -/
noncomputable def diffAmp (u : String → Nat) (p : (Nat × Nat) × Bool) : ℂ :=
  if p.2 then c0 u else -c0 u

/-- member `(x, true)` holds the word `e x`, member `(x, false)` the word `e' x` -/
def diffLab (u : String → Nat) (e e' : Nat × Nat → Nat) (p : (Nat × Nat) × Bool) : Nat → Bool :=
  L2 u p.1.1 (if p.2 then e p.1 else e' p.1)

/-- the signed family's vector is the difference of the two masked states -/
theorem diff_ket (u : String → Nat) (e e' : Nat × Nat → Nat) :
    ∑ p ∈ PrimesFramed.SxQ u ×ˢ (Finset.univ : Finset Bool),
        diffAmp u p • f_to_vec (u "dim") (diffLab u e e' p) = wordKet u e - wordKet u e' := by
  rw [Finset.sum_product]
  simp only [Fintype.sum_bool, diffAmp, diffLab, ite_true, Bool.false_eq_true, ite_false, neg_smul]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rfl

/-- the signed family's branch vectors are the differences of the branch vectors -/
theorem diff_famVec (u : String → Nat) (e e' : Nat × Nat → Nat) (M : Nat) :
    famVec u (PrimesFramed.SxQ u ×ˢ (Finset.univ : Finset Bool)) (diffAmp u) (diffLab u e e') M =
      wordVec u e M - wordVec u e' M := by
  unfold famVec
  rw [Finset.sum_product]
  simp only [Fintype.sum_bool, ampK, labK, diffAmp, diffLab, ite_true, Bool.false_eq_true,
    ite_false, neg_mul, neg_smul]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rfl

section transfer
variable (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hrb : c.recBase = u "top") (N : TopNum u)
include hu hrb N

/-- **T6, on words and for any event.** For any two words `e`, `e'` and any event on the
two readout words, the root of the event's mass for the masked state holding `e` is at least the
root of its mass for the state holding `e'`, less the distance of the two states. The readout is
the program's own; nothing is assumed of the words or of the event. -/
theorem sqrt_wordMassOn_sub_le (good : Nat → Prop) (e e' : Nat × Nat → Nat) :
    Real.sqrt (wordMassOn good u e') - Real.sqrt (wordDist u e e') ≤
      Real.sqrt (wordMassOn good u e) := by
  have hcomp := fam_complete c u hu hrb N (PrimesFramed.SxQ u ×ˢ (Finset.univ : Finset Bool)) (diffAmp u)
    (diffLab u e e') (fun p _ ↦ L2_clean u N _ _)
  rw [diff_ket] at hcomp
  have hdist : wordDist u e e' = ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
      ∑ i, Complex.normSq (wordVec u e M i 0 - wordVec u e' M i 0) := by
    unfold wordDist
    rw [show (∑ i, Complex.normSq (wordKet u e i 0 - wordKet u e' i 0)) =
      ∑ i, Complex.normSq ((wordKet u e - wordKet u e') i 0) from rfl, ← hcomp]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [diff_famVec]
    rfl
  rw [wordMassOn_eq_sum, wordMassOn_eq_sum, hdist]
  exact sqrt_branch_event_sub_le _ good (wordVec u e) (wordVec u e')

/-- **T6.** The root of the program's good-outcome mass is at least the root of the ideal
word's mass under the same readout and the same event, less the distance of the program's masked
state from the ideal masked state. -/
theorem sqrt_progMass_ge (T : Tables) :
    Real.sqrt (wordMass u (eI u)) - Real.sqrt (wordDist u (eA T u) (eI u)) ≤
      Real.sqrt (progMass T u) :=
  sqrt_wordMassOn_sub_le c u hu hrb N (goodM u) (eA T u) (eI u)

end transfer

section top
variable (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hrb hTab hr

/-- **T5 and T6 together, for any event, with the reconstruction law as a hypothesis.**
Under the parsed `requires` of `gidney2025` and the reconstruction law `CrtUnits`, for every event
`good` on the two readout words: `√(program's mass) ≥ √(ideal word's mass) − √(2δ/W)`, with
`δ = accDelta u` and `W = 2^maskBits`. -/
theorem sqrt_progMassOn_ge_of_crtUnits (good : Nat → Prop)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) (hcrt : CrtUnits T (u "P")) :
    Real.sqrt (wordMassOn good u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMassOn good T u) := by
  have h6 := sqrt_wordMassOn_sub_le c u hu hrb (top_num FL c u hu hr) good (eA T u) (eI u)
  have h5 := Real.sqrt_le_sqrt (wordDist_eA_eI_le FL c T u hu hTab hr hFL hcrt)
  unfold progMassOn
  linarith

/-- **T5 and T6 together, with the reconstruction law as a hypothesis.** Under the parsed
`requires` of `gidney2025` and the reconstruction law `CrtUnits`:
`√progMass ≥ √(mass of the ideal word) − √(2δ/W)`, with `δ = accDelta u` and `W = 2^maskBits`. -/
theorem sqrt_progMass_ge_of_crtUnits (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hcrt : CrtUnits T (u "P")) :
    Real.sqrt (wordMass u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMass T u) :=
  sqrt_progMassOn_ge_of_crtUnits FL c T u hu hrb hTab hr (goodM u) hFL hcrt

/-- The same as a bound on the mass itself, once the ideal word's root exceeds the loss. -/
theorem progMass_ge_sq_of_crtUnits (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hcrt : CrtUnits T (u "P"))
    (hle : Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (wordMass u (eI u))) :
    (Real.sqrt (wordMass u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤ progMass T u := by
  have h := sqrt_progMass_ge_of_crtUnits FL c T u hu hrb hTab hr hFL hcrt
  have h0 : 0 ≤ progMass T u := wordMassOn_nonneg (goodM u) u (eA T u)
  calc _ ≤ Real.sqrt (progMass T u) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hle) h 2
    _ = progMass T u := Real.sq_sqrt h0

/-- **T5 and T6 together, for any event, from the parsed `requires` alone**:
`√(program's mass) ≥ √(ideal word's mass) − √(2δ/W)` for every event on the readout words. -/
theorem sqrt_progMassOn_ge_of_top (good : Nat → Prop)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    Real.sqrt (wordMassOn good u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMassOn good T u) :=
  sqrt_progMassOn_ge_of_crtUnits FL c T u hu hrb hTab hr good hFL
    (crtUnits_of_top FL c T u hu hTab hr (by omega))

/-- **T5 and T6 together, from the parsed `requires` alone** (finding S12):
`√progMass ≥ √(mass of the ideal word) − √(2δ/W)`, with `δ = accDelta u` and `W = 2^maskBits`. -/
theorem sqrt_progMass_ge_of_top (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    Real.sqrt (wordMass u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMass T u) :=
  sqrt_progMassOn_ge_of_top FL c T u hu hrb hTab hr (goodM u) hFL

/-- The same as a bound on the mass itself, once the ideal word's root exceeds the loss; from the
parsed `requires` alone. -/
theorem progMass_ge_sq_of_top (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hle : Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (wordMass u (eI u))) :
    (Real.sqrt (wordMass u (eI u)) -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits")) ^ 2 ≤ progMass T u :=
  progMass_ge_sq_of_crtUnits FL c T u hu hrb hTab hr hFL
    (crtUnits_of_top FL c T u hu hTab hr (by omega)) hle

end top

#verify_clean progMass_eq_wordMass
#verify_clean sqrt_progMassOn_ge_of_crtUnits
#verify_clean sqrt_progMassOn_ge_of_top
#verify_clean diff_ket
#verify_clean diff_famVec
#verify_clean wordMassOn_nonneg
#verify_clean sqrt_wordMassOn_sub_le
#verify_clean sqrt_progMass_ge
#verify_clean sqrt_progMass_ge_of_crtUnits
#verify_clean progMass_ge_sq_of_crtUnits
#verify_clean sqrt_progMass_ge_of_top
#verify_clean progMass_ge_sq_of_top

end FormalRV.Audit.Gidney2025.TopFramed
