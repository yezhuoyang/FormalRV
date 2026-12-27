import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopWordMass

/-!
# Assumption 2 and the success mass it gives (theorem T9)

This module states the paper's Assumption 2 on the instance's ideal masked state and proves the success
mass it gives (finding S2, stage 6: the design's §4b and theorem T9). It defines the ideal masked mass
`maskedIdealMassOn` and `maskedIdealMass`, the assumption `Assumption2` (and `Assumption2On` for an
event), the readout-gap statement `ReadoutGap` and the margin `SuccessMargin`, and proves
`sqrt_progMass_ge_of_assumption2`, `progMass_ge_of_margin` and `progMass_ge_eighth_of_assumption2`.

## The assumption

`maskedIdealMassOn good u` is the mass of an event `good` on the two frequency words for the ideal masked
state `Σ_{y < 2^m, s < W} |y⟩|eI u (y, s)⟩ / √(2^m · W)`, its output word measured and its two exponent
registers read by the exact Fourier transform
(`kappa u y M = exp(2πi((y mod 2^mx)(M mod 2^mx)/2^mx + (y div 2^mx)(M div 2^mx)/2^my))`). Only the
instance's values appear: no program object. `maskedIdealMass u` is its value at the parsed event
`goodM`, and

  `Assumption2 u : (1 - maskShare u) * idealMass u ≤ maskedIdealMass u`

is the paper's Assumption 2 (main.tex l.785-792): a mask covering the share `S = 2^maskBits / (N >> t)`
of the output space costs at most the factor `1 - S` of the Ekerå–Håstad good-pair mass `idealMass u`.

## The readout gap (theorem T7), as a statement

`ReadoutGap u` says that reading the ideal masked state with the program's banded readout instead of the
exact transform loses at most `readoutEta u = 2π·(mx + my)/2^gradBits` in the root of the mass:
`√(maskedIdealMass u) − readoutEta u ≤ √(wordMass u (eI u))`. The theorems here take it as a hypothesis;
`TopReadoutGap.readoutGap_of_top` proves it from the parsed `requires`, and the top theorems (`TopRow4`
and above) pass that proof.

## Theorem T9

Under the parsed `requires`, `Assumption2 u` and `ReadoutGap u`:

  `√((1 − S)·(1/6)) − readoutEta u − √(2·accDelta u / 2^maskBits) ≤ √(progMass T u)`

(`sqrt_progMass_ge_of_assumption2`: T5 and T6 from `TopWordMass.sqrt_progMass_ge_of_top`, the ideal mass
at least `1/6` from `NonzeroSuccess.eh_nonzero_good_event_ge_sixth`). Hence every `b` whose root fits
under that bound is a lower bound of the program's success mass (`progMass_ge_of_margin`), and `1/8` is
one when the instance has the margin `SuccessMargin u` (`progMass_ge_eighth_of_assumption2`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)

/-- The exact two-register Fourier kernel of the frequency words `M` on the exponent word `y`:
`exp(2πi((y mod 2^mx)(M mod 2^mx)/2^mx + (y div 2^mx)(M div 2^mx)/2^my))`. -/
noncomputable def kappa (u : String → Nat) (y M : Nat) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((((y % 2 ^ u "mx") * (M % 2 ^ u "mx") : ℕ) : ℂ) / (2 : ℂ) ^ u "mx" +
      (((y / 2 ^ u "mx") * (M / 2 ^ u "mx") : ℕ) : ℂ) / (2 : ℂ) ^ u "my"))

/-- **The mass of an event on the two frequency words for the ideal masked state, read by the
exact Fourier transform.** The state is `Σ_{(y, s) ∈ PrimesFramed.SxQ u} |y⟩|eI u (y, s)⟩ / √(2^m · W)`; the
output word `e0 < N >> t` is measured, and the amplitude of the frequency words `M` on the output
`e0` is `Σ_{(y, s) : eI u (y, s) = e0} kappa u y M / (2^m · √W)`. -/
noncomputable def maskedIdealMassOn (good : Nat → Prop) (u : String → Nat) : ℝ :=
  ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
    if good M then
      ∑ e0 ∈ Finset.range (tModN u),
        Complex.normSq (∑ x ∈ (PrimesFramed.SxQ u).filter (fun x ↦ eI u x = e0), kappa u x.1 M) /
          ((2 : ℝ) ^ (2 * u "m") * (2 : ℝ) ^ u "maskBits")
    else 0

/-- The good-pair mass of the ideal masked state under the exact Fourier readout: the event is
the parsed `outcomes` event `goodM`. -/
noncomputable def maskedIdealMass (u : String → Nat) : ℝ := maskedIdealMassOn (goodM u) u

/-- The share of the output space the mask covers: `S = 2^maskBits / (N >> t)`. -/
noncomputable def maskShare (u : String → Nat) : ℝ := (2 : ℝ) ^ u "maskBits" / (tModN u : ℝ)

/-- **Assumption 2 of the paper (masked period finding; main.tex l.785-792)**, on the
instance's ideal masked state: a mask covering the share `S` of the output space costs at most the
factor `1 - S` of the Ekerå–Håstad good-pair mass. The paper supports it numerically and does not
prove it. -/
def Assumption2 (u : String → Nat) : Prop :=
  (1 - maskShare u) * idealMass u ≤ maskedIdealMass u

/-- The readout gap of theorem T7: each of the `mx + my` readout stages drops a rotation of at
most `2π/2^gradBits`. -/
noncomputable def readoutEta (u : String → Nat) : ℝ :=
  2 * Real.pi * ((u "mx" + u "my" : ℕ) : ℝ) / (2 : ℝ) ^ u "gradBits"

/-- **Theorem T7, as a statement**: the program's banded readout of the ideal masked state
loses at most `readoutEta u` in the root of the good-pair mass against the exact Fourier
readout. -/
def ReadoutGap (u : String → Nat) : Prop :=
  Real.sqrt (maskedIdealMass u) - readoutEta u ≤ Real.sqrt (wordMass u (eI u))

/-- The margin of an instance: the three losses fit between `√(1/8)` and the root of the masked
ideal mass's floor `(1 − S)/6`. -/
def SuccessMargin (u : String → Nat) : Prop :=
  Real.sqrt (1 / 8) + readoutEta u + Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
    Real.sqrt ((1 - maskShare u) * (1 / 6))

/-- An event on the two frequency words `(j, k)`, as an event on the packed readout word
`M = j + 2^mx·k`. -/
def wordEv (ev : Nat → Nat → Prop) (u : String → Nat) (M : Nat) : Prop :=
  ev (M % 2 ^ u "mx") (M / 2 ^ u "mx")

/-- The good-pair event of the parsed `outcomes` on the two words: `goodM u = wordEv (goodPairEv u) u`. -/
def goodPairEv (u : String → Nat) (j k : Nat) : Prop :=
  EHGoodPair (u "mx" - u "my") (u "my") (u "ehLogD") j k ∧ j ≠ 0

theorem goodM_eq_wordEv (u : String → Nat) : goodM u = wordEv (goodPairEv u) u := rfl

/-- **The Ekerå–Håstad mass of an event on the two frequency words.** -/
noncomputable def idealMassOn (ev : Nat → Nat → Prop) (u : String → Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ u "mx"), ∑ k ∈ Finset.range (2 ^ u "my"),
    if ev j k then ehProb (u "my") (u "mx" - u "my") (u "ehLogD") j k else 0

theorem idealMass_eq_idealMassOn (u : String → Nat) : idealMass u = idealMassOn (goodPairEv u) u := by
  unfold idealMass idealMassOn goodPairEv
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1

/-- **The paper's Assumption 2 for an event** (main.tex l.785-792: masking with share `S` is an
`S` chance of the shot failing and a `1 − S` chance of a shot as without masking): a mask covering
the share `S` of the output space costs at most the factor `1 − S` of the event's Ekerå–Håstad
mass. `Assumption2` is its instance at the good-pair event (`assumption2_iff`). -/
def Assumption2On (ev : Nat → Nat → Prop) (u : String → Nat) : Prop :=
  (1 - maskShare u) * idealMassOn ev u ≤ maskedIdealMassOn (wordEv ev u) u

theorem assumption2_iff (u : String → Nat) : Assumption2 u ↔ Assumption2On (goodPairEv u) u := by
  unfold Assumption2 Assumption2On
  rw [idealMass_eq_idealMassOn]
  rfl

/-- The readout gap of theorem T7 for an event on the readout words. -/
def ReadoutGapOn (good : Nat → Prop) (u : String → Nat) : Prop :=
  Real.sqrt (maskedIdealMassOn good u) - readoutEta u ≤ Real.sqrt (wordMassOn good u (eI u))

theorem readoutGap_iff (u : String → Nat) : ReadoutGap u ↔ ReadoutGapOn (goodM u) u := Iff.rfl

/-- the program's good-outcome mass is not negative -/
theorem progMass_nonneg (T : Tables) (u : String → Nat) : 0 ≤ progMass T u :=
  wordMassOn_nonneg (goodM u) u (eA T u)

section top
variable (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hr

/-- The Ekerå–Håstad good-pair mass of the instance is at least `1/6`, by the parsed
`requires`. -/
theorem idealMass_ge_sixth : (1 / 6 : ℝ) ≤ idealMass u := by
  have N := top_num FL c u hu hr
  obtain ⟨hm, hd, hdb⟩ := analytic_top FL c u hu hr
  have hw : u "my" + (u "mx" - u "my") = u "mx" := by omega
  have := FormalRV.Shor.EkeraHastad.NonzeroSuccess.eh_nonzero_good_event_ge_sixth
    (u "my") (u "mx" - u "my") (u "ehLogD") N.my1 hm hd hdb
  simpa only [hw] using! this

include hrb hTab

/-- **T9 for an event, in the root.** Under the parsed `requires`, the paper's Assumption 2
for the event `ev` and the readout gap of T7 for it, the root of the program's mass of `ev` is at
least the root of `(1 − S)·L`, `L` any floor of the event's Ekerå–Håstad mass, less the readout gap
`readoutEta u` and the masked-state distance `√(2·accDelta u / 2^maskBits)` of T5. -/
theorem sqrt_progMassOn_ge_of_assumption2On (ev : Nat → Nat → Prop) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : L ≤ idealMassOn ev u) (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On ev u) (hgap : ReadoutGapOn (wordEv ev u) u) :
    Real.sqrt ((1 - maskShare u) * L) - readoutEta u -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMassOn (wordEv ev u) T u) := by
  have h56 := sqrt_progMassOn_ge_of_top FL c T u hu hrb hTab hr (wordEv ev u) hFL
  unfold Assumption2On at hA2
  have hfloor : Real.sqrt ((1 - maskShare u) * L) ≤
      Real.sqrt (maskedIdealMassOn (wordEv ev u) u) := by
    by_cases hS : 0 ≤ 1 - maskShare u
    · exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hL hS).trans hA2)
    · have hneg : (1 - maskShare u) * L ≤ 0 := by
        have hS' := not_le.mp hS
        nlinarith
      rw [Real.sqrt_eq_zero_of_nonpos hneg]
      exact Real.sqrt_nonneg _
  unfold ReadoutGapOn at hgap
  linarith

/-- **T9 for an event, on the mass.** Every `b ≥ 0` whose root, with the two losses, fits
under the root of `(1 − S)·L` is a lower bound of the program's mass of `ev`. -/
theorem progMassOn_ge_of_assumption2On (ev : Nat → Nat → Prop) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : L ≤ idealMassOn ev u) (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On ev u) (hgap : ReadoutGapOn (wordEv ev u) u) (b : ℝ)
    (hb : Real.sqrt b + readoutEta u +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt ((1 - maskShare u) * L)) :
    b ≤ progMassOn (wordEv ev u) T u := by
  have h := sqrt_progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr ev L hL0 hL hFL hA2 hgap
  have hsq : Real.sqrt b ≤ Real.sqrt (progMassOn (wordEv ev u) T u) := by linarith
  exact (Real.sqrt_le_sqrt_iff (wordMassOn_nonneg _ u _)).mp hsq

/-- **T9, in the root.** Under the parsed `requires` of `gidney2025`, the paper's Assumption 2
and the readout gap of T7, the root of the program's success mass is at least the root of the
masked ideal mass's floor `(1 − S)/6`, less the readout gap `readoutEta u` and the masked-state
distance `√(2·accDelta u / 2^maskBits)` of T5. -/
theorem sqrt_progMass_ge_of_assumption2 (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2 u) (hgap : ReadoutGap u) :
    Real.sqrt ((1 - maskShare u) * (1 / 6)) - readoutEta u -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMass T u) :=
  sqrt_progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr (goodPairEv u) (1 / 6)
    (by norm_num) ((idealMass_ge_sixth FL c u hu hr).trans (idealMass_eq_idealMassOn u).le) hFL
    ((assumption2_iff u).mp hA2) hgap

/-- **T9, on the mass.** Every `b ≥ 0` whose root, with the two losses, fits under the root of
`(1 − S)/6` is a lower bound of the program's success mass. -/
theorem progMass_ge_of_margin (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2 u) (hgap : ReadoutGap u) (b : ℝ)
    (hb : Real.sqrt b + readoutEta u +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt ((1 - maskShare u) * (1 / 6))) :
    b ≤ progMass T u :=
  progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr (goodPairEv u) (1 / 6)
    (by norm_num) ((idealMass_ge_sixth FL c u hu hr).trans (idealMass_eq_idealMassOn u).le) hFL
    ((assumption2_iff u).mp hA2) hgap b hb

/-- **T9.** Under the parsed `requires`, the paper's Assumption 2, the readout gap of T7 and
the instance's margin, the program's success mass is at least `1/8`. -/
theorem progMass_ge_eighth_of_assumption2 (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2 u) (hgap : ReadoutGap u) (hmargin : SuccessMargin u) :
    (1 / 8 : ℝ) ≤ progMass T u :=
  progMass_ge_of_margin FL c T u hu hrb hTab hr hFL hA2 hgap (1 / 8) hmargin

end top

#verify_clean idealMass_ge_sixth
#verify_clean sqrt_progMassOn_ge_of_assumption2On
#verify_clean progMassOn_ge_of_assumption2On
#verify_clean sqrt_progMass_ge_of_assumption2
#verify_clean progMass_ge_of_margin
#verify_clean progMass_ge_eighth_of_assumption2

end FormalRV.Audit.Gidney2025.TopFramed
