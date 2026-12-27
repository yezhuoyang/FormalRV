import FormalRV.Audit.AliceBob.Semantic.Success.MaskedStateDistance
import FormalRV.Audit.AliceBob.Semantic.Success.ReadoutGap
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopRow3

/-!
# Assumption 2 and the success mass it gives, from the `requires` of `alicebob`

This module proves theorem T9 of Gidney2025's success bound (`Composition/Success/TopAssumption2`)
from the `requires` of `alicebob` (`abtrow.requires`). The masses `progMass`, `progMassOn`,
`idealMass`, the paper's Assumption 2 (`Assumption2`, `Assumption2On`), the readout-gap statements
(`ReadoutGap`, `ReadoutGapOn`) and the margin `SuccessMargin` are Gidney2025's definitions; the
assumption stays a hypothesis.

For an event `ev` on the two frequency words, with `L` a floor of its Ekerå–Håstad mass:

* `ab_sqrt_progMassOn_ge_of_assumption2On`:
  `√((1 − S)·L) − readoutEta u − √(2·accDelta u / 2^maskBits) ≤ √(progMassOn (wordEv ev u) T u)`
  under `Assumption2On ev u` and the readout gap of T7 for the event;
* `ab_progMassOn_ge_of_assumption2On`: every `b` whose root, with the two losses, fits under
  `√((1 − S)·L)` is a lower bound of the program's mass of `ev`;
* `ab_progMassOn_ge`: the same with the readout gap proved from the `requires`
  (`ReadoutGap.ab_readoutGapOn`).

At the parsed `outcomes` event (the Ekerå–Håstad good pair, of mass at least `1/6` by clauses 17
and 32 to 34, `ab_idealMass_ge_sixth`): `ab_sqrt_progMass_ge_of_assumption2`,
`ab_progMass_ge_of_margin`, `ab_progMass_ge_eighth_of_assumption2`, and with the readout gap proved
from the `requires`

  `ab_progMass_ge_eighth_of_fuel : (1 / 8 : ℝ) ≤ progMass T u`

under `Assumption2 u` and `SuccessMargin u`, at any fuel that evaluates every prime's residue label;
`ab_progMass_ge_eighth` is its instance at the top row's fuel `topFuel F u`, the bound the
`outcomes` column of the row of `alicebob` states. `Recover` uses the event forms.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.AliceBob.Semantic.Success

open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-- The Ekerå–Håstad good-pair mass of the instance is at least `1/6`, by the `requires` of
`alicebob`. -/
theorem ab_idealMass_ge_sixth (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abtrow.requires) :
    (1 / 6 : ℝ) ≤ idealMass u := by
  have N := ab_top_num FL c u hu hr
  obtain ⟨hm, hd, hdb⟩ := ab_analytic_top FL c u hu hr
  have hw : u "my" + (u "mx" - u "my") = u "mx" := by omega
  have := FormalRV.Shor.EkeraHastad.NonzeroSuccess.eh_nonzero_good_event_ge_sixth
    (u "my") (u "mx" - u "my") (u "ehLogD") N.my1 hm hd hdb
  simpa only [hw] using! this

/-- **T9 for an event, in the root.** Under the `requires` of `alicebob`, the paper's
Assumption 2 for the event `ev` and the readout gap of T7 for it, the root of the program's mass of
`ev` is at least the root of `(1 − S)·L`, `L` any floor of the event's Ekerå–Håstad mass, less the
readout gap `readoutEta u` and the masked-state distance `√(2·accDelta u / 2^maskBits)` of T5. -/
theorem ab_sqrt_progMassOn_ge_of_assumption2On (FL : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (ev : Nat → Nat → Prop) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : L ≤ idealMassOn ev u) (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On ev u) (hgap : ReadoutGapOn (wordEv ev u) u) :
    Real.sqrt ((1 - maskShare u) * L) - readoutEta u -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMassOn (wordEv ev u) T u) := by
  have h56 := ab_sqrt_progMassOn_ge FL c T u hu hrb hTab hr (wordEv ev u) hFL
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
theorem ab_progMassOn_ge_of_assumption2On (FL : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (ev : Nat → Nat → Prop) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : L ≤ idealMassOn ev u) (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On ev u) (hgap : ReadoutGapOn (wordEv ev u) u) (b : ℝ)
    (hb : Real.sqrt b + readoutEta u +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt ((1 - maskShare u) * L)) :
    b ≤ progMassOn (wordEv ev u) T u := by
  have h := ab_sqrt_progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr ev L hL0 hL hFL hA2
    hgap
  have hsq : Real.sqrt b ≤ Real.sqrt (progMassOn (wordEv ev u) T u) := by linarith
  exact (Real.sqrt_le_sqrt_iff (wordMassOn_nonneg _ u _)).mp hsq

/-- **T9 for an event, on the mass, the readout gap proved.** Under the `requires` of
`alicebob` and the paper's Assumption 2 for the event `ev`, every `b ≥ 0` whose root, with the
readout gap and the masked-state distance, fits under the root of `(1 − S)·L` is a lower bound of
the program's mass of `ev`. -/
theorem ab_progMassOn_ge (FL : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (ev : Nat → Nat → Prop) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : L ≤ idealMassOn ev u) (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On ev u) (b : ℝ)
    (hb : Real.sqrt b + readoutEta u +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt ((1 - maskShare u) * L)) :
    b ≤ progMassOn (wordEv ev u) T u :=
  ab_progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr ev L hL0 hL hFL hA2
    (ab_readoutGapOn FL c u hu hr (by omega) (wordEv ev u)) b hb

/-- **T9, in the root.** Under the `requires` of `alicebob`, the paper's Assumption 2 and the
readout gap of T7, the root of the program's success mass is at least the root of the masked ideal
mass's floor `(1 − S)/6`, less the readout gap `readoutEta u` and the masked-state distance
`√(2·accDelta u / 2^maskBits)` of T5. -/
theorem ab_sqrt_progMass_ge_of_assumption2 (FL : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2 u) (hgap : ReadoutGap u) :
    Real.sqrt ((1 - maskShare u) * (1 / 6)) - readoutEta u -
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt (progMass T u) :=
  ab_sqrt_progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr (goodPairEv u) (1 / 6)
    (by norm_num) ((ab_idealMass_ge_sixth FL c u hu hr).trans (idealMass_eq_idealMassOn u).le) hFL
    ((assumption2_iff u).mp hA2) hgap

/-- **T9, on the mass.** Every `b ≥ 0` whose root, with the two losses, fits under the root of
`(1 − S)/6` is a lower bound of the program's success mass. -/
theorem ab_progMass_ge_of_margin (FL : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2 u) (hgap : ReadoutGap u) (b : ℝ)
    (hb : Real.sqrt b + readoutEta u +
        Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
      Real.sqrt ((1 - maskShare u) * (1 / 6))) :
    b ≤ progMass T u :=
  ab_progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr (goodPairEv u) (1 / 6)
    (by norm_num) ((ab_idealMass_ge_sixth FL c u hu hr).trans (idealMass_eq_idealMassOn u).le) hFL
    ((assumption2_iff u).mp hA2) hgap b hb

/-- **T9.** Under the `requires` of `alicebob`, the paper's Assumption 2, the readout gap of T7
and the instance's margin, the program's success mass is at least `1/8`. -/
theorem ab_progMass_ge_eighth_of_assumption2 (FL : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2 u) (hgap : ReadoutGap u) (hmargin : SuccessMargin u) :
    (1 / 8 : ℝ) ≤ progMass T u :=
  ab_progMass_ge_of_margin FL c T u hu hrb hTab hr hFL hA2 hgap (1 / 8) hmargin

/-- **The success mass of `alicebob`, at any fuel that evaluates the residue labels.** Under
the `requires` of `alicebob`, the paper's Assumption 2 and the instance's margin, the program's
success mass is at least `1/8`; the readout gap of T7 is proved from the `requires`. -/
theorem ab_progMass_ge_eighth_of_fuel (FL : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs FL c abtrow.requires)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u) :
    (1 / 8 : ℝ) ≤ progMass T u :=
  ab_progMass_ge_eighth_of_assumption2 FL c T u hu hrb hTab hr hFL hA2
    (ab_readoutGap FL c u hu hr (by omega)) hmargin

/-- **The success mass of `alicebob`.** Under the `requires` of `alicebob` at the top row's
fuel, the paper's Assumption 2 (`Assumption2 u`) and the instance's margin (`SuccessMargin u`),
the program's success mass is at least `1/8`. -/
theorem ab_progMass_ge_eighth (F : Nat) (c : Ctx) (T : Tables)
    (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hTab : T.At c) (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u) :
    (1 / 8 : ℝ) ≤ progMass T u :=
  ab_progMass_ge_eighth_of_fuel (topFuel F u) c T u hu hrb hTab hr (residue_fuel_le (F + 1) u)
    hA2 hmargin

#verify_clean ab_idealMass_ge_sixth
#verify_clean ab_sqrt_progMassOn_ge_of_assumption2On
#verify_clean ab_progMassOn_ge_of_assumption2On
#verify_clean ab_progMassOn_ge
#verify_clean ab_sqrt_progMass_ge_of_assumption2
#verify_clean ab_progMass_ge_of_margin
#verify_clean ab_progMass_ge_eighth_of_assumption2
#verify_clean ab_progMass_ge_eighth_of_fuel
#verify_clean ab_progMass_ge_eighth

end FormalRV.Audit.AliceBob.Semantic.Success
