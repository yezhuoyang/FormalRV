import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopReadoutGap
import FormalRV.Shor.EkeraHastad.Normalization

/-!
# Program mass of the single-shot recoverable event

This module bounds the program's mass of the Ekerå–Håstad single-shot recoverable event `recEv`.
`gidney2025`'s parsed `outcomes` column judges a run by the good-pair event `goodM`, one sample of the
paper's multi-sample recovery, at `s = 8`. At Ekerå–Håstad `s = 1` (`mx − my = m`, `my = ℓ` with `ℓ`
close to `m`) one run recovers the logarithm: the event `Recover.Recoverable ℓ m d A r₀` (phase within
the cutoff `A`, no lattice vector shorter than `r₀`) puts `d` among the classical enumeration's
candidates (`Recover.eh_recoverable_listed`), as GidneyEkera2021's recovery does.

## The bound

`recEv A r₀ u` is that event on the two frequency words. Its Ekerå–Håstad mass is at least `1 − ehTail`
(`idealMassOn_recEv_ge`, from `Normalization.recoverable_mass_ge`), and under the paper's Assumption 2
for it (`Assumption2On (recEv A r₀ u) u`, main.tex l.785-792: masking is an `S` chance of the shot
failing) the program's mass of it is at least every `b` whose root, with the readout gap of T7 and the
masked-state distance of T5, fits under `√((1 − S)(1 − ehTail))` (`progMassOn_recEv_ge`, with the margin
`RecMargin`). Nothing here is specific to a parameter point.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ResourceProof (gDefs)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)

/-- **The single-shot recoverable event** on the two frequency words `(j, k)`: the
Ekerå–Håstad recovery at `ℓ = my`, `m = mx − my`, phase cutoff `A` and separation `r₀`. -/
def recEv (A r₀ : Nat) (u : String → Nat) (j k : Nat) : Prop :=
  Recoverable (u "my") (u "mx" - u "my") (u "ehLogD") A r₀ j k

/-- **The recoverable event's Ekerå–Håstad mass is at least `1 − ehTail`.** -/
theorem idealMassOn_recEv_ge (u : String → Nat) (A r₀ : Nat) (h5 : 5 ≤ u "mx")
    (hmy : u "my" ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ (u "mx" - u "my"))
    (hd : u "ehLogD" < 2 ^ (u "mx" - u "my")) :
    1 - ehTail (u "my") (u "mx" - u "my") A r₀ ≤ idealMassOn (recEv A r₀ u) u := by
  have hw : u "my" + (u "mx" - u "my") = u "mx" := by omega
  have h := FormalRV.Shor.EkeraHastad.Normalization.recoverable_mass_ge (u "my")
    (u "mx" - u "my") (u "ehLogD") A r₀ (by omega) hA hr0 hr hd
  rw [hw] at h
  exact h

/-- The margin of a recoverable bound `b`: the readout gap and the masked-state distance fit
between `√b` and the root of `(1 − S)(1 − ehTail)`. -/
def RecMargin (A r₀ : Nat) (u : String → Nat) (b : ℝ) : Prop :=
  Real.sqrt b + readoutEta u + Real.sqrt (2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits") ≤
    Real.sqrt ((1 - maskShare u) * (1 - ehTail (u "my") (u "mx" - u "my") A r₀))

section top
variable (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top") (hTab : T.At c)
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hrb hTab hr

/-- **T9 for the recoverable event.** Under the parsed `requires`, the paper's Assumption 2
for the recoverable event and a margin, the program's mass of the recoverable event is at least
`b`. The readout gap of T7 is proved from the `requires` (`readoutGapOn_of_top`). -/
theorem progMassOn_recEv_ge (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : ℝ) (hb : RecMargin A r₀ u b) :
    b ≤ progMassOn (wordEv (recEv A r₀ u) u) T u := by
  obtain ⟨hm, -, hdb⟩ := analytic_top FL c u hu hr
  have hfloor := idealMassOn_recEv_ge u A r₀ h5 (by omega) hA hr0 hr' hdb
  exact progMassOn_ge_of_assumption2On FL c T u hu hrb hTab hr (recEv A r₀ u)
    (1 - ehTail (u "my") (u "mx" - u "my") A r₀) (by linarith) hfloor hFL hA2
    (readoutGapOn_of_top FL c u hu hr (by omega) (wordEv (recEv A r₀ u) u)) b hb

end top

#verify_clean idealMassOn_recEv_ge
#verify_clean progMassOn_recEv_ge

end FormalRV.Audit.Gidney2025.TopFramed
