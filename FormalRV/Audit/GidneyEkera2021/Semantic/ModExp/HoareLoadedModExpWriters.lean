import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateSource
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateAction
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExpWriters

/-!
# The outer modular-exponentiation quantum assertions as a finite family

This module reads the outer modular-exponentiation quantum assertions of the source, with all complex
amplitudes, both arithmetic words, the full exponent word and correlated spectators, through the common
finite-family writer envelope. `familyKet` and `familyContext` are the parsed family and its context,
`familyKet_toVec` evaluates it, and `familyKet_density` shows it denotes the coherent density family
`writerFamily`. The band endpoints (`pEnd`, `zoneEnd`, `recordEnd`), the writer values
(`sourceWriter`, `normalValue`) and the decoded `Layout` with `Layout.family` give its normal form.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExpWriters`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpWriters

open scoped BigOperators
open Matrix
open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open ResourceProof (geDefs geModExpReq)

#verify_clean amplitude_value
#verify_clean familyKet_toVec
#verify_clean familyKet_density

/-- A derived numeric normal form for the ordered source tensor. -/
private def tensorValue (fresh : Bool)
    (dim pb pe wb we az ze eb ee ct cb re z e p w q : Nat) : Bool :=
      if re ≤ q ∧ q < dim then z.testBit q else
      if fresh && decide (cb ≤ q ∧ q < re) then false else
      if ct + 1 ≤ q ∧ q < cb then z.testBit q else
      if q = ct then true else
      if ee ≤ q ∧ q < ct then z.testBit q else
      if eb ≤ q ∧ q < ee then e.testBit (q - eb) else
      if ze ≤ q ∧ q < eb then z.testBit q else
      if az ≤ q ∧ q < ze then false else
      if we ≤ q ∧ q < az then z.testBit q else
      if wb ≤ q ∧ q < we then w.testBit (q - wb) else
      if pe ≤ q ∧ q < wb then z.testBit q else
      if pb ≤ q ∧ q < pe then p.testBit (q - pb) else
      if q < pb then z.testBit q else false

private def normalValue (v : String → Nat) (p w : Nat) (fresh : Bool) (q : Nat) : Bool :=
  tensorValue fresh (v "dim") (v "pBase") (v "pBase" + (2 * v "bits" + 1))
    (v "wBase") (v "wBase" + (2 * v "bits" + 1)) (v "addrZone") (zoneStop v)
    (v "expWire") (exponentStop v) (v "ctrl") (v "cb") (recordStop v)
    (v "z") (v "e") p w q

/-- This equality concerns basisOf with zero background only. The fresh record
leaf remains essential in the input assertion's projector/ownership meaning. -/
private theorem normalValue_fresh (v : String → Nat) (h : Layout v) (p w q : Nat) :
    normalValue v p w true q = normalValue v p w false q := by
  rcases h with ⟨hn, hg, hp, hcover, hfit, hpw, hwz, hze, hec, hcr, hdim⟩
  have hz : v "addrZone" ≤ zoneStop v := by simp [zoneStop]
  have he : v "expWire" ≤ exponentStop v := by simp [exponentStop]
  have hr : v "cb" ≤ recordStop v := by simp [recordStop]
  unfold normalValue tensorValue
  simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, decide_eq_true_eq]
  by_cases hrec : v "cb" ≤ q ∧ q < recordStop v
  · have hlast : ¬ (recordStop v ≤ q ∧ q < v "dim") := by omega
    simp only [ite_eq_right hlast, ite_eq_left hrec]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [ite_eq_right hrec]

private theorem normalValue_nondata (v : String → Nat) (h : Layout v)
    (p w p' w' q : Nat)
    (hp : ¬ (v "pBase" ≤ q ∧ q < v "pBase" + (2 * v "bits" + 1)))
    (hw : ¬ (v "wBase" ≤ q ∧ q < v "wBase" + (2 * v "bits" + 1))) :
    normalValue v p w true q = normalValue v p' w' false q := by
  rw [normalValue_fresh v h p w q]
  simp only [normalValue, tensorValue, hp, hw, ite_false]

#verify_clean normalValue_fresh
#verify_clean normalValue_nondata
#verify_clean family_lookup
#verify_clean Layout.family

end FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpWriters
