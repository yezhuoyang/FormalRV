import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpOutput
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateAction
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue

/-!
# Cain–Xu modexp source-writer layout

This module states `Layout`, the layout facts beyond the input `Geometry` that the shared finite-register
action theorem needs to interpret Cain–Xu's arithmetic action through the source writer (exact register
width `2·bits + 1`, window cover and fit), and proves `Layout.family`: the layout holds at every spectator
word. All circuit action and finite-register arithmetic are reused.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CainXu2026.HoareModExpWriterAction

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareModExpInput
open ProgramProof (cxDefs)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedModExpWriters (familyValues)

/-- The additional layout facts required by the shared finite-register action theorem. -/
structure Layout (v : String → Nat) extends Geometry v : Prop where
  width_exact : registerWidth v = 2 * v "bits" + 1
  source_cover : v "bits" ≤ v "numWinMul" * v "wMul"
  source_fits : v "numWinMul" * v "wMul" ≤ registerWidth v

theorem Layout.family (v : String → Nat) (h : Layout v) (z e x y : Nat) :
    Layout (familyValues v z e x y) := by
  rcases h with ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩,h9,h10,h11⟩
  constructor
  · constructor
    · simpa [familyValues] using! h0
    · simpa [familyValues, registerWidth] using! h1
    · simpa [familyValues, registerWidth] using! h2
    · simpa [familyValues, registerWidth] using! h3
    · simpa [familyValues, registerWidth] using! h4
    · simpa [familyValues, zoneStop] using! h5
    · simpa [familyValues] using! h6
    · simpa [familyValues] using! h7
    · simpa [familyValues, recordStop] using! h8
  · simpa [familyValues, registerWidth] using! h9
  · simpa [familyValues] using! h10
  · simpa [familyValues, registerWidth] using! h11

#verify_clean Layout.family

end FormalRV.Audit.CainXu2026.HoareModExpWriterAction
