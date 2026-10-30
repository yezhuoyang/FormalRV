import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords

/-!
# The `requires` and layout of `gLaRwAtLoaded`

This module states the `requires` of the `gLaRwAtLoaded` gadget of `GE2021.prog` over values (`LWGeom`)
and derives from it the layout the five-row chain uses (`lw_lay`): the lookup-output area right after
the target's pieces.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gLaRwAtLoaded`: requires, lowering, parsed call, row action -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (copyWindowN)
open GEWordContract
open Matrix

/-- the requires, as stated, over the values -/
structure LWGeom (dim W bits g L sb tg az eb ew k ctrl cb wE wM : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hkw : (k + 1) * wM ≤ (bits + g - 1) / g * (2 * L + 1)
  hst : sb + (bits + g - 1) / g * (2 * L + 1) ≤ tg ∨ tg + (bits + g - 1) / g * (2 * L + 1) ≤ sb
  hdisj : ∀ i, i < wM → ∀ j, j < wM → sb + k * wM + i ≠ az + wE + j
  hze : az + lwS wE wM ≤ eb + ew * wE
  hec : eb + (ew + 1) * wE ≤ ctrl
  htz : tg + (bits + g - 1) / g * (2 * L + 1) ≤ az
  hsz : sb + (bits + g - 1) / g * (2 * L + 1) ≤ az
  hzc : az + lwS wE wM ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + laM (wE + wM) W ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hL : 0 < L
  hgL : g ≤ L
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)
  hgb : g = bits
  hLb : L = bits

/-- the layout the chain uses: the lookup-output area right after the target's pieces -/
theorem lw_lay {dim W bits g L sb tg az eb ew k ctrl cb wE wM : Nat}
    (G : LWGeom dim W bits g L sb tg az eb ew k ctrl cb wE wM) :
    LWLay dim W g L ((bits + g - 1) / g) tg (tg + (bits + g - 1) / g * L) az
      ctrl cb eb ew sb k wE wM := by
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have e1 : (ew + 1) * wE = ew * wE + wE := by ring
  have e2 : (k + 1) * wM = k * wM + wM := by ring
  have := G.hkw
  have := G.hst
  have := G.hze
  have := G.hec
  have := G.htz
  have := G.hsz
  have := G.hzc
  have e3 : (bits + g - 1) / g * (2 * L + 1) =
      (bits + g - 1) / g * L + (bits + g - 1) / g * (L + 1) := by ring
  refine ⟨G.hwE, G.hwM, ⟨G.hg, G.hL, by have := G.hwE; have := G.hwM; omega, G.hW, G.hgL, G.hWP,
    le_rfl, by omega, by omega, by omega, by omega, by omega, G.hcc, G.hcbd⟩, G.hze, by omega,
    by omega, by omega, by omega⟩

#verify_clean lw_lay

end GEFullStatePilot
