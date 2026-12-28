import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationWords

/-!
# The `requires` and layout of `gModExpIdealLoaded`

This module states the `requires` of the `gModExpIdealLoaded` gadget of `GE2021.prog` over values
(`MEGeom`), derives the `requires` of multiplication `m` at its record base (`me_mulGeom`), and the
layout the multiplication loop uses (`me_lay`).
-/

set_option autoImplicit false

/-! ### `gModExpIdealLoaded`: requires, lowering, parsed call, row action -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the requires, as stated, over the values -/
structure MEGeom (dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize : Nat) : Prop where
  hnM : 0 < nM
  hnW : 0 < nW
  hwE : 0 < wE
  hwM : 0 < wM
  hnWc : nW = ((bits + g - 1) / g * L + wM - 1) / wM
  hnwr : nW * wM ≤ (bits + g - 1) / g * (2 * L + 1)
  hpw : pb + (bits + g - 1) / g * (2 * L + 1) ≤ wb
  hwz : wb + (bits + g - 1) / g * (2 * L + 1) ≤ az
  hze : az + nW * lwS wE wM ≤ xw
  hxc : xw + nM * wE ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + nM * (2 * nW * laM (wE + wM) W) ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hL : 0 < L
  hgL : g ≤ L
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)
  hgb : g = bits
  hLb : L = bits
  hts : tSize = 2 ^ (wE + wM)

section MECall

variable {dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize : Nat}

/-- multiplication `m`'s requires, at its record base -/
theorem me_mulGeom (G : MEGeom dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize) {m : Nat}
    (hm : m < nM) :
    MulGeom dim W bits g L pb wb az xw m nW wE wM ctrl (cb + m * (2 * nW * laM (wE + wM) W)) := by
  have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
  have hkM : (m + 1) * (2 * nW * laM (wE + wM) W) ≤ nM * (2 * nW * laM (wE + wM) W) :=
    Nat.mul_le_mul_right _ hm
  have e1 : (m + 1) * wE = m * wE + wE := Nat.succ_mul m wE
  have e2 : (m + 1) * (2 * nW * laM (wE + wM) W) =
      m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W := Nat.succ_mul _ _
  have := G.hxc
  have := G.hcc
  have := G.hcbd
  exact ⟨G.hnW, G.hwM, G.hwE, G.hnWc, G.hnwr, G.hpw, G.hwz, G.hze, by omega, G.hcd, by omega,
    by omega, G.hb, G.hg, G.hL, G.hgL, G.hW, G.hWP, G.hgb, G.hLb⟩

theorem me_lay (G : MEGeom dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize) :
    MELay dim W bits pb wb az xw nM nW wE wM ctrl cb := by
  have hL := mul_lay (me_mulGeom G G.hnM) 0
  exact ⟨hL.hwE, hL.hwM, hL.hb, hL.hnwr, hL.hpw, hL.hwz, G.hze, G.hxc, G.hcc, G.hcbd⟩

end MECall

#verify_clean me_mulGeom

end FormalRV.Audit.SharedGadgets.FullState
