import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddWords

/-!
# The `requires` and layout of `gMultiplicationRwLoaded`

This module states the `requires` of the multiplication `gMultiplicationRwLoaded` over values
(`MulGeom`), derives pass `p`'s `requires` at its record base (`mul_maGeom`) and the
multiplication's layout (`mul_lay`). It also proves `WordContract.Binds.push`: a binder in front
of a context binds one more parameter.
-/

set_option autoImplicit false

/-! ### `gMultiplicationRwLoaded`: requires, lowering, parsed call, row action -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- a binder in front of a context binds one more parameter -/
theorem _root_.FormalRV.Audit.SharedGadgets.WordContract.Binds.push {c : Ctx}
    {xs : List (String × Nat)} (h : Binds c xs)
    (v : String) (x : Nat)
    (hv : ∀ p ∈ xs, p.1 ≠ v) : Binds (c.withVar v (x : ℂ)) ((v, x) :: xs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact lookupVar_withVar_shadows _ _ _
  · exact (h.bind v hv (x : ℂ)) q hq'

/-- the requires, as stated, over the values -/
structure MulGeom (dim W bits g L pb wb az eb ew nW wE wM ctrl cb : Nat) : Prop where
  hnW : 0 < nW
  hwM : 0 < wM
  hwE : 0 < wE
  hnWc : nW = ((bits + g - 1) / g * L + wM - 1) / wM
  hnwr : nW * wM ≤ (bits + g - 1) / g * (2 * L + 1)
  hpw : pb + (bits + g - 1) / g * (2 * L + 1) ≤ wb
  hwz : wb + (bits + g - 1) / g * (2 * L + 1) ≤ az
  hze : az + nW * lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + 2 * nW * laM (wE + wM) W ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hL : 0 < L
  hgL : g ≤ L
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)
  hgb : g = bits
  hLb : L = bits

section MulCall

variable {dim W bits g L pb wb az eb ew nW wE wM ctrl cb : Nat}

/-- pass `p`'s requires, at its record base `cbp` -/
theorem mul_maGeom (G : MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb) {p : Nat}
    (hp : p < 2) {cbp : Nat} (h1 : cb ≤ cbp) (h2 : cbp + nW * laM (wE + wM) W ≤ dim) :
    MAGeom dim W bits g L pb wb az eb ew p nW wE wM ctrl cbp :=
  ⟨G.hnW, G.hwM, G.hwE, hp, G.hnWc, G.hnwr, G.hpw, G.hwz, G.hze, G.hec, G.hcd,
    by have := G.hcc; omega, h2, G.hb, G.hg, G.hL, G.hgL, G.hW, G.hWP, G.hgb, G.hLb⟩

theorem mul_lay (G : MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb) (m : Nat) :
    MulLay dim W bits pb wb (pb + ((m + 0 + 1) % 2) * (wb - pb)) (pb + ((m + 0) % 2) * (wb - pb))
      az eb ew m nW wE wM ctrl cb := by
  have hL := (ma_lay (mul_maGeom G (p := 0) (by norm_num) le_rfl (by
    have := G.hcbd
    have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
    omega)) m)
  refine ⟨hL.hwE, hL.hwM, hL.hb, hL.hnwr, hL.hpw, hL.hwz, hL.hze, hL.hec, hL.hcc, G.hcbd, ?_⟩
  have hpw := hL.hpw
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h0 : (m + 0) % 2 = 0 := by omega
    have h1 : (m + 0 + 1) % 2 = 1 := by omega
    rw [h0, h1]
    left
    exact ⟨h, by omega, by omega⟩
  · have h0 : (m + 0) % 2 = 1 := by omega
    have h1 : (m + 0 + 1) % 2 = 0 := by omega
    rw [h0, h1]
    right
    exact ⟨h, by omega, by omega⟩

end MulCall

#verify_clean mul_lay

end FormalRV.Audit.SharedGadgets.FullState
