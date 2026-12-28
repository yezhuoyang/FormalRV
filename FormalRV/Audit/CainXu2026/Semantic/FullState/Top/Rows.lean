import FormalRV.Audit.CainXu2026.Semantic.FullState.Readout.ExpMeasure
import FormalRV.Audit.CainXu2026.Semantic.Composition.FrameInEnsures
import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareReadoutEvent
import FormalRV.Audit.CainXu2026.Semantic.Composition.HoareFinalCleanup
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpTables
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInputLayout
import FormalRV.Audit.CainXu2026.Semantic.Preparation.HoarePreparationRequires
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTRequires
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTAdmission
import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareSuccessConditions
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Contracts.HoareArithmeticAdmission
import FormalRV.Audit.CainXu2026.Semantic.Contracts.HoareTerminalAdmission
import FormalRV.Audit.CainXu2026.Semantic.Contracts.HoareReferenceValidity
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareFourierReference
import FormalRV.Audit.CainXu2026.Semantic.Bindings.HoareLayout
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Coset
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareCoherentPrepRows

/-!
# Cain–Xu top-level statements' rows, read as actions

This module reads the rows of Cain–Xu's top-level statements as actions: `coset_rowAction` is the
`cosetPrepFromZero` row's pair action, and `iqx_rowAction` the `cxIQFT` row's, with the parameters
`iqxBinds` and the `requires` conjuncts from the layout facts (`iqx_req`). `Names` builds on it.
-/

set_option autoImplicit false

/-! ## The top-level statements' rows, read as actions

`cosetPrepFromZero` and `cxIQFT` enter the top-level composition through their rows only: the
row with its `requires` (encoded from layout facts) gives the command's action. -/

namespace FormalRV.Audit.CainXu2026.CxCoset

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (prepZeroN cosetP CosetGeom)
open FormalRV.Audit.Shared.FullState (hadS)

/-- the `cosetPrepFromZero` row's pair action, read from the row alone -/
theorem coset_rowAction (F dim bits cm N Ninv k reg acc add : Nat) (c : Ctx)
    (hc : Binds c (cosetBinds "kOff" dim bits cm N Ninv k reg acc add))
    (G : CosetGeom dim bits cm N Ninv k reg acc add) (C : BaseCom dim)
    (hrow : Block sCoset FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 5) c dim C) :
    PairAction C (fun z ↦ prepZeroN bits reg acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) :=
  pairAction_of_blockK sCoset FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 5) dim c C
    cosetP _ _ _ sCoset_binders sCoset_assumes sCoset_ensures (hc.get "dim" dim)
    (fun g z ↦ by
      have h := hc.word (by simp) g z
      have := cosetP_value cx_coset_lk (F + 1) _ (h.get "bits" bits) (h.get "regBase" reg)
        (h.get "accBase" acc) (h.get "addBase" add) (wordVar c g z)
      rwa [show F + 1 + 4 = F + 5 by omega] at this)
    (coset_Q "kOff" (by decide) (by decide) cx_coset_lk F c hc)
    (coset_Qw "kOff" (by decide) F c hc)
    (fun g ↦ coset_req "kOff" sCoset sCoset_requires (F + 5) _ (hc.amp g) G) hrow

#verify_clean coset_rowAction

end FormalRV.Audit.CainXu2026.CxCoset

namespace FormalRV.Audit.CainXu2026.IQFT

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (lwS)
open FormalRV.Audit.GidneyEkera2021.FullState (maNZ_valueD)
open FormalRV.Audit.SharedGadgets.IQFTBit (IQFTParS iqfs_encode iqfs_rowAct)

/-- `cxIQFT`'s parameters -/
abbrev iqxBinds (dim w E nE nA bits g L wM nW anz az : Nat) : List (String × Nat) :=
  [("dim", dim), ("wExp", w), ("expWire", E), ("nE", nE), ("nA", nA), ("bits", bits),
    ("gSep", g), ("pieceLen", L), ("wMul", wM), ("numWinMul", nW), ("anzBase", anz),
    ("addrZone", az)]

theorem iqx_par {c : Ctx} {dim w E nE nA bits g L wM nW anz az : Nat}
    (hc : Binds c (iqxBinds dim w E nE nA bits g L wM nW anz az)) : IQFTParS c E nE nA :=
  ⟨hc.get "expWire" E, hc.get "nE" nE, hc.get "nA" nA⟩

/-- the ten conjuncts, from the layout facts -/
theorem iqx_req (F : Nat) (c : Ctx) {dim w E nE nA bits g L wM nW anz az : Nat}
    (hc : Binds c (iqxBinds dim w E nE nA bits g L wM nW anz az))
    (h1 : 0 < nA) (h2 : nA < nE) (h3 : nE - nA ≤ nA) (h4 : E + nE ≤ dim)
    (hnW : 0 < nW) (hg : 0 < g) (hL : 2 < L)
    (hgL : g ≤ L) (haz : anz + (bits + g - 1) / g * (2 * L + 1) ≤ az)
    (hze : az + nW * lwS w wM ≤ E) :
    SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c sIQFT.requires := by
  obtain ⟨e1, e2, e3, e4⟩ :=
    iqfs_encode (de := FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs) (fu := F + 3) (iqx_par hc)
      (hc.get "dim" dim) h1 h2 h3 h4
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c s x hs
  have hrw := regWidth_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_regWidth_lookup
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_pieceCount_lookup
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_ceilDiv_lookup F c _ _ _ bits g L
    (valN_var _ _ _ _ _ (hc.get "bits" bits))
    (valN_var _ _ _ _ _ (hc.get "gSep" g)) (valN_var _ _ _ _ _ (hc.get "pieceLen" L)) hg
  exact ⟨e1, e2, e3,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "numWinMul" nW)) hnW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "gSep" g)) hg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ (hc.get "pieceLen" L)) hL,
    holds_le _ _ _ _ _ _ _ (v _ _ (hc.get "gSep" g)) (v _ _ (hc.get "pieceLen" L)) hgL,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (hc.get "anzBase" anz)) hrw)
      (v _ _ (hc.get "addrZone" az)) haz,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (hc.get "addrZone" az))
      (maNZ_valueD _ LookupAddLoaded.cx_lwBuild F c (hc.get "numWinMul" nW) (hc.get "wExp" w)
        (hc.get "wMul" wM)))
      (v _ _ (hc.get "expWire" E)) hze, e4⟩

/-- the `cxIQFT` row's pair action, read from the row alone -/
theorem iqx_rowAction (F dim w E nE nA bits g L wM nW anz az : Nat) (c : Ctx)
    (hc : Binds c (iqxBinds dim w E nE nA bits g L wM nW anz az))
    (h1 : 0 < nA) (h2 : nA < nE) (h3 : nE - nA ≤ nA) (h4 : E + nE ≤ dim)
    (hnW : 0 < nW) (hg : 0 < g) (hL : 2 < L)
    (hgL : g ≤ L) (haz : anz + (bits + g - 1) / g * (2 * L + 1) ≤ az)
    (hze : az + nW * lwS w wM ≤ E) (C : BaseCom dim)
    (hrow : Block sIQFT FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c dim C) :
    PairAction C id (SharedGadgets.IQFT.iqftState dim E 1 nA nE) :=
  iqfs_rowAct cx_iqr_lk sIQFT sIQFT_binders sIQFT_assumes sIQFT_ensures F dim E nE nA c
    (iqx_par hc) (hc.get "dim" dim) h2
    (fun a ↦ iqx_req F _ (hc.amp a) h1 h2 h3 h4 hnW hg hL hgL haz hze) C hrow

#verify_clean iqx_req
#verify_clean iqx_rowAction

end FormalRV.Audit.CainXu2026.IQFT
