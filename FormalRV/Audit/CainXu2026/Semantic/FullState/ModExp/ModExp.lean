import FormalRV.Audit.CainXu2026.Semantic.FullState.ModExp.Multiplication
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplyAddRow

/-!
# Cain–Xu `cxModExp`: the multiplications in sequence

This module proves the full-state row of `cxModExp` from its multiplications' rows only. It states
the spec (`mex_binders`, `mex_assumes`, `mex_ensures`), checks that Cain–Xu's table agrees with
GE2021's on the modexp words' defines (`cx_meBuild`), decodes and encodes the `requires`
(`mex_geom`, `mex_req`), carries the clear band through the multiplications (`mex_anz`) and lowers
the call (`mex_lower`). It evaluates Cain–Xu's one-piece modular exponentiation state (`stateLow`,
`stateHigh`, `step_value`, `state_value`, `mex_st_value`, `mex_post_value`) and proves the row
`mex_parsedCall` and its marginal action `mex_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `cxModExp`: the multiplications in sequence

GE2021's `gModExpIdealLoaded` with the runway adder's ancilla band clear on every word, the
exponent register read through `eBase`. Its row is GE2021's `me_chainV` at the precomposition
`v = clear anzBase`, each multiplication entering through `mulx_rowAction`. -/

namespace FormalRV.Audit.CainXu2026.ModExp

open FormalRV.Audit.CainXu2026 FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (MEGeom me_lay me_mulGeom lwS laM maPreN maClrN mulQN
  meStN meQN mePreEc meQEc meHI meBindsC maW_value me_chainV me_adm me_step me_fI me_fO maO_value
  maO_reads UNLTable readsAt_add meBuild bandFrame_setRegN BandFrame)
open FormalRV.Audit.GidneyEkera2021.FullState (mePreEc_valueD meHI_valueCD maNZ_valueD tbar_decode
  tbar_encode)
open FormalRV.Audit.SharedGadgets.FullState.BandFrame (comp)
open FormalRV.Audit.CainXu2026.CxFullLeaves
  (new_regWidth_lookup new_pieceCount_lookup new_ceilDiv_lookup)
open FormalRV.Audit.CainXu2026.LookupAddLoaded (cx_lwBuild)
open FormalRV.Audit.CainXu2026.CxFullLeaves (fuel_cast)
open FormalRV.Audit.CainXu2026.LookupAdd (anzE anzBinds anzE_value)
open FormalRV.Audit.CainXu2026.MultiplyAdd (MaFacts cxStrN cxStr_eq cx_setReg_lookup)
open FormalRV.Audit.CainXu2026.Multiplication (mulxBinds)
open FormalRV.Audit.SharedGadgets.HoareLoadedStateValue (stepN stateN mulPN mulWN)
open FormalRV.Audit.GidneyEkera2021.FullState (maClrEc_valueD new_getReg_lookup new_setReg_lookup)
open FormalRV.Audit.SharedGadgets.FullState (maClrEc maNZE meStEc meNRE lwWE meSN)
open Matrix

/-! ### The spec -/

qparmspec_def sMEx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxModExp"

theorem mex_binders : sMEx.binders = [("α", none)] := rfl
theorem mex_assumes : sMEx.assumes = some { ket := fullKet (mePreEc "ctrlIdx" anzE) } := rfl
theorem mex_ensures :
    sMEx.ensures = some { ket := gapKet (.var "cb") meHI (meQEc "ctrlIdx" "eBase" anzE) } := rfl

abbrev mexBinds (dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("lg", lg), ("pBase", pb), ("wBase", wb), ("anzBase", anz),
    ("addrZone", az), ("eBase", xw), ("numMults", nM), ("numWinMul", nW), ("tSize", tSize),
    ("ctrlIdx", ctrl), ("cb", cb)]

/-! ### The define table

The row is proved at CainXu's own table `cxNewDefs`, whose `regWidth` is its own. The words' other
defines are GE2021's (`meBuild`), so GE2021's value lemmas, stated over any table agreeing with
GE2021's on them, apply at `cxNewDefs` through `cx_meBuild`. The post word also reads CainXu's
one-piece `geModState` and `geModStep`, evaluated below. -/

/-- CainXu's table agrees with GE2021's on the mod-exp words' defines -/
theorem cx_meBuild : DefAgreeOn FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs meBuild := by
  intro nm hnm
  rcases List.mem_append.mp hnm with h | h
  · exact cx_lwBuild nm h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; rfl

/-! ### The requires, decoded and encoded -/

section Req

variable {dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb : Nat}

theorem mex_geom (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (mexBinds dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c sMEx.requires) :
    MEGeom dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize ∧
      (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
        T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
          T tb) ∧
      MaFacts wE wM bits g L lg wb anz az := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hfit, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (meBindsC "ctrlIdx" "eBase" dim wE wM W bits g L pb wb az xw nM nW tSize ctrl
    cb) := hc.mono (by simp)
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h16
  have hwM := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) h4
  have hrw := regWidth_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_regWidth_lookup
    new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have hpc := pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    new_pieceCount_lookup new_ceilDiv_lookup
    (F + 3) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _) hg
  have hcd := ceilDiv_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_ceilDiv_lookup
    (F + 5) c _ _ _ wM
    (evalF_mul_nat _ _ _ _ _ _ _ hpc (v _ _ _ (hc.get "pieceLen" L) _))
    (v _ _ _ (hc.get "wMul" wM) _) hwM
  have hnv := v _ _ _ (hc.get "numWinMul" nW)
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 6)
  have vp := valN_pow FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c _ _ 2 lg
    (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "lg" lg) _)
  have h8' := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _)
    hrw) (v _ _ _ (hc.get "anzBase" anz) _) h8
  have h9' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _)
    hrw) (v _ _ _ (hc.get "addrZone" az) _) h9
  have hL2 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vL h17
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "numMults" nM) _) h1,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) h2,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) h3, hwM,
    eq_of_holds _ _ _ _ _ _ _ (hnv _) hcd h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (hnv _) (v _ _ _ (hc.get "wMul" wM) _))
      hrw h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) h7,
    by omega,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _)
      (maNZ_valueD _ cx_lwBuild (F + 3) c (hc.get "numWinMul" nW) (hc.get "wExp" wE)
        (hc.get "wMul" wM)))
      (v _ _ _ (hc.get "eBase" xw) _) h10,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" xw) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "numMults" nM) _)
      (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrlIdx" ctrl) _) h11,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      h12,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _)
      h13,
    le_of_holds _ _ _ _ _ _ _ (meHI_valueCD _ cx_meBuild F c hs) (v _ _ _ (hc.get "dim" dim) _) h14,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h15, hg,
    by omega, le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL h18,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h21,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_pieceCount_lookup
        new_ceilDiv_lookup
          (F + 4) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _)
          hg)) h22,
    eq_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "bits" bits) _) h23,
    eq_of_holds _ _ _ _ _ _ _ vL (v _ _ _ (hc.get "bits" bits) _) h24,
    eq_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "tSize" tSize) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hc.get "wExp" wE)
        (hc.get "wMul" wM) _ _)) h25⟩, ?_, ?_,
    hL2, le_of_holds _ _ _ _ _ _ _ vp vL h19,
    lt_of_holds _ _ _ _ _ _ _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) h20,
      h8', h9',
    le_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "wExp" wE) _) (v _ _ _ (hc.get "wMul" wM) _)) (evalF_lit_any _ _ _ _)))
      (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) hrw hfit⟩
  · intro m hm p hp k hk a ha
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    have e26 := h26 m (by rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)]; exact hm) p
      (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
      (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6)
        (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    have hx := (e26 a (by rw [hwv]; exact ha)).2
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6)
        ((((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a"
          (a : ℂ)) (.idx "T" (FormalRV.Audit.SharedGadgets.FullState.maOE.add (.var "a"))) =
          ((T (((2 * m + p) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := p) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact lt_of_holds _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx
  · intro m hm p hp k hk
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact tbar_decode (F + 2)
      (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
      (hck.get "W" W) (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide)
        (by decide) (by decide) (by decide))
      (maO_reads (m := m) (pass := p) (nW := nW) (tSize := tSize) _
        (hcp.mono (by simp)) k) harrT harr
      ((LookupAdd.cx_pfHolds (F + 6) _ _ (by simp [SProp'.appsOf, SExpr.appsOf,
        FormalRV.Audit.SharedGadgets.FullState.tbarLaw, FormalRV.Audit.SharedGadgets.FullState.maOE,
        FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).mpr
        (h27 m (by rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)]; exact hm) p
          (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
          (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)))

/-- the requires, from the layout and table facts: `mex_geom`'s converse -/
theorem mex_req (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (mexBinds dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : MEGeom dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize)
    (hTW : ∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
        T tb)
    (hR : MaFacts wE wM bits g L lg wb anz az) :
    SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c sMEx.requires := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (meBindsC "ctrlIdx" "eBase" dim wE wM W bits g L pb wb az xw nM nW tSize ctrl
    cb) := hc.mono (by simp)
  obtain ⟨hL2, hlo, hhi, h8', h9', hfit⟩ := hR
  have hrw := regWidth_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_regWidth_lookup
    new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hg
  have hpc := pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    new_pieceCount_lookup new_ceilDiv_lookup
    (F + 3) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _) G.hg
  have hcd := ceilDiv_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_ceilDiv_lookup
    (F + 5) c _ _ _ wM
    (evalF_mul_nat _ _ _ _ _ _ _ hpc (v _ _ _ (hc.get "pieceLen" L) _))
    (v _ _ _ (hc.get "wMul" wM) _) G.hwM
  have hnv := v _ _ _ (hc.get "numWinMul" nW)
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 6)
  have vp := valN_pow FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c _ _ 2 lg
    (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "lg" lg) _)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "numMults" nM) _) G.hnM,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) G.hnW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) G.hwE,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) G.hwM,
    holds_eq _ _ _ _ _ _ _ (hnv _) hcd G.hnWc,
    holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (hnv _) (v _ _ _ (hc.get "wMul" wM) _))
      hrw G.hnwr,
    holds_le _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "wExp" wE) _) (v _ _ _ (hc.get "wMul" wM) _)) (evalF_lit_any _ _ _ _)))
      (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) hrw hfit,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) G.hpw,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _) hrw)
      (v _ _ _ (hc.get "anzBase" anz) _) h8',
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _) hrw)
      (v _ _ _ (hc.get "addrZone" az) _) h9',
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _)
      (maNZ_valueD _ cx_lwBuild (F + 3) c (hc.get "numWinMul" nW) (hc.get "wExp" wE)
        (hc.get "wMul" wM)))
      (v _ _ _ (hc.get "eBase" xw) _) G.hze,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" xw) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "numMults" nM) _)
      (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrlIdx" ctrl) _) G.hxc,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      G.hcd,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _)
      G.hcc,
    holds_le _ _ _ _ _ _ _ (meHI_valueCD _ cx_meBuild F c hs) (v _ _ _ (hc.get "dim" dim) _) G.hcbd,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) G.hg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vL hL2,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL G.hgL,
    holds_le _ _ _ _ _ _ _ vp vL hlo,
    holds_lt _ _ _ _ _ _ _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) hhi,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_pieceCount_lookup
        new_ceilDiv_lookup
          (F + 4) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _)
          G.hg)) G.hWP,
    holds_eq _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "bits" bits) _) G.hgb,
    holds_eq _ _ _ _ _ _ _ vL (v _ _ _ (hc.get "bits" bits) _) G.hLb,
    holds_eq _ _ _ _ _ _ _ (v _ _ _ (hc.get "tSize" tSize) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hc.get "wExp" wE)
        (hc.get "wMul" wM) _ _)) G.hts, ?_, ?_⟩
  · intro m hm p hp k hk a ha
    rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)] at hm
    rw [valN_toN (evalF_lit_any _ _ _ _)] at hp
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6)
        (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    rw [hwv] at ha
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6)
        ((((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a"
          (a : ℂ)) (.idx "T" (FormalRV.Audit.SharedGadgets.FullState.maOE.add (.var "a"))) =
          ((T (((2 * m + p) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := p) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact ⟨holds_le _ _ _ _ _ 0 _ (evalF_lit_any _ _ _ _) hidx (Nat.zero_le _),
      holds_lt _ _ _ _ _ _ _ hidx
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _))
        (hTW m hm p hp k hk a ha)⟩
  · intro m hm p hp k hk
    rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)] at hm
    rw [valN_toN (evalF_lit_any _ _ _ _)] at hp
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact (LookupAdd.cx_pfHolds (F + 6) _ _ (by simp [SProp'.appsOf, SExpr.appsOf,
      FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).mp (tbar_encode (F + 2)
      (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
      (hck.get "W" W) (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide)
        (by decide) (by decide) (by decide))
      (maO_reads (m := m) (pass := p) (nW := nW) (tSize := tSize) _
        (hcp.mono (by simp)) k) harrT harr (hTab m hm p hp k hk))

end Req

/-! ### The clear band through the multiplications -/

theorem mex_anz {dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize anz : Nat}
    {T : Nat → Nat} (G : MEGeom dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize)
    (h8 : wb + (bits + g - 1) / g * (2 * L + 1) ≤ anz)
    (h9 : anz + (bits + g - 1) / g * (2 * L + 1) ≤ az) (r z : Nat) :
    setRegN (meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw
        nM wE wM nW tSize r (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) anz
        ((bits + g - 1) / g * (2 * L + 1)) 0 =
      meStN T bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) xw nM wE
        wM nW tSize r (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) := by
  have hR := FullState.ma_R (FullState.mul_maGeom (me_mulGeom G G.hnM) (p := 0)
    (by norm_num) le_rfl (by
      have := (me_mulGeom G G.hnM).hcbd
      have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
      omega))
  have hze := G.hze
  have hxc := G.hxc
  have hcc := G.hcc
  have hpw := G.hpw
  apply setRegN_zero_self
  intro S hS
  simp (disch := omega) only [meStN, maPreN, maClrN, testBit_setRegN_out, testBit_setRegN_in,
    Nat.zero_testBit]

/-! ### The lowering -/

theorem mex_lower (dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb G : Nat)
    (aenv : ArrEnv) (env venv : VarEnv) (Cm : Nat → BaseCom dim)
    (hC : ∀ s, (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 41) (("m", 0 + s) :: env)
      (Circ.call "cxMultiplication"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit xw, .lit (0 + s), .lit (0 + s), .lit nW, .lit tSize, .lit ctrl,
          .lit (cb + (0 + s) * (2 * nW * cxStrN wE wM W))] MapExpr.idM)).toBaseCom aenv dim venv
        0 = some (Cm s)) :
    (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 43) env
      (Circ.call "cxModExp"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit xw, .lit nM, .lit nW, .lit tSize, .lit ctrl, .lit cb]
        MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some ((List.range nM).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip) := by
  have he : elabAt cxGadgets aenv (G + 6 * (wE + wM) + 43) env
      (Circ.call "cxModExp"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit xw, .lit nM, .lit nW, .lit tSize, .lit ctrl, .lit cb] MapExpr.idM) =
      FormalRV.QParam.unrollAsc (fun s ↦ elabAt cxGadgets aenv (G + 6 * (wE + wM) + 41)
        (("m", 0 + s) :: env) (Circ.call "cxMultiplication"
          [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb,
            .lit anz, .lit az, .lit xw, .lit (0 + s), .lit (0 + s), .lit nW, .lit tSize, .lit ctrl,
            .lit (cb + (0 + s) * (2 * nW * cxStrN wE wM W))] MapExpr.idM)) (nM - 0) := rfl
  rw [he, Nat.sub_zero]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ Cm hC nM

/-! ### CainXu's one-piece modular exponentiation state -/

private def stateLow : SExpr := .mod (.var "state") (.pow (.lit 2) (.var "bits"))
private def stateHigh : SExpr := .fdiv (.var "state") (.pow (.lit 2) (.var "bits"))
private def exponentWindow : SExpr :=
  .mod (.shr (.var "e") (.mul (.var "m") (.var "wExp")))
    (.pow (.lit 2) (.var "wExp"))
private def stepArgs : List SExpr := [.var "bits", .var "wExp", .var "wMul",
  stateLow, stateHigh, exponentWindow, .var "m", .var "numWinMul", .var "tSize"]
private def stepBody : SExpr := .add (.app "geMulP" stepArgs)
  (.mul (.pow (.lit 2) (.var "bits")) (.app "geMulW" stepArgs))

private def stepCtx (c : Ctx) (n we wm state e m count ts : Nat) : Ctx :=
  { c with vars := [("bits", (n : ℂ)), ("wExp", (we : ℂ)), ("wMul", (wm : ℂ)),
    ("state", (state : ℂ)), ("e", (e : ℂ)), ("m", (m : ℂ)),
    ("numWinMul", (count : ℂ)), ("tSize", (ts : ℂ))] ++ c.vars }

private theorem step_body_value (F : Nat) (c : Ctx) (n we wm state e m count ts : Nat)
    (T : Nat → Nat) (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3)
    (stepCtx c n we wm state e m count ts) stepBody = (stepN n we wm state e m count ts T : ℂ) := by
  let c' := stepCtx c n we wm state e m count ts
  have hv (f : Nat) (s : String) (v : Nat) (h : c'.lookupVar s = (v : ℂ)) :=
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' s v h
  have hpow (f : Nat) :
      SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c'
      (.pow (.lit 2) (.var "bits")) = ((2 ^ n : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _)
      (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
  have hp : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c' stateLow =
    ((state % 2 ^ n : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ state (2 ^ n)
      (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar])) (hpow _) (Nat.two_pow_pos _)
  have hw : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c' stateHigh =
    ((state / 2 ^ n : Nat) : ℂ) :=
    valN_fdiv _ _ _ _ _ state (2 ^ n)
      (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar])) (hpow _) (Nat.two_pow_pos _)
  have he : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c' exponentWindow =
      ((((e >>> (m * we)) % 2 ^ we) : Nat) : ℂ) := by
    apply valN_mod
    · simpa only [Nat.shiftRight_eq_div_pow] using
        valN_shr FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c' (.var "e")
        (.mul (.var "m") (.var "wExp")) e (m * we)
          (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
          (evalF_mul_nat _ _ _ _ _ m we
            (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
            (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar])))
    · exact valN_pow _ _ _ _ _ 2 we (evalF_lit_any _ _ _ _)
        (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
    · exact Nat.two_pow_pos _
  have hm := Multiplication.multiplication_value F c' (.var "bits") (.var "wExp") (.var "wMul")
    stateLow stateHigh exponentWindow (.var "m") (.var "numWinMul") (.var "tSize")
    n we wm (state % 2 ^ n) (state / 2 ^ n) ((e >>> (m * we)) % 2 ^ we) m count ts T
    (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
    (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
    (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar])) hp hw he
    (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
    (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar]))
    (hv _ _ _ (by simp [c', stepCtx, Ctx.lookupVar])) hT
  exact evalF_add_nat _ _ _ _ _ _ _ hm.1 (evalF_mul_nat _ _ _ _ _ _ _ (hpow _) hm.2)

theorem step_lookup :
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs.find? (fun p ↦ p.1 == "geModStep") = some ("geModStep",
    { params := ["bits", "wExp", "wMul", "state", "e", "m", "numWinMul", "tSize"]
      body := stepBody }) := rfl

/-- One outer step adds one application level to its two-pass expressions. -/
theorem step_value (F : Nat) (c : Ctx) (N WE WM V E M C S : SExpr)
    (n we wm state e m count ts : Nat) (T : Nat → Nat)
    (hn : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c N = (n : ℂ))
    (hwe : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c WE = (we : ℂ))
    (hwm : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c WM = (wm : ℂ))
    (hv : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c V = (state : ℂ))
    (he : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c E = (e : ℂ))
    (hm : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c M = (m : ℂ))
    (hc : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c C = (count : ℂ))
    (hs : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c S = (ts : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c
    (.app "geModStep" [N, WE, WM, V, E, M, C, S]) = (stepN n we wm state e m count ts T : ℂ) := by
  rw [evalF_app_any FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c "geModStep"
    "geModStep" _ _ step_lookup]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    hn, hwe, hwm, hv, he, hm, hc, hs]
  exact step_body_value F c n we wm state e m count ts T hT

private def predecessor : SExpr := .sub (.var "r") (.lit 1)
private def recursiveState : SExpr := .app "geModState"
  [predecessor, .var "bits", .var "wExp", .var "wMul", .var "x", .var "y",
    .var "e", .var "numWinMul", .var "tSize"]
private def stateBody : SExpr := .iteCmp .eq (.var "r") (.lit 0)
  (.add (.var "x") (.mul (.pow (.lit 2) (.var "bits")) (.var "y")))
  (.app "geModStep" [.var "bits", .var "wExp", .var "wMul", recursiveState,
    .var "e", predecessor, .var "numWinMul", .var "tSize"])

/-- The checked parser turns the successor binder into its predecessor exactly
once in each argument, including the one recursive call. -/
theorem state_lookup :
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs.find? (fun p ↦ p.1 == "geModState") =
    some ("geModState",
    { params := ["r", "bits", "wExp", "wMul", "x", "y", "e", "numWinMul", "tSize"]
      body := stateBody }) := rfl

private def stateCtx (c : Ctx) (r n we wm x y e count ts : Nat) : Ctx :=
  { c with vars := [("r", (r : ℂ)), ("bits", (n : ℂ)), ("wExp", (we : ℂ)),
    ("wMul", (wm : ℂ)), ("x", (x : ℂ)), ("y", (y : ℂ)), ("e", (e : ℂ)),
    ("numWinMul", (count : ℂ)), ("tSize", (ts : ℂ))] ++ c.vars }

/-- Scalable source evaluation. Each recurrence step consumes two application
levels, and the constant allowance covers the actual nested two-pass arithmetic.
This is valid for every window count; no fixed fuel such as 64 is assumed. -/
theorem state_value (F : Nat) : ∀ (r : Nat) (c : Ctx) (R N WE WM X Y E C S : SExpr)
    (n we wm x y e count ts : Nat) (T : Nat → Nat),
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c R = (r : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c N = (n : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c WE = (we : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c WM = (wm : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c X = (x : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c Y = (y : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c E = (e : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c C = (count : ℂ) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 3) c S = (ts : ℂ) →
    (∀ a, c.lookupArr "T" a = (T a : ℂ)) →
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 4) c
      (.app "geModState" [R, N, WE, WM, X, Y, E, C, S]) =
      (stateN n we wm x y e count ts T r : ℂ) := by
  intro r
  induction r with
  | zero =>
      intro c R N WE WM X Y E C S n we wm x y e count ts T hr hn hwe hwm hx hy he hc hs hT
      rw [evalF_app_any FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * 0 + 3) c "geModState" "geModState" _ _
        state_lookup]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
        hr, hn, hwe, hwm, hx, hy, he, hc, hs]
      let c' := stateCtx c 0 n we wm x y e count ts
      change SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * 0 + 3) c' stateBody = _
      have hv (f : Nat) (s : String) (v : Nat) (h : c'.lookupVar s = (v : ℂ)) :=
        valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' s v h
      apply valN_iteCmp_eq _ _ _ _ _ _ _ 0 0 _
        (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])) (evalF_lit_any _ _ _ _)
      · intro _
        exact evalF_add_nat _ _ _ _ _ x (2 ^ n * y)
          (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar]))
          (evalF_mul_nat _ _ _ _ _ (2 ^ n) y
            (valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _)
              (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])))
            (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])))
      · omega
  | succ r ih =>
      intro c R N WE WM X Y E C S n we wm x y e count ts T hr hn hwe hwm hx hy he hc hs hT
      rw [evalF_app_any FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * (r + 1) + 3) c "geModState" "geModState"
        _ _ state_lookup]
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
        hr, hn, hwe, hwm, hx, hy, he, hc, hs]
      let c' := stateCtx c (r + 1) n we wm x y e count ts
      change SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * (r + 1) + 3) c' stateBody = _
      have hv (f : Nat) (s : String) (v : Nat) (h : c'.lookupVar s = (v : ℂ)) :=
        valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' s v h
      have hp (f : Nat) : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' predecessor = (r : ℂ) := by
        simpa only [Nat.add_sub_cancel] using!
          valN_sub FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' (.var "r") (.lit 1) (r + 1) 1
            (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])) (evalF_lit_any _ _ _ _) (by omega)
      apply valN_iteCmp_eq _ _ _ _ _ _ _ (r + 1) 0 _
        (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])) (evalF_lit_any _ _ _ _)
      · omega
      · intro _
        have hir : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * r + 4) c' recursiveState =
            (stateN n we wm x y e count ts T r : ℂ) := by
          apply ih c' predecessor (.var "bits") (.var "wExp") (.var "wMul")
            (.var "x") (.var "y") (.var "e") (.var "numWinMul") (.var "tSize")
            n we wm x y e count ts T (hp _)
          all_goals first
            | exact hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])
            | exact hT
        have hstep := step_value (F + 2 * r + 1) c'
          (.var "bits") (.var "wExp") (.var "wMul") recursiveState (.var "e")
          predecessor (.var "numWinMul") (.var "tSize")
          n we wm (stateN n we wm x y e count ts T r) e r count ts T
          (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar]))
          (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar]))
          (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])) hir
          (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])) (hp _)
          (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar]))
          (hv _ _ _ (by simp [c', stateCtx, Ctx.lookupVar])) hT
        exact hstep

/-- the state after the multiplications, at CainXu's table -/
theorem mex_st_value (F : Nat) (cc : Ctx)
    {dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (meBindsC "ctrlIdx" "eBase" dim wE wM W bits g L pb wb az xw nM nW tSize ctrl
      cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc anzE =
    (z : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 5) cc
    (meStEc "eBase" anzE) = (meSN T bits pb wb xw nM wE wM nW tSize nM z : ℂ) := by
  have vc := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc s x hs
  have hgr := (cx_lwBuild "getReg" (by simp [FormalRV.Audit.SharedGadgets.FullState.lwBuild,
    FormalRV.Audit.SharedGadgets.FullState.laBuild])).symm.trans new_getReg_lookup
  have gr := fun (B N : SExpr) (b n : Nat)
      (hB : ∀ fu, SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc B = (b : ℂ))
      (hN : ∀ fu, SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc N = (n : ℂ)) ↦
    fuel_cast (b := F + 1 + 2 * nM + 3)
      (getReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs hgr (F + 2 * nM + 3) cc
      _ _ _ z b n (hZ _ (by omega)) (hB _) (hN _)) (by omega)
  exact fuel_cast (state_value (F + 1) nM cc (.var "numMults") (.var "bits") (.var "wExp")
    (.var "wMul") (.app "getReg" [anzE, .var "pBase", .var "bits"])
    (.app "getReg" [anzE, .var "wBase", .var "bits"])
    (.app "getReg" [anzE, .var "eBase", (SExpr.var "numMults").mul (.var "wExp")])
    (.var "numWinMul") (.var "tSize") bits wE wM (getRegN z pb bits) (getRegN z wb bits)
    (getRegN z xw (nM * wE)) nW tSize T (vc _ _ (h.get "numMults" nM) _)
    (vc _ _ (h.get "bits" bits) _) (vc _ _ (h.get "wExp" wE) _) (vc _ _ (h.get "wMul" wM) _)
    (gr _ _ pb bits (vc _ _ (h.get "pBase" pb)) (vc _ _ (h.get "bits" bits)))
    (gr _ _ wb bits (vc _ _ (h.get "wBase" wb)) (vc _ _ (h.get "bits" bits)))
    (gr _ _ xw (nM * wE) (vc _ _ (h.get "eBase" xw))
      (fun fu ↦ evalF_mul_nat _ _ _ _ _ _ _ (vc _ _ (h.get "numMults" nM) _)
        (vc _ _ (h.get "wExp" wE) _)))
    (vc _ _ (h.get "numWinMul" nW) _) (vc _ _ (h.get "tSize" tSize) _) harrT) (by omega)

/-- the post word at CainXu's table: the two registers hold the halves of the final state -/
theorem mex_post_value (F : Nat) (cc : Ctx)
    {dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (meBindsC "ctrlIdx" "eBase" dim wE wM W bits g L pb wb az xw nM nW tSize ctrl
      cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc anzE =
    (z : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 8) cc
    (meQEc "ctrlIdx" "eBase" anzE) =
      (meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW tSize z : ℂ) := by
  have vc := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc s x hs
  have p2 := fun (fu : Nat) ↦ valN_pow FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc _ _ 2
    _ (evalF_lit_any _ _ _ _) (vc _ _ (h.get "bits" bits) fu)
  have hs1 := mex_st_value (F + 1) cc h harrT (fun fu hfu ↦ hZ fu (by omega))
  have hs2 := mex_st_value (F + 2) cc h harrT (fun fu hfu ↦ hZ fu (by omega))
  rw [show F + 1 + 2 * nM + 5 = F + 2 * nM + 6 by omega] at hs1
  rw [show F + 2 + 2 * nM + 5 = F + 2 * nM + 7 by omega] at hs2
  have hclr : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 6) cc
    (maClrEc "ctrlIdx" anzE) = (maClrN bits pb wb az (nW * lwS wE wM) ctrl z : ℂ) :=
    maClrEc_valueD _ cx_lwBuild (F + 2 * nM) cc (h.mono (by simp)) (fun fu hfu ↦ hZ fu (by omega))
  exact setReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (cx_setReg_lookup.trans new_setReg_lookup) (F + 2 * nM + 7) cc _ _ _ _ _ wb bits _
    (setReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
      (cx_setReg_lookup.trans new_setReg_lookup)
      (F + 2 * nM + 6) cc _ _ _ _ _ pb bits _ hclr (vc _ _ (h.get "pBase" pb) _)
      (vc _ _ (h.get "bits" bits) _) (valN_mod _ _ _ _ _ _ _ hs1 (p2 _) (Nat.two_pow_pos _)))
    (vc _ _ (h.get "wBase" wb) _) (vc _ _ (h.get "bits" bits) _)
    (valN_fdiv _ _ _ _ _ _ _ hs2 (p2 _) (Nat.two_pow_pos _))

theorem mex_values (F : Nat) (c : Ctx)
    {dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb : Nat} {T : Nat → Nat}
    (hc : Binds c (mexBinds dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hg : 0 < g) (a : Nat → ℂ) (z : Nat) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12)
    ((ampCtx c a).withVar "z" (z : ℂ)) (mePreEc "ctrlIdx" anzE) =
      (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12)
    ((ampCtx c a).withVar "z" (z : ℂ)) (meQEc "ctrlIdx" "eBase" anzE) =
      (meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW tSize
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12)
    ((ampCtx c a).withVar "z" (z : ℂ))
        meHI = ((cb + nM * (2 * nW * laM (wE + wM) W) : Nat) : ℂ) := by
  have hx := hc.word (by simp) a z
  have hs : Binds ((ampCtx c a).withVar "z" (z : ℂ))
      (meBindsC "ctrlIdx" "eBase" dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb) :=
    hx.mono (by simp)
  have hZ := anzE_value (bits := bits) (g := g) (L := L) (anz := anz) F _ (hx.mono (by simp))
    (wordVar c a z) hg
  exact ⟨fuel_cast (mePreEc_valueD _ cx_meBuild (F + 2 * nM + 5) _ hs (fun fu h ↦ hZ fu (by omega)))
      (by omega),
    fuel_cast (mex_post_value (F + 4) _ hs harrT hZ) (by omega),
    fuel_cast (meHI_valueCD _ cx_meBuild (F + 2 * nM + 6) _ hs) (by omega)⟩

/-! ### The parsed call and its row -/

set_option maxHeartbeats 4000000 in
/-- **`cxModExp`, the parsed call and its row**, from its multiplications' rows only. -/
theorem mex_parsedCall
    (F G dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mexBinds dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 43) eenv
        (Circ.call "cxModExp"
          [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb,
            .lit anz, .lit az, .lit xw, .lit nM, .lit nW, .lit tSize, .lit ctrl, .lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sMEx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12) c dim C := by
  have bk : ∀ s, Binds (bindCtx c (mulxBinds dim wE wM W bits g L lg pb wb anz az xw s s nW tSize
      ctrl (cb + s * (2 * nW * laM (wE + wM) W)))) (mulxBinds dim wE wM W bits g L lg pb wb anz az
        xw s s nW tSize ctrl (cb + s * (2 * nW * laM (wE + wM) W))) := fun s ↦ by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have hcall := fun s ↦ Multiplication.mulx_parsedCall F G dim wE wM W bits g L lg pb wb anz az xw s
      s nW
    tSize ctrl (cb + s * (2 * nW * laM (wE + wM) W)) T tb _ (bk s) aenv hT htb harrT harr
    (("m", s) :: eenv) venv
  choose Cm hlow hrow using hcall
  refine ⟨_, mex_lower dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb G aenv eenv
    venv Cm (fun s ↦ by rw [Nat.zero_add, cxStr_eq]; exact hlow s), ?_⟩
  have hB : Block sMEx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12) c dim
      ((List.range nM).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip) := by
    by_cases hG : MEGeom dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize ∧
        (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
          T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
        (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW →
          UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
            T tb) ∧
        MaFacts wE wM bits g L lg wb anz az
    · obtain ⟨G0, hTW, hTab, hMF⟩ := hG
      have ⟨hL2, hlo, hhi, h8, h9, _⟩ := hMF
      have hazd : anz + (bits + g - 1) / g * (2 * L + 1) ≤ dim := by
        have := G0.hze; have := G0.hxc; have := G0.hcd; omega
      have LY := me_lay G0
      have hcbd := G0.hcbd
      have mk : ∀ m, m < nM → MargAction (Cm m)
          (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl (cb + m * (2 * nW * laM (wE + wM) W))
            (2 * nW * laM (wE + wM) W) (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
          (restWires dim (gapWires dim (cb + m * (2 * nW * laM (wE + wM) W))
            (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W)))
          (fun x ↦ setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (xw + m * wE) m nW tSize
            wE wM (setRegN x anz ((bits + g - 1) / g * (2 * L + 1)) 0))
            (cb + m * (2 * nW * laM (wE + wM) W))
            (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W -
              (cb + m * (2 * nW * laM (wE + wM) W))) 0) := fun m hm ↦
        Multiplication.mulx_rowAction F dim wE wM W bits g L lg pb wb anz az xw m m nW tSize ctrl
          (cb + m * (2 * nW * laM (wE + wM) W)) T tb _ (bk m) harrT harr (me_mulGeom G0 hm)
          (fun p hp k hk a ha ↦ hTW m hm p hp k hk a ha) (fun p hp k hk ↦ hTab m hm p hp k hk)
          hMF (Cm m) (hrow m)
      have := G0.hze
      have := G0.hxc
      have := G0.hcc
      have hbf : ∀ m, m < nM → BandFrame (fun z ↦ setRegN z anz
          ((bits + g - 1) / g * (2 * L + 1)) 0) cb (cb + m * (2 * nW * laM (wE + wM) W)) :=
        fun m _ ↦ bandFrame_setRegN _ _ 0 cb _ (Or.inl (by omega))
      have hanz := mex_anz (T := T) G0 h8 h9
      exact block_of_gapState sMEx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
        (F + 2 * nM + 12) dim c _
        (mePreEc "ctrlIdx" anzE) (.var "cb") meHI (meQEc "ctrlIdx" "eBase" anzE)
        (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
          (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
        (fun z ↦ meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW tSize
          (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
        (cb + nM * (2 * nW * laM (wE + wM) W)) mex_binders mex_assumes mex_ensures
        (hc.get "dim" dim) (by omega) hcbd
        (fun g' _ z ↦ (mex_values F c hc harrT G0.hg g' z).1)
        (fun g' _ z ↦ (mex_values F c hc harrT G0.hg g' z).2.1)
        (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
        (fun g' _ z ↦ (mex_values F c hc harrT G0.hg g' z).2.2)
        (fun g' _ ↦ me_chainV LY Cm _ _ mk (fun m hm ↦ (hbf m hm).comp (me_fI LY m))
          (fun m hm ↦ (hbf m hm).comp (me_fO LY hm))
          (fun m hm x _ _ w h1 h2 ↦ by
            show (setRegN _ (cb + m * (2 * nW * laM (wE + wM) W)) _ 0).testBit w = false
            rw [testBit_setRegN_in h1 (by omega), Nat.zero_testBit])
          (fun z ↦ setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)
          (fun z hz ↦ setRegN_lt hz hazd)
          (fun m hm z ↦ by rw [hanz m z]; exact me_adm LY hm _)
          (fun m hm z ↦ by rw [hanz m z]; exact me_step LY hm _) g')
    · exact block_of_not_req sMEx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12)
        dim c _ mex_binders (fun g' hr ↦ hG (mex_geom (F + 2 * nM + 6) _ (hc.amp g') harrT harr hr))
  exact hB

/-- the `cxModExp` row's marginal action, read from the row alone -/
theorem mex_rowAction (F dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mexBinds dim wE wM W bits g L lg pb wb anz az xw nM nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : MEGeom dim W bits g L pb wb az xw nM nW wE wM ctrl cb tSize)
    (hTW : ∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
        T tb)
    (hR : MaFacts wE wM bits g L lg wb anz az)
    (C : BaseCom dim) (hrow : Block sMEx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12) c dim C) :
    MargAction C (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb
        (nM * (2 * nW * laM (wE + wM) W)) (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
      (restWires dim (gapWires dim cb (cb + nM * (2 * nW * laM (wE + wM) W))))
      (fun z ↦ setRegN (meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW tSize
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
        (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) := by
  exact margAction_of_gapBlock sMEx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * nM + 12) dim c C
    (mePreEc "ctrlIdx" anzE) (.var "cb") meHI (meQEc "ctrlIdx" "eBase" anzE)
    (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W))
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
    (fun z ↦ meQN T bits pb wb az (nW * lwS wE wM) ctrl xw nM wE wM nW tSize
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
    (cb + nM * (2 * nW * laM (wE + wM) W)) mex_binders mex_assumes mex_ensures (hc.get "dim" dim)
    (by omega) G.hcbd
    (fun g' _ z ↦ (mex_values F c hc harrT G.hg g' z).1)
    (fun g' _ z ↦ (mex_values F c hc harrT G.hg g' z).2.1)
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
    (fun g' _ z ↦ (mex_values F c hc harrT G.hg g' z).2.2)
    (fun g' ↦ mex_req (F + 2 * nM + 6) _ (hc.amp g') harrT harr G hTW hTab hR)
    hrow

#verify_clean mex_geom
#verify_clean mex_req
#verify_clean mex_anz
#verify_clean mex_lower
#verify_clean cx_meBuild
#verify_clean mex_st_value
#verify_clean mex_post_value
#verify_clean mex_values
#verify_clean mex_parsedCall
#verify_clean mex_rowAction

end FormalRV.Audit.CainXu2026.ModExp
