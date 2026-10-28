import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwFactors

/-!
# The runway top `requires`, decoded

This module reads every numeric, table, phase-table, factorisation and period premise of the runway top
row off its parsed `requires`, clause by clause, into `RwTopReq` (`rw_req_of_requires`). The table
clause is read with the `geTableValue` define (`table_of_clause`, `tbound_of_clause`); the phase-table
clause supplies every packed word unlookup consumes (`phase_of_clause`); the factor and period clauses
use the existing clause decoders.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-! ## The top `requires`, decoded

Every numeric, table, phase-table, factorisation and period premise of the runway top row is read
off its parsed `requires` clause by clause. The factor and period clauses keep their earlier
text and use the existing clause decoders; the table clause reads the `geTableValue`. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021
open GEWordContract
open FormalRV.Audit.GidneyEkera2021.ResourceProof (measLaChainN)
open FormalRV.Audit.GidneyEkera2021.HoareTableRequires (tableArgsNE entryExpr
  modularTableClauseNE tableArgsAt modularTableClauseAt)


open GEFullStatePilot (newDefs newTop new_ceilDiv_lookup new_pieceCount_lookup new_regWidth_lookup
  new_outWidth_lookup)
/-! ### The table clauses -/

/-- the table clause at the widths named `gS` and `LS`, read with the `geTableValue` -/
theorem table_of_clause_at (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ)) (gS LS : String)
    (hgS : ∀ x ∈ ["m", "pass", "k", "a"], (x == gS) = false)
    (hLS : ∀ x ∈ ["m", "pass", "k", "a"], (x == LS) = false) (hN : 0 < v "N")
    (hb : 0 < v "bits") (hg : 0 < v gS)
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hoff : 2 ^ (2 * v "nA" - (v "nA" + v "ehL")) ≤ (v "N" - 1) / 2)
    (hc : SProp'.holds newDefs (F + 6) c (modularTableClauseAt gS LS))
    (m pass k a : Nat) (hm : m < v "numMults") (hpass : pass < 2) (hk : k < v "numWinMul")
    (ha : a < v "tSize") :
    T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
      tableRwN ((v "bits" + v gS - 1) / v gS) (v "N") (v "g") (v "gInv") (v "wExp")
        (v "wMul") (v gS) (v LS) (v "nA") (v "nA" + v "ehL") m pass k a := by
  simp only [modularTableClauseAt, SProp'.holds] at hc
  rw [evalF_var_any, hv, toN_natCast] at hc
  specialize hc m hm
  simp only [evalF_lit_any, toN_natCast] at hc
  specialize hc pass hpass
  have hnwc : ((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).lookupVar "numWinMul" =
      (v "numWinMul" : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "pass" "numWinMul" _ rfl,
      lookupVar_withVar_ne _ "m" "numWinMul" _ rfl] using hv "numWinMul"
  rw [evalF_var_any, hnwc, toN_natCast] at hc
  specialize hc k hk
  have htsc : (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k"
      (k : ℂ)).lookupVar "tSize" = (v "tSize" : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "k" "tSize" _ rfl,
      lookupVar_withVar_ne _ "pass" "tSize" _ rfl, lookupVar_withVar_ne _ "m" "tSize" _ rfl]
      using hv "tSize"
  rw [evalF_var_any, htsc, toN_natCast] at hc
  specialize hc a ha
  set c' := (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k" (k : ℂ)).withVar "a"
    (a : ℂ) with hc'
  have hvar : ∀ s, (∀ x ∈ ["m", "pass", "k", "a"], (x == s) = false) →
      c'.lookupVar s = (v s : ℂ) := fun s hs ↦ by
    rw [hc', lookupVar_withVar_ne _ _ _ _ (hs "a" (by simp)),
      lookupVar_withVar_ne _ _ _ _ (hs "k" (by simp)),
      lookupVar_withVar_ne _ _ _ _ (hs "pass" (by simp)),
      lookupVar_withVar_ne _ _ _ _ (hs "m" (by simp))]
    exact hv s
  have hargs : (tableArgsAt gS LS).map (SExpr.evalF newDefs (F + 5) c') =
      [(v "bits" : ℂ), (v "N" : ℂ), (v "g" : ℂ), (v "gInv" : ℂ), (v "wExp" : ℂ),
        (v "wMul" : ℂ), (v gS : ℂ), (v LS : ℂ), (v "nA" : ℂ),
        ((v "nA" + v "ehL" : Nat) : ℂ), (m : ℂ), (pass : ℂ), (k : ℂ), (a : ℂ)] := by
    simp only [tableArgsAt, List.map, evalF_var_any, evalF_add_any, hvar gS hgS, hvar LS hLS,
      hvar "bits" (by decide), hvar "N" (by decide), hvar "g" (by decide),
      hvar "gInv" (by decide), hvar "wExp" (by decide), hvar "wMul" (by decide),
      hvar "nA" (by decide), hvar "ehL" (by decide), Nat.cast_add]
    simp [c', lookupVar_withVar_ne, lookupVar_withVar_shadows]
  have hentry : SExpr.evalF newDefs (F + 6) c' entryExpr =
      (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a : Nat) := by
    simp only [entryExpr, evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any]
    simp [c', lookupVar_withVar_ne, lookupVar_withVar_shadows, hv]
  change toI (SExpr.evalF newDefs (F + 6) c' (.idx "T" entryExpr)) =
    toI (SExpr.evalF newDefs (F + 6) c' (.app "geTableValue" (tableArgsAt gS LS))) at hc
  rw [tableRw_value F c' (tableArgsAt gS LS) (v "bits") (v "N") (v "g") (v "gInv") (v "wExp")
      (v "wMul") (v gS) (v LS) (v "nA") (v "nA" + v "ehL") m pass k a hN hb hg hnE hoff hargs,
    evalF_idx_any, valN_toN hentry,
    show c'.lookupArr "T" (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) = (T _ : ℂ)
      from hT _, toI_natCast, toI_natCast] at hc
  exact_mod_cast hc

/-- the table clause, read with the `geTableValue` -/
theorem table_of_clause (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ)) (hN : 0 < v "N")
    (hb : 0 < v "bits") (hg : 0 < v "gSep")
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hoff : 2 ^ (2 * v "nA" - (v "nA" + v "ehL")) ≤ (v "N" - 1) / 2)
    (hc : SProp'.holds newDefs (F + 6) c modularTableClauseNE)
    (m pass k a : Nat) (hm : m < v "numMults") (hpass : pass < 2) (hk : k < v "numWinMul")
    (ha : a < v "tSize") :
    T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
      tableRwN ((v "bits" + v "gSep" - 1) / v "gSep") (v "N") (v "g") (v "gInv") (v "wExp")
        (v "wMul") (v "gSep") (v "pieceLen") (v "nA") (v "nA" + v "ehL") m pass k a :=
  table_of_clause_at F c v hv T hT "gSep" "pieceLen" (by decide) (by decide) hN hb hg hnE hoff hc
    m pass k a hm hpass hk ha

/-- the table word bound, read from its clause -/
theorem tbound_of_clause (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hb : SProp'.holds newDefs F c (.allLt "a"
      (.mul (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul")) (.var "tSize"))
      (.cmp .lt (.idx "T" (.var "a")) (.pow (.lit 2) (.var "W"))))) :
    ∀ j, j < 2 * v "numMults" * v "numWinMul" * v "tSize" → T j < 2 ^ v "W" := by
  have varValue (s : String) := valN_var newDefs F c s (v s) (hv s)
  have hbound := evalF_mul_nat newDefs F c _ _ _ (v "tSize")
    (evalF_mul_nat _ _ _ _ _ _ (v "numWinMul")
      (evalF_mul_nat _ _ _ _ _ 2 (v "numMults") (evalF_lit_any _ _ _ _) (varValue "numMults"))
      (varValue "numWinMul")) (varValue "tSize")
  change ∀ a < toN (SExpr.evalF newDefs F c _),
    SProp'.holds newDefs F (c.withVar "a" (a : ℂ)) _ at hb
  rw [valN_toN hbound] at hb
  intro j hj
  specialize hb j hj
  let cj := c.withVar "a" (j : ℂ)
  have hread : SExpr.evalF newDefs F cj (.idx "T" (.var "a")) = (T j : ℂ) := by
    rw [evalF_idx_any, evalF_var_any]
    have ha : cj.lookupVar "a" = (j : ℂ) := by simp [cj, Ctx.withVar, Ctx.lookupVar]
    rw [ha, toN_natCast]
    exact hT j
  have hW : cj.lookupVar "W" = (v "W" : ℂ) := by
    simpa [cj, Ctx.withVar, Ctx.lookupVar] using hv "W"
  exact lt_of_holds _ _ _ _ _ _ _ hread
    (valN_pow _ _ _ _ _ 2 (v "W") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hW)) hb

/-! ### The phase-table clause (unchanged text) -/

def phWidth : SExpr := .add (.var "wExp") (.var "wMul")
def phOff : SExpr := .mul (.var "b") (.var "tSize")
def phHalf : SExpr := .pow (.lit 2) (.app "halfLo" [phWidth])
def phOffset : SExpr := .add (.add (.mul phOff (.mul (.var "W") phHalf)) (.mul (.var "i") phHalf))
  (.var "lo")

def phField : SProp' :=
  .allLt "b" (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
    (.allLt "i" (.var "W") (.allLt "lo" phHalf
      (.cmp .eq (.idx "Tbar" phOffset)
        (.app "gePhaseWord" [phWidth, phOff, .var "i", .var "lo"]))))

/-- the phase-table clause supplies every packed word consumed by unlookup -/
theorem phase_of_clause (F we wm W mults count ts : Nat) (c : Ctx) (T tb : Nat → Nat)
    (hwe : c.lookupVar "wExp" = (we : ℂ)) (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ)) (hm : c.lookupVar "numMults" = (mults : ℂ))
    (hc : c.lookupVar "numWinMul" = (count : ℂ)) (ht : c.lookupVar "tSize" = (ts : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) (hTB : ∀ a, c.lookupArr "Tbar" a = (tb a : ℂ))
    (hphase : SProp'.holds ResourceProof.geDefs (F + 5) c phField) :
    ∀ b, b < 2 * mults * count → ∀ i, i < W →
      ∀ lo, lo < 2 ^ ((we + wm) / 2) →
        tb ((b * ts) * (W * 2 ^ ((we + wm) / 2)) + i * 2 ^ ((we + wm) / 2) + lo) =
          HoarePhaseTablePacking.phaseWordN ((we + wm) / 2)
            ((we + wm) - (we + wm) / 2) (fun a ↦ bitN (T (b * ts + a)) i) lo := by
  have widthValue (f : Nat) (cx : Ctx) (hxe : cx.lookupVar "wExp" = (we : ℂ))
      (hxm : cx.lookupVar "wMul" = (wm : ℂ)) :
      SExpr.evalF ResourceProof.geDefs f cx phWidth = ((we + wm : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ we wm (valN_var _ _ _ _ _ hxe) (valN_var _ _ _ _ _ hxm)
  have halfValue (cx : Ctx) (hxe : cx.lookupVar "wExp" = (we : ℂ))
      (hxm : cx.lookupVar "wMul" = (wm : ℂ)) :
      SExpr.evalF ResourceProof.geDefs (F + 5) cx phHalf =
        ((2 ^ ((we + wm) / 2) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (ResourceProof.halfLo_value (F + 4) cx phWidth (we + wm)
        (widthValue _ _ hxe hxm))
  intro b hb i hi lo hlo
  have hb' : b < toN (SExpr.evalF ResourceProof.geDefs (F + 5) c
      (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))) := by
    rw [valN_toN (evalF_mul_nat _ _ _ _ _ (2 * mults) count
      (evalF_mul_nat _ _ _ _ _ 2 mults (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm))
      (valN_var _ _ _ _ _ hc))]
    exact hb
  let cb := c.withVar "b" (b : ℂ)
  have hi' : i < toN (SExpr.evalF ResourceProof.geDefs (F + 5) cb (.var "W")) := by
    rw [valN_toN (valN_var _ _ _ _ W (by
      simpa [cb, Ctx.withVar, Ctx.lookupVar] using hW))]
    exact hi
  let ci := cb.withVar "i" (i : ℂ)
  have hwei : ci.lookupVar "wExp" = (we : ℂ) := by
    simpa [ci, cb, Ctx.withVar, Ctx.lookupVar] using hwe
  have hwmi : ci.lookupVar "wMul" = (wm : ℂ) := by
    simpa [ci, cb, Ctx.withVar, Ctx.lookupVar] using hwm
  have hlo' : lo < toN (SExpr.evalF ResourceProof.geDefs (F + 5) ci phHalf) := by
    rw [valN_toN (halfValue ci hwei hwmi)]
    exact hlo
  have hentry := hphase b hb' i hi' lo hlo'
  let cil := ci.withVar "lo" (lo : ℂ)
  have hweil : cil.lookupVar "wExp" = (we : ℂ) := by
    simpa [cil, Ctx.withVar, Ctx.lookupVar] using hwei
  have hwmil : cil.lookupVar "wMul" = (wm : ℂ) := by
    simpa [cil, Ctx.withVar, Ctx.lookupVar] using hwmi
  have hWil : cil.lookupVar "W" = (W : ℂ) := by
    simpa [cil, ci, cb, Ctx.withVar, Ctx.lookupVar] using hW
  have htil : cil.lookupVar "tSize" = (ts : ℂ) := by
    simpa [cil, ci, cb, Ctx.withVar, Ctx.lookupVar] using ht
  have hbil : cil.lookupVar "b" = (b : ℂ) := by
    simp [cil, ci, cb, Ctx.withVar, Ctx.lookupVar]
  have hiil : cil.lookupVar "i" = (i : ℂ) := by
    simp [cil, ci, Ctx.withVar, Ctx.lookupVar]
  have hlil : cil.lookupVar "lo" = (lo : ℂ) := by
    simp [cil, Ctx.withVar, Ctx.lookupVar]
  have offsetValue (f : Nat) :
      SExpr.evalF ResourceProof.geDefs f cil phOff = ((b * ts : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ b ts (valN_var _ _ _ _ _ hbil) (valN_var _ _ _ _ _ htil)
  apply HoarePhaseTableSource.word_eq_of_source_equality (F + 1) cil phOffset phWidth
    phOff (.var "i") (.var "lo") _ (we + wm) (b * ts) i lo T tb
  · exact evalF_add_nat _ _ _ _ _ _ lo
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ (b * ts) _ (offsetValue _)
          (evalF_mul_nat _ _ _ _ _ W _ (valN_var _ _ _ _ _ hWil)
            (halfValue cil hweil hwmil)))
        (evalF_mul_nat _ _ _ _ _ i _ (valN_var _ _ _ _ _ hiil) (halfValue cil hweil hwmil)))
      (valN_var _ _ _ _ _ hlil)
  · exact widthValue _ _ hweil hwmil
  · exact offsetValue _
  · exact valN_var _ _ _ _ _ hiil
  · exact valN_var _ _ _ _ _ hlil
  · intro a _; exact hT _
  · exact hTB _
  · exact hentry

/-! ### The whole `requires` -/

/-- the number of runway pieces, as the source writes it -/
abbrev rwP (v : String → Nat) : Nat := (v "bits" + v "gSep" - 1) / v "gSep"

/-- the top `requires`, decoded -/
structure RwTopReq (v : String → Nat) (T tb : Nat → Nat) : Prop where
  wE : 0 < v "wExp"
  nM : 0 < v "numMults"
  nA : 0 < v "nA"
  cm : 0 < v "cm"
  cmG : v "cm" < v "gSep"
  piece : v "pieceLen" = v "gSep" + v "cm"
  budget : 4 ^ (v "ehB" + 1) * (2 * v "numMults" * (rwP v * v "numWinMul" + 2)) ≤ 2 ^ v "cm"
  wrap : rwP v = 1 ∨ 2 ^ ((rwP v - 1) * v "gSep" + v "cm" + 1) ≤ v "N"
  odd : v "N" % 2 = 1
  Nbits : v "N" < 2 ^ v "bits"
  inv : v "N" * v "Ninv" % 2 ^ (v "bits" + v "cm") = 1
  Ninv : v "Ninv" < 2 ^ (v "bits" + v "cm")
  g1 : 1 < v "g"
  gN : v "g" < v "N"
  ginv : v "g" * v "gInv" % v "N" = 1 % v "N"
  wM : 0 < v "wMul"
  ts : v "tSize" = 2 ^ (v "wExp" + v "wMul")
  nW : 0 < v "numWinMul"
  tbound : ∀ j, j < 2 * v "numMults" * v "numWinMul" * v "tSize" → T j < 2 ^ v "W"
  table : ∀ m, m < v "numMults" → ∀ pass, pass < 2 → ∀ k, k < v "numWinMul" →
    ∀ a, a < v "tSize" → T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
      tableRwN (rwP v) (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
        (v "pieceLen") (v "nA") (v "nA" + v "ehL") m pass k a
  phase : ∀ b, b < 2 * v "numMults" * v "numWinMul" → ∀ i, i < v "W" →
    ∀ lo, lo < 2 ^ ((v "wExp" + v "wMul") / 2) →
      tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
        i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) =
        HoarePhaseTablePacking.phaseWordN ((v "wExp" + v "wMul") / 2)
          ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
          (fun a ↦ bitN (T (b * v "tSize" + a)) i) lo
  nWc : v "numWinMul" = (vwWidthN (rwP v) (v "gSep") (v "pieceLen") + v "wMul" - 1) / v "wMul"
  ehL : 1 ≤ v "ehL"
  ehM : 2 ≤ v "ehM"
  ehD : v "ehD" < 2 ^ v "ehM"
  nA5 : 5 ≤ v "nA"
  ehA : 0 < v "ehA"
  ehR0 : 0 < v "ehR0"
  ehR0M : v "ehR0" ≤ 2 ^ v "ehM"
  nAeq : v "nA" = v "ehL" + v "ehM"
  nMc : v "numMults" = (v "nA" + v "ehL" + v "wExp" - 1) / v "wExp"
  guard : ∀ t, t < 2 ^ v "nA" + v "ehD" * (2 ^ v "ehL" - 1) → t = 0 ∨ v "g" ^ t % v "N" ≠ 1
  factors : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ v "N" = p * q ∧
    2 * (v "ehD" + 2 ^ v "ehM" + 1) = p + q
  recS : v "recSlots" = measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul")
    + v "nA" + v "ehL" + rwP v * (v "pieceLen" + 1)
  fitR : v "ctrl" + 1 + v "recSlots" ≤ v "dim"
  pw : v "pBase" + rwP v * (v "pieceLen" + 1) ≤ v "wBase"
  wo : v "wBase" + rwP v * (v "pieceLen" + 1) ≤ v "outBase"
  oz : v "outBase" + rwP v * (v "pieceLen" + 1) ≤ v "addrZone"
  zx : v "addrZone" + (2 * (v "wExp" + v "wMul") +
    2 ^ ((v "wExp" + v "wMul") / 2) + 2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2))
      ≤ v "expWire"
  xc : v "expWire" + v "numMults" * v "wExp" ≤ v "ctrl"
  oa : v "outBase" + v "bits" + v "cm" ≤ v "addBase"
  ac : v "addBase" + v "bits" + v "cm" + 1 ≤ v "ctrl"
  cd : v "ctrl" < v "dim"
  bits : 0 < v "bits"
  W0 : 0 < v "W"
  WP : v "W" ≤ v "gSep" * rwP v

/-- every premise of the runway top row, read from its parsed `requires` -/
theorem rw_req_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds newDefs (F + 6) c newTop.requires) : RwTopReq v T tb := by
  have h := hreq
  unfold newTop at h
  simp only [SProp'.holds] at h
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, n1, n2, n3, n4, h30, h31, h32, h33, h34,
    h35, h36, h37, h38,
    h39, h40, h41, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, h43, h44, h45⟩ := h
  have x (fu : Nat) (s : String) := valN_var newDefs fu c s (v s) (hv s)
  have xg (fu : Nat) (s : String) := valN_var ResourceProof.geDefs fu c s (v s) (hv s)
  have bits := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "bits") h43
  have W0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "W") h44
  have wE := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "wExp") h1
  have nM := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults") h2
  have nA := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") h3
  have cm := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "cm") h5
  have cmG := lt_of_holds _ _ _ _ _ _ _ (x _ "cm") (x _ "gSep") h6
  have hG : 0 < v "gSep" := by omega
  have piece := eq_of_holds _ _ _ _ _ _ _ (x _ "pieceLen")
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "gSep") (x _ "cm")) h7
  have hpc := pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 4) c _ _
    (v "bits") (v "gSep") (x _ "bits") (x _ "gSep") hG
  have hp1 : 1 ≤ rwP v := Nat.div_pos (by omega) hG
  have budget := le_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 4 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehB") (evalF_lit_any _ _ _ _))) (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults"))
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hpc (x _ "numWinMul")) (evalF_lit_any _ _ _ _))))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "cm")) h8
  have wrap : rwP v = 1 ∨ 2 ^ ((rwP v - 1) * v "gSep" + v "cm" + 1) ≤ v "N" := by
    rcases h9 with h9 | h9
    · exact Or.inl (eq_of_holds _ _ _ _ _ _ _ hpc (evalF_lit_any _ _ _ _) h9)
    · exact Or.inr (le_of_holds _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ hpc (evalF_lit_any _ _ _ _) hp1) (x _ "gSep")) (x _ "cm"))
          (evalF_lit_any _ _ _ _))) (x _ "N") h9)
  have odd := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (x _ "N") (evalF_lit_any _ _ _ 2) (by decide)) (evalF_lit_any _ _ _ _) h10
  have Nbits := lt_of_holds _ _ _ _ _ _ _ (x _ "N")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "bits")) h11
  have hpow2 := valN_pow newDefs (F + 6) c _ _ 2 _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "bits") (x _ "cm"))
  have inv := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "N") (x _ "Ninv")) hpow2
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) h12
  have Ninv := lt_of_holds _ _ _ _ _ _ _ (x _ "Ninv") hpow2 h13
  have g1 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "g") h14
  have gN := lt_of_holds _ _ _ _ _ _ _ (x _ "g") (x _ "N") h15
  have ginv' := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N")
      (by omega)) (evalF_lit_any _ _ _ _) h18
  have ginv : v "g" * v "gInv" % v "N" = 1 % v "N" := by
    rw [ginv', Nat.mod_eq_of_lt (by omega)]
  have wM := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "wMul") h19
  have ts := eq_of_holds _ _ _ _ _ _ _ (x _ "tSize")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul")))
    h21
  have nW := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numWinMul") h22
  have tbound := tbound_of_clause (F + 6) c v hv T hT h23
  have hph : SProp'.holds ResourceProof.geDefs (F + 1 + 5) c phField :=
    (ge_holds (F + 6) c phField).mp h25
  have phase := phase_of_clause (F + 1) (v "wExp") (v "wMul") (v "W") (v "numMults")
    (v "numWinMul") (v "tSize") c T tb (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) hT hB hph
  have nWc := eq_of_holds _ _ _ _ _ _ _ (x _ "numWinMul")
    (ceilDiv_value newDefs new_ceilDiv_lookup (F + 5) c _ _ _ (v "wMul")
      (vwWidth_value (F + 1) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") bits hG (x _ "bits")
        (x _ "gSep") (x _ "pieceLen")) (x _ "wMul") wM) h26
  have ehL := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehL") h27
  have ehM := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehM") h28
  have ehD := lt_of_holds _ _ _ _ _ _ _ (x _ "ehD")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM")) h29
  have nA5 := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") n1
  have ehA := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehA") n2
  have ehR0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehR0") n3
  have ehR0M := le_of_holds _ _ _ _ _ _ _ (x _ "ehR0")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM")) n4
  have nAeq := eq_of_holds _ _ _ _ _ _ _ (x _ "nA")
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM")) h30
  have nMc := eq_of_holds _ _ _ _ _ _ _ (x _ "numMults")
    (ceilDiv_value newDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") wE) h31
  have guard := HoareSuccessRequires.period_guard_of_clause newDefs (F + 6) c (v "nA") (v "ehD")
    (v "ehL") (v "g") (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) (by omega) h32
  have hfields : SProp'.holds newDefs (F + 4 + 2) c factorFieldsO :=
    ⟨h33, h34, h35, h36, h37, h38, h39, trivial⟩
  have factors := factorization_of_fieldsO (F + 4) (v "ehD") (v "ehM") (v "N") c
    (hv _) (hv _) (hv _) hfields
  obtain ⟨-, -, -, -, hoffN⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
      _ _ (v "ehD") (v "ehM") (v "N") factors.1
    factors.2.1 factors.2.2.2.1 odd factors.2.2.2.2
  have table := table_of_clause F c v hv T hT (by omega) bits hG (by omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by omega]; exact hoffN) h24
  have hmeas : SExpr.evalF newDefs (F + 6) c
      (.app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]) =
      ((measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul") : Nat) : ℂ) := by
    rw [ge_eval _ _ _]
    exact ResourceProof.measLaChain_value (F + 1) c _ _ _ _ _ _ _ _ _ _
      (fun f ↦ xg f "wExp") (fun f ↦ xg f "wMul") (fun f ↦ xg f "W") (fun f ↦ xg f "numMults")
      (fun f ↦ xg f "numWinMul")
  have hrw := slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have how := slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have recS := eq_of_holds _ _ _ _ _ _ _ (x _ "recSlots")
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hmeas
      (x _ "nA")) (x _ "ehL")) hrw) h40
  have fitR := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "ctrl") (evalF_lit_any _ _ _ _)) (x _ "recSlots")) (x _ "dim") h41
  have hzs : SExpr.evalF newDefs (F + 6) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      ((2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
        2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2) : Nat) : ℂ) := by
    rw [ge_eval _ _ _]
    exact HoareSourceLayoutValue.zone_stride_value (F + 3) _ _ c _ _ (xg _ "wExp") (xg _ "wMul")
  have pw := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "pBase") hrw) (x _ "wBase") l1
  have wo := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "wBase") hrw)
    (x _ "outBase") l2
  have oz := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") how)
    (x _ "addrZone") l3
  have zx := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "addrZone") hzs)
    (x _ "expWire") l4
  have xc := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire")
    (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "wExp"))) (x _ "ctrl") l5
  have oa := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") (x _ "bits")) (x _ "cm")) (x _ "addBase") l6
  have ac := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "addBase") (x _ "bits")) (x _ "cm")) (evalF_lit_any _ _ _ _))
    (x _ "ctrl") l7
  have cd := lt_of_holds _ _ _ _ _ _ _ (x _ "ctrl") (x _ "dim") l8
  have WP := le_of_holds _ _ _ _ _ _ _ (x _ "W") (evalF_mul_nat _ _ _ _ _ _ _ (x _ "gSep") hpc) h45
  exact ⟨wE, nM, nA, cm, cmG, piece, budget, wrap, odd, Nbits, inv, Ninv, g1, gN, ginv,
    wM, ts, nW, tbound, fun m hm pass hp k hk a ha ↦ table m pass k a hm hp hk ha, phase, nWc, ehL,
        ehM, ehD, nA5, ehA, ehR0, ehR0M, nAeq, nMc, guard, ⟨_, _, factors⟩,
    recS, fitR, pw, wo, oz, zx, xc, oa, ac, cd, bits, W0, WP⟩

end GERunway

#verify_clean GERunway.rw_req_of_requires
