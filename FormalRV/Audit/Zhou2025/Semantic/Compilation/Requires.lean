import FormalRV.Audit.Zhou2025.Semantic.Bindings.Source
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReq

/-!
# Zhou's top `requires`, the clauses the compilation reads

The parameter point (Table II and the Ekerå–Håstad lengths), the record layout of the windows and
the readout, and the register layout, read off the parsed `requires` of `zhou2025` clause by
clause with GE2021's define values (`pieceCount`, `regWidth`, `outWidth`, `zoneStride`,
`measLookupAdd`, `ceilDiv`): the table must match the shared one (`zhou_resource_definitions`).
The arithmetic, factor and period clauses are the source proof's and are not read here.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Zhou2025.Compilation

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs measLookupAddN measLookupAdd_value)
open GEWordContract (ceilDiv_value pieceCount_value slotWidth_value)
open GEFullStatePilot (new_ceilDiv_lookup new_pieceCount_lookup new_regWidth_lookup
  new_outWidth_lookup)
open FormalRV.Audit.Zhou2025.Semantic (zhDefs zhTop zhou_resource_definitions)

/-- The number of runway pieces at the point, `⌈bits / gSep⌉`. -/
abbrev zhP (v : String → Nat) : Nat := (v "bits" + v "gSep" - 1) / v "gSep"

/-- ★ **The clauses of Zhou's top `requires` the compilation reads.** -/
structure ZhReq (v : String → Nat) : Prop where
  bits : v "bits" = 2048
  wExp : v "wExp" = 3
  wMul : v "wMul" = 4
  gSep : v "gSep" = 96
  cm : v "cm" = 43
  piece : v "pieceLen" = v "gSep" + v "cm"
  W : v "W" = v "bits"
  ehM : v "ehM" = 1023
  ehL : v "ehL" = 1003
  nA : v "nA" = v "ehL" + v "ehM"
  nM : v "numMults" = (v "nA" + v "ehL" + v "wExp" - 1) / v "wExp"
  wr : v "windowRecords" = 2 * v "numWinMul" * measLookupAddN (v "wExp" + v "wMul") (v "W")
  rb : v "readBase" = v "numMults" * v "windowRecords"
  recS : v "recSlots" = v "readBase" + v "nA" + v "ehL"
  pw : v "pBase" + zhP v * (v "pieceLen" + 1) ≤ v "wBase"
  wo : v "wBase" + zhP v * (v "pieceLen" + 1) ≤ v "outBase"
  oz : v "outBase" + zhP v * (v "pieceLen" + 1) ≤ v "addrZone"
  zx : v "addrZone" + (2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
    2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)) ≤ v "expWire"
  xc : v "expWire" + v "wExp" ≤ v "ctrl"
  oa : v "outBase" + v "bits" + v "cm" ≤ v "addBase"
  ac : v "addBase" + v "bits" + v "cm" + 1 ≤ v "ctrl"
  fitR : v "ctrl" + 1 + v "recSlots" ≤ v "dim"

/-- ★★ **The compilation's clauses, read from Zhou's parsed `requires`.** -/
theorem zh_req_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires) : ZhReq v := by
  have h := hreq
  rw [zhou_resource_definitions] at h
  unfold zhTop at h
  simp only [SProp'.holds] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    l1, l2, l3, l4, l5, l6, l7, l8, -⟩ := h
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  have bits := eq_of_holds _ _ _ _ _ _ _ (x _ "bits") (valN_lit _ _ _ _) h1
  have wE := eq_of_holds _ _ _ _ _ _ _ (x _ "wExp") (valN_lit _ _ _ _) h2
  have wM := eq_of_holds _ _ _ _ _ _ _ (x _ "wMul") (valN_lit _ _ _ _) h3
  have gS := eq_of_holds _ _ _ _ _ _ _ (x _ "gSep") (valN_lit _ _ _ _) h4
  have cm := eq_of_holds _ _ _ _ _ _ _ (x _ "cm") (valN_lit _ _ _ _) h5
  have hG : 0 < v "gSep" := by omega
  have piece := eq_of_holds _ _ _ _ _ _ _ (x _ "pieceLen")
    (valN_add _ _ _ _ _ _ _ (x _ "gSep") (x _ "cm")) h6
  have W := eq_of_holds _ _ _ _ _ _ _ (x _ "W") (x _ "bits") h7
  have ehM := eq_of_holds _ _ _ _ _ _ _ (x _ "ehM") (valN_lit _ _ _ _) h9
  have ehL := eq_of_holds _ _ _ _ _ _ _ (x _ "ehL") (valN_lit _ _ _ _) h10
  have nA := eq_of_holds _ _ _ _ _ _ _ (x _ "nA") (valN_add _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM"))
    h11
  have nM := eq_of_holds _ _ _ _ _ _ _ (x _ "numMults")
    (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
      (valN_add _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") (by omega)) h12
  have hmla : SExpr.evalF geDefs (F + 6) c
      (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"]) =
      ((measLookupAddN (v "wExp" + v "wMul") (v "W") : Nat) : ℂ) :=
    measLookupAdd_value (F + 2) c _ _ _ _
      (fun f ↦ valN_add _ _ _ _ _ _ _ (x f "wExp") (x f "wMul")) (fun f ↦ x f "W")
  have wr := eq_of_holds _ _ _ _ _ _ _ (x _ "windowRecords")
    (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ 2) (x _ "numWinMul")) hmla) h16
  have rb := eq_of_holds _ _ _ _ _ _ _ (x _ "readBase")
    (valN_mul _ _ _ _ _ _ _ (x _ "numMults") (x _ "windowRecords")) h17
  have recS := eq_of_holds _ _ _ _ _ _ _ (x _ "recSlots")
    (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "readBase") (x _ "nA")) (x _ "ehL")) h18
  have hrw := slotWidth_value geDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have how := slotWidth_value geDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have hzs : SExpr.evalF geDefs (F + 6) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      ((2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
        2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2) : Nat) : ℂ) :=
    HoareSourceLayoutValue.zone_stride_value (F + 3) _ _ c _ _ (x _ "wExp") (x _ "wMul")
  have pw := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "pBase") hrw) (x _ "wBase") l1
  have wo := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "wBase") hrw)
    (x _ "outBase") l2
  have oz := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "outBase") how)
    (x _ "addrZone") l3
  have zx := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "addrZone") hzs)
    (x _ "expWire") l4
  have xc := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp"))
    (x _ "ctrl") l5
  have oa := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (x _ "outBase") (x _ "bits")) (x _ "cm")) (x _ "addBase") l6
  have ac := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (x _ "addBase") (x _ "bits")) (x _ "cm")) (valN_lit _ _ _ _))
    (x _ "ctrl") l7
  have fitR := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (x _ "ctrl") (valN_lit _ _ _ _)) (x _ "recSlots")) (x _ "dim") l8
  exact ⟨bits, wE, wM, gS, cm, piece, W, ehM, ehL, nA, nM, wr, rb, recS, pw, wo, oz, zx, xc, oa, ac,
    fitR⟩

#verify_clean zh_req_of_requires

end FormalRV.Audit.Zhou2025.Compilation
