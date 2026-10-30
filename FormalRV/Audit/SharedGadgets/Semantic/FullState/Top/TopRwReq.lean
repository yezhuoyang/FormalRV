import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwTable
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwFactors
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoarePhaseTablePacking

/-!
# The runway top `requires`, decoded: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReq` that read no program:
`phWidth`, `phOff`, `phHalf`, `phOffset`, `phField`. Beverland2022, CainXu2026, GidneyEkera2021,
GidneyEkera2021Fixed and Zhou2025 use them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReq`
keeps the rows that read `GE2021.prog`.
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

end GERunway
