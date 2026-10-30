import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedChain
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddRow

/-!
# The parsed row words of `gLaRwAtLoaded`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow` that read no program:
`ZoneBaseDefs`, `lwBuild`, `lwZbE`, `lwZsE`, `lwWE`, `lwPreEc`, `lwQEc`, `lwHI` and 3 more. CainXu2026 and
GidneyEkera2021 use them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow` keeps the rows
that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gLaRwAtLoaded`: the parsed row, the parsed call and its action -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (copyWindowN)
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open GEWordContract
open Matrix

/-! #### `zoneStride` and `zoneBase` -/

def zbBody : SExpr := .var "addrZone"

/-- a define table carrying `zoneBase` (CainXu2026's source: one zone for every window, at
`addrZone`, as in GE2021, whose source writes `addrZone` and has no `zoneBase`) -/
def ZoneBaseDefs (de : DefEnv) : Prop :=
  de.find? (fun p => p.1 == "zoneBase") =
    some ("zoneBase", { params := ["addrZone", "wExp", "wMul", "k"], body := zbBody })

/-! #### The words' defines, in any table that agrees on them -/

/-- the defines the loaded words read besides the machine word they are given -/
def lwBuild : List String := laBuild ++ ["zoneStride"]

/-- `zoneBase` in any table carrying it: the zone's base is `addrZone`, whichever window -/
theorem zb_valueD (de : DefEnv) (hzb : ZoneBaseDefs de)
    (F : Nat) (c : Ctx) (Z A B K : SExpr) (az a b k : Nat)
    (hZ : SExpr.evalF de (F + 3) c Z = (az : ℂ))
    (hA : SExpr.evalF de (F + 3) c A = (a : ℂ))
    (hB : SExpr.evalF de (F + 3) c B = (b : ℂ))
    (hK : SExpr.evalF de (F + 3) c K = (k : ℂ)) :
    SExpr.evalF de (F + 4) c (.app "zoneBase" [Z, A, B, K]) = (az : ℂ) := by
  rw [evalF_app_any de (F + 3) c "zoneBase" "zoneBase" _ _ hzb]
  simp only [List.map_cons, List.map_nil, hZ, hA, hB, hK, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, zbBody]
  exact valN_var _ _ _ _ _ rfl

/-! #### The parsed row -/

def lwZbE : SExpr := .app "zoneBase" [.var "addrZone", .var "wExp", .var "wMul", .var "k"]
def lwZsE : SExpr := .app "zoneStride" [.var "wExp", .var "wMul"]
def lwWE : SExpr := (SExpr.var "wExp").add (.var "wMul")

/-- the cleared word: the lookup-output area `[Ob, Ob + Ow)`, the zone `[Zb, Zb + zoneStride)`,
the control read through `ctrlN` and the machine word given by `Z` -/
def lwClrZc (ctrlN : String) (Zb Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [Z, Ob, Ow, .lit 0], Zb, lwZsE, .lit 0],
    .var ctrlN, .lit 1, .lit 1]

def lwPreZc (ctrlN : String) (Zb Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [lwClrZc ctrlN Zb Ob Ow Z, .var "cb", .app "measLookupAdd" [lwWE, .var "W"],
    .lit 0]

/-- the zone through `zoneBase(addrZone, wExp, wMul, k)` (CainXu2026's source) -/
def lwPreEc (ctrlN : String) (Ob Ow Z : SExpr) : SExpr := lwPreZc ctrlN lwZbE Ob Ow Z

def lwIdxEc (Z : SExpr) : SExpr :=
  ((SExpr.var "tOff").add (.app "getReg" [Z,
    (SExpr.var "eBase").add ((SExpr.var "eWin").mul (.var "wExp")), .var "wExp"])).add
    (((SExpr.lit 2).pow (.var "wExp")).mul (.app "getReg" [Z,
      (SExpr.var "srcBase").add ((SExpr.var "k").mul (.var "wMul")), .var "wMul"]))

def lwQZc (ctrlN : String) (Zb Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [lwClrZc ctrlN Zb Ob Ow Z, .var "tgtBase", laPcE.mul (.var "pieceLen"),
    .app "runwayLookupAdd" [.var "bits", .var "gSep", .var "pieceLen",
      .app "getReg" [Z, .var "tgtBase", laPcE.mul (.var "pieceLen")], .idx "T" (lwIdxEc Z)]]

def lwQEc (ctrlN : String) (Ob Ow Z : SExpr) : SExpr := lwQZc ctrlN lwZbE Ob Ow Z

def lwHI : SExpr := (SExpr.var "cb").add (.app "measLookupAdd" [lwWE, .var "W"])

/-- the names the row's words read, the control through `ctrlN` -/
abbrev lwBindsC (ctrlN : String) (dim wE wM W bits g L sb tg az eb ew k ctrl tv cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("srcBase", sb), ("tgtBase", tg), ("addrZone", az), ("eBase", eb),
    ("eWin", ew), ("k", k), (ctrlN, ctrl), ("tOff", tv), ("cb", cb)]

section LWValues

variable {dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat}

section Generic

variable {ctrlN : String}

theorem lwW_valueC (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (de : DefEnv) (fu : Nat) : SExpr.evalF de fu cc lwWE = ((wE + wM : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "wExp" wE))
    (valN_var _ _ _ _ _ (h.get "wMul" wM))

theorem lwZb_valueCD (de : DefEnv) (hzb : ZoneBaseDefs de)
    (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF de (F + 4) cc lwZbE = (az : ℂ) :=
  zb_valueD de hzb F cc _ _ _ _ az wE wM k (valN_var _ _ _ _ _ (h.get "addrZone" az))
    (valN_var _ _ _ _ _ (h.get "wExp" wE)) (valN_var _ _ _ _ _ (h.get "wMul" wM))
    (valN_var _ _ _ _ _ (h.get "k" k))

end Generic

end LWValues

end GEFullStatePilot
