import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract

/-!
# The parsed row of `ge2021Unlookup`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupRow` that read no
program: `tbarLaw`, `readsAt_var`, `readsAt_add`, `hLoE`, `hHiE`, `unlPreE`, `unlQE`, `unlHI` and 1 more.
CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupRow` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `ge2021Unlookup`: the row, the parsed call and its action -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr
  holds_defEnv_congr)
open FormalRV.QParam (elabAt)
open GEWordContract
open Matrix

/-! #### The table defines, read through the source's own evaluation lemmas -/

theorem appsOf_var (s : String) :
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf (.var s) = [] := by
  simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]

theorem appsOf_add2 (a b : String) :
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf ((SExpr.var a).add (.var b)) = [] := by
  simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]

/-! #### The packed table law, both ways -/

/-- the parsed packed-table conjunct, at the width expression `A` and offset expression `O` -/
def tbarLaw (A O : SExpr) : SProp' :=
  .allLt "i" (.var "W") (.allLt "lo" ((SExpr.lit 2).pow (.app "halfLo" [A]))
    (.cmp .eq (.idx "Tbar" (((O.mul ((SExpr.var "W").mul ((SExpr.lit 2).pow
        (.app "halfLo" [A])))).add ((SExpr.var "i").mul ((SExpr.lit 2).pow
          (.app "halfLo" [A])))).add (.var "lo")))
      (.app "gePhaseWord" [A, O, .var "i", .var "lo"])))

/-- `A` calls no define and reads `w` under the conjunct's two binders -/
def ReadsAt (c : Ctx) (A : SExpr) (w : Nat) : Prop :=
  FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf A = [] ∧ ∀ (de : DefEnv) (fu i lo : Nat),
    SExpr.evalF de fu (c.withVar "i" (i : ℂ)) A = (w : ℂ) ∧
      SExpr.evalF de fu ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)) A = (w : ℂ)

theorem readsAt_var {c : Ctx} {v : String} {w : Nat} (hw : c.lookupVar v = (w : ℂ))
    (hvi : "i" ≠ v) (hvl : "lo" ≠ v) : ReadsAt c (.var v) w :=
  ⟨appsOf_var v, fun _ _ _ _ ↦ ⟨valN_var _ _ _ _ _ (lk_ne _ hvi hw),
    valN_var _ _ _ _ _ (lk_ne _ hvl (lk_ne _ hvi hw))⟩⟩

theorem readsAt_add {c : Ctx} {a b : String} {x y : Nat} (ha : c.lookupVar a = (x : ℂ))
    (hb : c.lookupVar b = (y : ℂ)) (hai : "i" ≠ a) (hal : "lo" ≠ a) (hbi : "i" ≠ b)
    (hbl : "lo" ≠ b) : ReadsAt c ((SExpr.var a).add (.var b)) (x + y) :=
  ⟨appsOf_add2 a b, fun _ _ _ _ ↦ ⟨evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ hai ha))
      (valN_var _ _ _ _ _ (lk_ne _ hbi hb)),
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ hal (lk_ne _ hai ha)))
      (valN_var _ _ _ _ _ (lk_ne _ hbl (lk_ne _ hbi hb)))⟩⟩

/-! #### The parsed row -/

def hLoE : SExpr := .app "halfLo" [.var "w"]
def hHiE : SExpr := .app "halfHi" [.var "w"]

def unlME : SExpr :=
  ((SExpr.var "W").add ((((SExpr.lit 2).pow hLoE).sub hLoE).sub (.lit 1))).add
    ((((SExpr.lit 2).pow hHiE).sub hHiE).sub (.lit 1))

def unlPreE : SExpr :=
  .app "posSet" [.var "W", .app "setReg" [.app "setReg" [.app "setReg" [.var "z", .var "ppLow",
      (SExpr.lit 2).pow hLoE, .lit 0], .var "ppHigh", (SExpr.lit 2).pow hHiE, .lit 0], .var "cb",
      unlME, .lit 0], .var "posBase", .var "posStride", .var "segLen", .var "segStride",
    .idx "T" ((SExpr.var "tOff").add (.app "getReg" [.var "z", .var "addrBase", .var "w"]))]

def unlQE : SExpr :=
  .app "posSet" [.var "W", .app "setReg" [.app "setReg" [.var "z", .var "ppLow",
      (SExpr.lit 2).pow hLoE, .lit 0], .var "ppHigh", (SExpr.lit 2).pow hHiE, .lit 0],
    .var "posBase", .var "posStride", .var "segLen", .var "segStride", .lit 0]

def unlHI : SExpr :=
  (((SExpr.var "cb").add (.var "W")).add ((((SExpr.lit 2).pow hLoE).sub hLoE).sub (.lit 1))).add
    ((((SExpr.lit 2).pow hHiE).sub hHiE).sub (.lit 1))

abbrev unlBinds (dim W pb ps sl ss w ab pl ph tv cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("W", W), ("posBase", pb), ("posStride", ps), ("segLen", sl),
    ("segStride", ss), ("w", w), ("addrBase", ab), ("ppLow", pl), ("ppHigh", ph), ("tOff", tv),
    ("cb", cb)]

end GEFullStatePilot
