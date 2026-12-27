import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Phase-table definitions shared by the source and QPPM environments

The canonical QPPM file adds resource definitions to the GE source environment; only agreement on the
closed phase-table definition set is needed to reuse the source evaluator proof. This module names that
set (`phaseDefinitions`, closed by `phaseDefinitions_closed`), proves that equal contracts give equal
words (`word_eq_of_contract_equality`), and evaluates the phase offset and guard (`phaseOffset`,
`phaseGuard`, `phaseGuard_values`). It defines no other evaluator.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoarePhaseTableContract

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking

/-- Exactly the source definitions reachable from a packed phase-table word. -/
def phaseDefinitions : List String :=
  ["gePhaseWord", "gePhaseCoeff", "halfLo", "halfHi", "ppSpec", "bit"]

/-- The dependency set is checked against the parsed source bodies. -/
theorem phaseDefinitions_closed : DefClosedOn geDefs phaseDefinitions := by
  intro nm hn d hd x hx
  simp only [phaseDefinitions, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [geDefs] at hd
    subst d
    simp_all [SExpr.appsOf, phaseDefinitions] <;> tauto

/-- A phase equality in any environment with the same actual phase definitions
supplies the packed natural table word. Resource-only definitions are irrelevant. -/
theorem word_eq_of_contract_equality (de : DefEnv)
    (hag : DefAgreeOn geDefs de phaseDefinitions) (F : Nat) (c : Ctx)
    (OE WE TE IE LE : SExpr) (entry w tOff i lo : Nat) (T Tbar : Nat → Nat)
    (hOE : CallsWithin phaseDefinitions OE) (hWE : CallsWithin phaseDefinitions WE)
    (hTE : CallsWithin phaseDefinitions TE) (hIE : CallsWithin phaseDefinitions IE)
    (hLE : CallsWithin phaseDefinitions LE)
    (ho : SExpr.evalF de (F + 4) c OE = (entry : ℂ))
    (hw : SExpr.evalF de (F + 3) c WE = (w : ℂ))
    (ht : SExpr.evalF de (F + 3) c TE = (tOff : ℂ))
    (hi : SExpr.evalF de (F + 3) c IE = (i : ℂ))
    (hl : SExpr.evalF de (F + 3) c LE = (lo : ℂ))
    (hT : ∀ a, a < 2 ^ w → c.lookupArr "T" (tOff + a) = (T (tOff + a) : ℂ))
    (hTbar : c.lookupArr "Tbar" entry = (Tbar entry : ℂ))
    (hguard : SProp'.holds de (F + 4) c
      (.cmp .eq (.idx "Tbar" OE) (.app "gePhaseWord" [WE, TE, IE, LE]))) :
    Tbar entry = phaseWordN (w / 2) (w - w / 2) (fun a => bitN (T (tOff + a)) i) lo := by
  have heval := evalF_defEnv_congr geDefs de phaseDefinitions hag phaseDefinitions_closed
  have hidx : CallsWithin phaseDefinitions (.idx "Tbar" OE) := by
    simpa only [CallsWithin, SExpr.appsOf] using! hOE
  have happ : CallsWithin phaseDefinitions (.app "gePhaseWord" [WE, TE, IE, LE]) := by
    intro x hx
    simp only [SExpr.appsOf, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx | hx | hx
    · simp [phaseDefinitions]
    · exact hWE x hx
    · exact hTE x hx
    · exact hIE x hx
    · exact hLE x hx
  apply HoarePhaseTableSource.word_eq_of_source_equality F c OE WE TE IE LE
    entry w tOff i lo T Tbar
  · exact (heval (F + 4) OE hOE c).trans ho
  · exact (heval (F + 3) WE hWE c).trans hw
  · exact (heval (F + 3) TE hTE c).trans ht
  · exact (heval (F + 3) IE hIE c).trans hi
  · exact (heval (F + 3) LE hLE c).trans hl
  · exact hT
  · exact hTbar
  · change toI (SExpr.evalF de (F + 4) c (.idx "Tbar" OE)) =
      toI (SExpr.evalF de (F + 4) c (.app "gePhaseWord" [WE, TE, IE, LE])) at hguard
    change toI (SExpr.evalF geDefs (F + 4) c (.idx "Tbar" OE)) =
      toI (SExpr.evalF geDefs (F + 4) c (.app "gePhaseWord" [WE, TE, IE, LE]))
    rw [heval (F + 4) _ hidx c, heval (F + 4) _ happ c]
    exact hguard

/-- The table index written by the canonical unlookup and lookup-add rows. -/
def phaseOffset : SExpr :=
  .add (.add (.mul (.var "tOff")
      (.mul (.var "W") (.pow (.lit 2) (.app "halfLo" [.var "w"]))))
    (.mul (.var "i") (.pow (.lit 2) (.app "halfLo" [.var "w"])))) (.var "lo")

/-- The bounded table guard shared by those actual rows. Its occurrence in each
parsed contract is checked by that contract's adapter. -/
def phaseGuard : SProp' :=
  .allLt "i" (.var "W")
    (.allLt "lo" (.pow (.lit 2) (.app "halfLo" [.var "w"]))
      (.cmp .eq (.idx "Tbar" phaseOffset)
        (.app "gePhaseWord" [.var "w", .var "tOff", .var "i", .var "lo"])))

/-- Eliminate the actual bounded source guard at every measured bit and low mask.
Only parameter and array bindings are supplied; the packed-table law is derived. -/
theorem phaseGuard_values (de : DefEnv)
    (hag : DefAgreeOn geDefs de phaseDefinitions) (F : Nat) (c : Ctx)
    (w W tOff : Nat) (T Tbar : Nat → Nat)
    (hw : c.lookupVar "w" = (w : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (ht : c.lookupVar "tOff" = (tOff : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hTbar : ∀ a, c.lookupArr "Tbar" a = (Tbar a : ℂ))
    (hguard : SProp'.holds de (F + 4) c phaseGuard) :
    ∀ i, i < W → ∀ lo, lo < 2 ^ (w / 2) →
      Tbar (tOff * (W * 2 ^ (w / 2)) + i * 2 ^ (w / 2) + lo) =
        phaseWordN (w / 2) (w - w / 2) (fun a => bitN (T (tOff + a)) i) lo := by
  have heval := evalF_defEnv_congr geDefs de phaseDefinitions hag phaseDefinitions_closed
  have hhalfCalls : CallsWithin phaseDefinitions (.app "halfLo" [.var "w"]) := by
    simp [CallsWithin, SExpr.appsOf, phaseDefinitions]
  have hpow (cx : Ctx) (hx : cx.lookupVar "w" = (w : ℂ)) :
      SExpr.evalF de (F + 4) cx (.pow (.lit 2) (.app "halfLo" [.var "w"])) =
        ((2 ^ (w / 2) : Nat) : ℂ) := by
    apply valN_pow _ _ _ _ _ 2 (w / 2) (evalF_lit_any _ _ _ _)
    rw [← heval (F + 4) _ hhalfCalls cx]
    exact ResourceProof.halfLo_value (F + 3) cx (.var "w") w
      (valN_var _ _ _ _ _ hx)
  intro i hi lo hlo
  have hi' : i < toN (SExpr.evalF de (F + 4) c (.var "W")) := by
    rw [valN_toN (valN_var de (F + 4) c "W" W hW)]
    exact hi
  have hg := hguard i hi'
  let ci := c.withVar "i" (i : ℂ)
  have hwi : ci.lookupVar "w" = (w : ℂ) := by
    simpa [ci, Ctx.withVar, Ctx.lookupVar] using! hw
  have hlo' : lo < toN (SExpr.evalF de (F + 4) ci
      (.pow (.lit 2) (.app "halfLo" [.var "w"]))) := by
    rw [valN_toN (hpow ci hwi)]
    exact hlo
  have hentry := hg lo hlo'
  let cil := ci.withVar "lo" (lo : ℂ)
  have hwil : cil.lookupVar "w" = (w : ℂ) := by
    simpa [cil, ci, Ctx.withVar, Ctx.lookupVar] using! hw
  have hWil : cil.lookupVar "W" = (W : ℂ) := by
    simpa [cil, ci, Ctx.withVar, Ctx.lookupVar] using! hW
  have htil : cil.lookupVar "tOff" = (tOff : ℂ) := by
    simpa [cil, ci, Ctx.withVar, Ctx.lookupVar] using! ht
  have hiil : cil.lookupVar "i" = (i : ℂ) := by simp [cil, ci, Ctx.withVar, Ctx.lookupVar]
  have hlil : cil.lookupVar "lo" = (lo : ℂ) := by simp [cil, Ctx.withVar, Ctx.lookupVar]
  apply word_eq_of_contract_equality de hag F cil phaseOffset (.var "w") (.var "tOff")
    (.var "i") (.var "lo") _ w tOff i lo T Tbar
  · simp [CallsWithin, phaseOffset, SExpr.appsOf, phaseDefinitions]
  · simp [CallsWithin, SExpr.appsOf]
  · simp [CallsWithin, SExpr.appsOf]
  · simp [CallsWithin, SExpr.appsOf]
  · simp [CallsWithin, SExpr.appsOf]
  · unfold phaseOffset
    exact evalF_add_nat _ _ _ _ _ _ lo
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ tOff _ (valN_var _ _ _ _ _ htil)
          (evalF_mul_nat _ _ _ _ _ W _ (valN_var _ _ _ _ _ hWil) (hpow cil hwil)))
        (evalF_mul_nat _ _ _ _ _ i _ (valN_var _ _ _ _ _ hiil) (hpow cil hwil)))
      (valN_var _ _ _ _ _ hlil)
  · exact valN_var _ _ _ _ _ hwil
  · exact valN_var _ _ _ _ _ htil
  · exact valN_var _ _ _ _ _ hiil
  · exact valN_var _ _ _ _ _ hlil
  · intro a _
    exact hT (tOff + a)
  · exact hTbar _
  · exact hentry

#verify_clean phaseDefinitions_closed
#verify_clean word_eq_of_contract_equality
#verify_clean phaseGuard_values

end FormalRV.Audit.GidneyEkera2021.HoarePhaseTableContract
