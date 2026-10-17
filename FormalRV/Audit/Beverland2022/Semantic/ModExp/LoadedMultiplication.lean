import FormalRV.Audit.Beverland2022.Semantic.Bindings.ArithmeticTransport
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwCall

/-!
# Coherent loaded multiplication in the Beverland source

The parsed two-pass call has the existing arithmetic action after tracing out its fresh
measurement records. The premises below are layout inequalities, table bounds, and the
unlookup table identity. The call's correctness is proved, not an input premise.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open CxGenvCongr GEFullStatePilot GEWordContract GERunway

qparmspec_def bvLoadedMultiplication from "FormalRV/Audit/Beverland2022/Beverland2022.prog"
  for "gMultiplicationRwLoaded"

theorem beverland_multiplication_contract : bvLoadedMultiplication = rwMul := rfl

/-- Exact parsed-call lowering and the proved shared contract. -/
theorem beverland_multiplication_parsedCall
    (F G dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt bvGadgets aenv (G + 6 * (wE + wM) + 40) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g,
            GExpr.lit L, GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az,
            GExpr.lit eb, GExpr.lit ew, GExpr.lit m, GExpr.lit nWin, GExpr.lit nW,
            GExpr.lit tSize, GExpr.lit ctrl, GExpr.lit cb] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block bvLoadedMultiplication bvDefs
          (F + 3 * ((bits + g - 1) / g - 1) + 14) c dim C := by
  obtain ⟨C, hl, hr⟩ := rm_parsedCall F G dim wE wM W bits g L pb wb ob az eb ew m
    nWin nW tSize ctrl cb T tb c hc aenv hT htb harrT harr eenv venv
  refine ⟨C, ?_, ?_⟩
  · rw [beverland_arithmetic_elab aenv _ eenv _ (by
      simp [callNames, resolved, isRev, revMark, dropRev, importedArithmeticNames])]
    exact hl
  · simpa only [beverland_multiplication_contract,
      beverland_arithmetic_definitions] using hr

/-- Concrete geometry and table conditions imply the parsed call's coherent marginal action. -/
theorem beverland_multiplication_action
    (F G dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (layout : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb)
    (hTW : ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2)
        (((2 * m + p) * nW + k) * tSize) T tb)
    (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt bvGadgets aenv (G + 6 * (wE + wM) + 40) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g,
            GExpr.lit L, GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az,
            GExpr.lit eb, GExpr.lit ew, GExpr.lit m, GExpr.lit nWin, GExpr.lit nW,
            GExpr.lit tSize, GExpr.lit ctrl, GExpr.lit cb] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ MargAction C
          (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
            (2 * nW * laM (wE + wM) W))
          (restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)))
          (fun z ↦ setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM)
            ctrl (eb + ew * wE) m nW tSize wE wM z) cb
              (cb + 2 * nW * laM (wE + wM) W - cb) 0) := by
  obtain ⟨C, hl, hr⟩ := beverland_multiplication_parsedCall F G dim wE wM W bits g L
    pb wb ob az eb ew m nWin nW tSize ctrl cb T tb c hc aenv hT htb harrT harr eenv venv
  refine ⟨C, hl, ?_⟩
  apply rm_rowAction F dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb
    T c hc harrT layout
  · intro amplitude
    simpa only [Nat.add_assoc] using
      rm_req (F + 3 * ((bits + g - 1) / g - 1) + 6) (ampCtx c amplitude)
        (hc.amp amplitude) harrT harr layout hTW hTab
  · simpa only [beverland_multiplication_contract,
      beverland_arithmetic_definitions] using hr

#verify_clean beverland_multiplication_parsedCall
#verify_clean beverland_multiplication_action

end FormalRV.Audit.Beverland2022.Semantic
