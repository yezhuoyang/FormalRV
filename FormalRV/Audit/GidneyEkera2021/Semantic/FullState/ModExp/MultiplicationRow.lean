import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationWords
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplyAddRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationRow

/-!
# The parsed row words of `gMultiplicationRwLoaded`

This module states the words of the `gMultiplicationRwLoaded` row, reading `geMulP` and `geMulW`
through the production value lemma: the input and output words (`mulPreEc`, `mulQEc`, `mulHI`), the
pass arguments (`mulArgsc`) and the binding lists (`mulBinds`, `mulBindsC`, `mulBinds_sub`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationRow`.
-/

set_option autoImplicit false

/-! ### `gMultiplicationRwLoaded`: the parsed row -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.WordContract
open Matrix
open FormalRV.Audit.SharedGadgets.HoareLoadedStateValue (mulPN mulWN)
open FormalRV.QParamSpec.DefCongr (DefAgreeOn)

/-! #### The parsed row -/

section MulValues

variable {dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb : Nat}

theorem mulBinds_sub {cc : Ctx}
    (h : Binds cc (mulBinds dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb)) :
    Binds cc (mulBindsC "ctrl" dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb) :=
  h.mono (by simp)

section Generic

variable {ctrlN : String}

theorem mulNR_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (mulBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc mulNRE = ((2 * nW * laM (wE + wM) W : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (h.get "numWinMul" nW)))
    (measLookupAdd_newA F cc _ _ (appsOf_add2 "wExp" "wMul") (appsOf_var "W")
      (fun f ↦ maW_value cc (h.get "wExp" wE) (h.get "wMul" wM) _ f)
      (fun f ↦ valN_var _ _ _ _ _ (h.get "W" W)))

theorem mulNR_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (mulBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb)) :
    SExpr.evalF de (F + 4) cc mulNRE = ((2 * nW * laM (wE + wM) W : Nat) : ℂ) := by
  rw [lw_ev de hde _ _ (by simp [FormalRV.QParamSpec.DefCongr.CallsWithin,
    FormalRV.QParamSpec.DefCongr.SExpr.appsOf, mulNRE, lwWE, lwBuild, laBuild]) cc]
  exact mulNR_valueC F cc h

theorem mulPreEc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    {Z : SExpr} {z : Nat}
    (h : Binds cc (mulBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ)) :
    SExpr.evalF de (F + 7) cc (mulPreEc ctrlN Z) =
      (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W) z : ℂ) :=
  setReg_value de ((hde _ (by simp [lwBuild, laBuild])).symm.trans new_setReg_lookup) (F + 6)
    cc _ _ _ _ _ cb (2 * nW * laM (wE + wM) W) 0
    (maClrEc_valueD de hde F cc (h.mono (by simp)) hZ) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (mulNR_valueCD de hde (F + 2) cc h) (evalF_lit_any _ _ _ _)

theorem mulHI_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (mulBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb)) :
    SExpr.evalF de (F + 4) cc mulHI = ((cb + 2 * nW * laM (wE + wM) W : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (mulNR_valueCD de hde F cc h)

theorem mulHI_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (mulBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc mulHI = ((cb + 2 * nW * laM (wE + wM) W : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (mulNR_valueC F cc h)

end Generic

theorem mulNR_value (F : Nat) (cc : Ctx)
    (h : Binds cc (mulBinds dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc mulNRE = ((2 * nW * laM (wE + wM) W : Nat) : ℂ) :=
  mulNR_valueC F cc (mulBinds_sub h)

theorem mulHI_value (F : Nat) (cc : Ctx)
    (h : Binds cc (mulBinds dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc mulHI = ((cb + 2 * nW * laM (wE + wM) W : Nat) : ℂ) :=
  mulHI_valueC F cc (mulBinds_sub h)

end MulValues

#verify_clean mulBinds_sub
#verify_clean mulPreEc_valueD
#verify_clean mulHI_valueCD

end FormalRV.Audit.GidneyEkera2021.FullState
