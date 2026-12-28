import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.WitnessTables
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3ValueArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Address
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.ModAddBackRow
import FormalRV.Examples.Lookup.LookupGeneric

/-!
# Nested lookup and add-back expression of the third step

This module interprets the actual nested lookup/add-back expression at sufficient symbolic fuel. The
maintained ANF and add-back evaluators supply its arithmetic meaning. `addressExpr`, `lookupExpr`,
`sumExpr` and `resultExpr` spell the expression and `fuel` its fuel; `lookup_value` and
`result_value` evaluate it, without assuming a zero-fuel equation.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepValue

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open AnfFold
open HoareLoop3Address (copied)
open HoareCascadeFamily (packed)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.Program.GateLang (ArrEnv)

def addressExpr : SExpr := .app "bitXor" [.mul (.lit 2) (.var "w3"), .var "addr",
  .add (.var "y") (.mul (.pow (.lit 2) (.var "w3")) (.var "x"))]

def lookupExpr : SExpr := .app "lookupVal" [.mul (.lit 2) (.var "w3"),
  .add (.var "ell") (.lit 1), .var "tOff", addressExpr]

def sumExpr : SExpr := .mod (.add (.var "b") lookupExpr)
  (.pow (.lit 2) (.add (.var "ell") (.lit 1)))

def resultExpr : SExpr := .app "modAddBackVal" [.var "ell", .var "modulus", sumExpr]

def fuel (F : Nat) (v : String → Nat) :=
  F + 2 * v "w3" + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 3

/-- Evaluated call arguments may themselves contain defines; no zero-fuel equation is assumed. -/
theorem lookup_value (tanf : Nat → Nat) (a W tOff addr F : Nat) (c : Ctx)
    (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ)) (A B T D : SExpr)
    (hA : SExpr.evalF gDefs (F + anfFuel a W (2 ^ a) + 1) c A = (a : ℂ))
    (hB : SExpr.evalF gDefs (F + anfFuel a W (2 ^ a) + 1) c B = (W : ℂ))
    (hT : SExpr.evalF gDefs (F + anfFuel a W (2 ^ a) + 1) c T = (tOff : ℂ))
    (hD : SExpr.evalF gDefs (F + anfFuel a W (2 ^ a) + 1) c D = (addr : ℂ)) :
    SExpr.evalF gDefs (F + anfFuel a W (2 ^ a) + 2) c (.app "lookupVal" [A,B,T,D]) =
      (anfFoldN tanf a W tOff addr (2 ^ a) : ℂ) := by
  rw [FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr gDefs
    (F + anfFuel a W (2 ^ a) + 1) c "lookupVal" _ [.lit a, .lit W, .lit tOff, .lit addr]
    (by simp only [List.map_cons, List.map_nil, hA, hB, hT, hD, evalF_lit_any])]
  exact lookupVal_value_at tanf a W tOff addr F c ht _ _ _ _
    (fun _ ↦ evalF_lit_any _ _ _ _) (fun _ ↦ evalF_lit_any _ _ _ _)
    (fun _ ↦ evalF_lit_any _ _ _ _) (fun _ ↦ evalF_lit_any _ _ _ _)

theorem result_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    SExpr.evalF gDefs (fuel F v) c resultExpr =
      (HoareLoop3Middle.result v aenv (copied v (v "x") (v "y") (v "addr")) (v "b") : ℂ) := by
  have vv (f : Nat) (s : String) := valN_var gDefs f c s (v s) (hv s)
  have va (f : Nat) := evalF_mul_nat gDefs f c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv f "w3")
  have vw (f : Nat) := evalF_add_nat gDefs f c _ _ (v "ell") 1 (vv f "ell") (evalF_lit_any _ _ _ _)
  have hp (f : Nat) : SExpr.evalF gDefs f c
      (.add (.var "y") (.mul (.pow (.lit 2) (.var "w3")) (.var "x"))) =
      (packed (v "w3") (v "y") (v "x") : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv _ "y") (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv _ "w3")) (vv _ "x"))
  have hd := bitXor_value_at (v "addr") (packed (v "w3") (v "y") (v "x"))
    (2 * v "w3")
    (F + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3"))) c _ _ _
    (va _) (vv _ "addr") (hp _)
  have hd' : SExpr.evalF gDefs
      (F + 2 * v "w3" + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 1)
      c addressExpr = (copied v (v "x") (v "y") (v "addr") : ℂ) := by
    convert hd using 1
    · congr 1
      omega
    · rfl
  have hl := lookup_value (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1) (v "tOff")
    (copied v (v "x") (v "y") (v "addr")) (F + 2 * v "w3") c ht _ _ _ _
    (va _) (vw _) (vv _ "tOff") hd'
  obtain ⟨d, hf, hp, hb⟩ := ModAddBackRow.gModAddBackVal_lookup
  rw [resultExpr, show fuel F v = (fuel F v - 2) + 1 + 1 by unfold fuel; omega,
    evalF_app_any gDefs _ c "modAddBackVal" "modAddBackVal" _ d hf, hp, hb]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    evalF_var_any, hv]
  have hs' : SExpr.evalF gDefs (fuel F v - 2 + 1) c sumExpr =
      (((v "b" + anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
        (v "tOff") (copied v (v "x") (v "y") (v "addr")) (2 ^ (2 * v "w3"))) %
          2 ^ (v "ell" + 1) : Nat) : ℂ) := by
    -- The lookup and its argument are evaluated at the same structural fuel.
    exact valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "b")
      (by
        rw [show fuel F v - 2 + 1 = F + 2 * v "w3" +
          anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 by unfold fuel; omega]
        exact hl))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vw _)) (Nat.two_pow_pos _)
  rw [hs']
  let sum := (v "b" + anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
    (v "tOff") (copied v (v "x") (v "y") (v "addr")) (2 ^ (2 * v "w3"))) %
      2 ^ (v "ell" + 1)
  have he := HoareModAddBackSource.result_value (fuel F v - 2) (v "ell") (v "modulus") sum
    { c with vars := [("bits", (v "ell" : ℂ)), ("p", (v "modulus" : ℂ)),
      ("b", (sum : ℂ))] ++ c.vars } rfl rfl rfl
  refine he.trans ?_
  symm
  unfold HoareLoop3Middle.result HoareLoop3LookupArithmetic.operand
  rw [HoareConstAddChain.xor_zero_mod, Nat.mod_eq_of_lt (WitnessTables.anfFoldN_lt _ _ _ _ _ _),
    Nat.add_comm]

#verify_clean result_value

end FormalRV.Audit.Gidney2025.HoareLoop3StepValue
