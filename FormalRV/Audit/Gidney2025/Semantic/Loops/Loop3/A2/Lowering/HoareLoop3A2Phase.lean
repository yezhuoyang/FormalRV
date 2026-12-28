import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2PostFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Contexts

/-!
# Conditional phase written in the A2 candidate

This module interprets the conditional phase actually written in the candidate QParamSpec: `sum_value`
evaluates its sum to `sumValue`, and `phase_value` shows that the phase is
`(-1)^(m * wrap(ell, sumValue))`. The same maintained ANF evaluator used by the arithmetic expression
supplies its bit.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Phase

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open AnfFold
open HoareLoop3StepValue (fuel addressExpr lookupExpr sumExpr lookup_value)
open HoareLoop3Address (copied)
open HoareCascadeFamily (packed)
open HoareLoop3A2PostFamily (phase)
open HoareModAddBackChain (wrap)

noncomputable def sumValue (v : String → Nat) (aenv : ArrEnv) : Nat :=
  (v "b" + anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
    (v "tOff") (copied v (v "x") (v "y") (v "addr")) (2 ^ (2 * v "w3"))) %
      2 ^ (v "ell" + 1)

theorem sum_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    SExpr.evalF gDefs (fuel F v - 1) c sumExpr = (sumValue v aenv : ℂ) := by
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
  exact valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "b")
    (by convert hl using 1; rfl))
    (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vw _)) (Nat.two_pow_pos _)

theorem phase_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    SExpr.evalF gDefs (fuel F v) c phase =
      (-1 : ℂ) ^ (v "m" * wrap (v "ell") (sumValue v aenv)) := by
  have hf : fuel F v - 1 + 1 = fuel F v := by unfold fuel; omega
  have hb := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at (fuel F v - 1) c
    sumExpr (.var "ell") (sumValue v aenv) (v "ell")
    (sum_value F c v hv aenv ht) (valN_var _ _ _ _ _ (hv "ell"))
  rw [hf] at hb
  have he : SExpr.evalF gDefs (fuel F v) c
      (.mul (.var "m") (.app "bit" [sumExpr, .var "ell"])) =
        ((v "m" * wrap (v "ell") (sumValue v aenv) : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "m")) hb
  rw [phase, evalF_pow_any, he, toI_natCast, evalF_neg_any, evalF_lit_any]
  simp only [Nat.cast_one, zpow_natCast]

#verify_clean sum_value
#verify_clean phase_value

end FormalRV.Audit.Gidney2025.HoareLoop3A2Phase
