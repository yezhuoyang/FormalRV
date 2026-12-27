import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1LookupContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Lookup

/-!
# Executed ANF table against the first loop's arithmetic lookup

This module connects the executed ANF table to the arithmetic lookup required by the actual first-loop
source row. `table_agreement` shows that every executed ANF lookup (`actual`, the source's `lookupVal` at
the window's table offset) equals the arithmetic source lookup (`intended`, `lookup1`) under the parsed
table law. Both sides are interpreted by their maintained value proofs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareLoop1LookupAgreement

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets gL1Req)
open HoareLoop1LookupContract (callEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1Lookup AnfFold HoareDlogTables

def fuel (F : Nat) (v : String → Nat) :=
  F + anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 + v "w1" + 7

def offset : SExpr := .add (.var "tOff") (.mul (.var "j") (.pow (.lit 2) (.var "w1")))

def actual : SExpr := .app "lookupVal" [.var "w1", .var "D", offset, .var "addr"]

def intended : SExpr := .app "lookup1"
  [.var "P", .var "mx", .var "D", .var "w1", .var "i", .var "j", .var "addr"]

/-- Every executed ANF lookup equals the arithmetic source lookup, under the parsed table law. -/
theorem table_agreement (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL1Req.requires)
    (tanf : Nat → Nat) (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ))
    (T : Tables) (hT : T.At c)
    (j addr : Nat) (hj : j < v "W1") (ha : addr < 2 ^ v "w1") :
    anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") addr (2 ^ v "w1") =
      delta T (v "P") (v "W1") (v "D") (v "w1") (v "i") j addr % 2 ^ v "D" := by
  have hs : SProp'.holds gDefs (fuel F v) c
      (.allLt "j" (.var "W1") (.allLt "addr" (.pow (.lit 2) (.var "w1"))
        (.cmp .eq actual intended))) := by
    unfold gL1Req at hr
    simp only [SProp'.holds] at hr ⊢
    tauto
  let cc := (c.withVar "j" (j : ℂ)).withVar "addr" (addr : ℂ)
  have hvars (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :
      cc.lookupVar s = (v s : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hsj, Ne.symm hsa] using! hv s
  have vv (f : Nat) (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :=
    valN_var gDefs f cc s (v s) (hvars s hsj hsa)
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vo (f : Nat) : SExpr.evalF gDefs f cc offset =
      ((v "tOff" + j * 2 ^ v "w1" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv f _ (by decide) (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ (vj f)
        (valN_pow _ _ _ _ _ 2 (v "w1") (evalF_lit_any _ _ _ _)
          (vv f _ (by decide) (by decide))))
  have hs' := hs j (by
    rw [valN_toN (valN_var _ _ _ _ _ (hv "W1"))]
    exact hj)
  have he := hs' addr (by
    rw [valN_toN (valN_pow gDefs (fuel F v) (c.withVar "j" (j : ℂ)) _ _ 2 (v "w1")
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (by
        simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w1")))]
    exact ha)
  simp only [SProp'.holds, CmpOp.rel] at he
  have hl := lookupVal_value_at tanf (v "w1") (v "D")
    (v "tOff" + j * 2 ^ v "w1") addr (F + v "w1" + 7) cc ht
    (.var "w1") (.var "D") offset (.var "addr")
    (fun f ↦ vv f _ (by decide) (by decide)) (fun f ↦ vv f _ (by decide) (by decide)) vo va
  have hi := lookup1_app_value (F + anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2) cc
    (.var "P") (.var "mx") (.var "D") (.var "w1") (.var "i") (.var "j") (.var "addr")
    (v "P") (v "mx") (v "D") (v "w1") (v "i") j addr T hT (v "W1")
    (hvars "W1" (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vv _ _ (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vv _ _ (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vj _) (va _)
  have hlf : F + v "w1" + 7 + anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 =
      fuel F v := by unfold fuel; omega
  rw [hlf] at hl
  change SExpr.evalF gDefs (fuel F v) cc actual = _ at hl
  change SExpr.evalF gDefs (fuel F v) cc intended = _ at hi
  change toI (SExpr.evalF gDefs (fuel F v) cc actual) =
    toI (SExpr.evalF gDefs (fuel F v) cc intended) at he
  rw [hl, hi, toI_natCast, toI_natCast] at he
  exact_mod_cast he

theorem xor_zero_bounded (n y : Nat) (hy : y < 2 ^ n) : xorNN n 0 y = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simp [testBit_xorNN 0 y n k hk]
  · have hp : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((xorNN_lt n 0 y).trans_le hp),
      Nat.testBit_lt_two_pow (hy.trans_le hp)]

#verify_clean table_agreement
#verify_clean xor_zero_bounded

end FormalRV.Audit.Gidney2025.HoareLoop1LookupAgreement
