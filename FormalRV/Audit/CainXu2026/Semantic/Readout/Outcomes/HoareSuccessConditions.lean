import FormalRV.Audit.CainXu2026.Semantic.Contracts.HoareTerminalAdmission
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwFactors

/-!
# Cain–Xu success-bound premises from the top row

This module derives the arithmetic and number-theoretic premises of the success bound from Cain–Xu's parsed
top row. The factor clauses are Ekerå's offset reduction (ePrint 2017/1122, App. A.2),
`p + q = ehSum(ehD, ehM) = 2(ehD + 2^ehM + 1)`, decoded by the shared decoder in Cain–Xu's own define table
(`cx_offset_defs`, `factor_fields_of_top`, `factorization_of_top`); the scalar conditions come from
`scalars_of_top`, and the period clause reuses the shared proof (`period_of_top`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareSuccessConditions
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires
open GERunway (OffsetFactorDefs factorFieldsO factorization_of_fieldsD)
open ProgramProof (cxDefs cxTopReq)

/-- CainXu's table carries the offset factor defines -/
theorem cx_offset_defs : OffsetFactorDefs cxDefs "nn" := ⟨by decide, rfl, rfl, rfl⟩

theorem factor_fields_of_top (F : Nat) (c : Ctx)
    (htop : SProp'.holds cxDefs F c cxTopReq.requires) :
    SProp'.holds cxDefs F c factorFieldsO := by
  unfold cxTopReq at htop
  simp only [factorFieldsO, GERunway.rootClauseO, primeClause, GERunway.factorExprO,
    GERunway.sumExpr, factorName, Bool.false_eq_true, ↓reduceIte, List.foldr,
    SProp'.holds] at htop ⊢
  tauto

/-- distinct primes `p, q` with `N = pq` and `p + q = 2(ehD + 2^ehM + 1)` -/
theorem factorization_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 2) c cxTopReq.requires) :
    let p := factorN false (2 * (v "ehD" + 2 ^ v "ehM" + 1)) (v "N")
    let q := factorN true (2 * (v "ehD" + 2 ^ v "ehM" + 1)) (v "N")
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ v "N" = p * q ∧ 2 * (v "ehD" + 2 ^ v "ehM" + 1) = p + q :=
  factorization_of_fieldsD cxDefs cx_offset_defs F _ _ _ c (hv "ehD") (hv "ehM") (hv "N")
    (factor_fields_of_top _ c htop)

private def scalarFields : SProp' :=
  ([.cmp .lt (.lit 1) (.var "g"), .cmp .lt (.var "g") (.var "N"),
    .cmp .eq (.mod (.mul (.var "g") (.var "gInv")) (.var "N")) (.lit 1),
    .cmp .le (.lit 1) (.var "ehL"), .cmp .le (.lit 2) (.var "ehM"),
    .cmp .lt (.var "ehD") (.pow (.lit 2) (.var "ehM")),
    .cmp .eq (.var "nA") (.add (.var "ehL") (.var "ehM")),
    .cmp .le (.mul (.pow (.lit 4) (.add (.var "ehB") (.lit 1)))
      (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))) (.pow (.lit 2) (.var "cm")),
    .cmp .le (.lit 5) (.var "nA"), .cmp .lt (.lit 0) (.var "ehA"),
    .cmp .lt (.lit 0) (.var "ehR0"), .cmp .le (.var "ehR0") (.pow (.lit 2) (.var "ehM")),
    .cmp .eq (.mod (.var "N") (.lit 2)) (.lit 1)] : List SProp').foldr .and .tt

structure ScalarConditions (v : String → Nat) : Prop where
  modulus_gt_one : 1 < v "N"
  coprime : (v "g").Coprime (v "N")
  inverse : v "g" * v "gInv" % v "N" = 1 % v "N"
  short_word_positive : 0 < v "ehL"
  precision : 2 ≤ v "ehM"
  sum_bound : v "ehD" < 2 ^ v "ehM"
  first_word : v "nA" = v "ehL" + v "ehM"
  padding_budget : 4 ^ (v "ehB" + 1) * (2 * v "numMults" * v "numWinMul") ≤ 2 ^ v "cm"
  first_width : 5 ≤ v "nA"
  radius_positive : 0 < v "ehA"
  short_positive : 0 < v "ehR0"
  short_bound : v "ehR0" ≤ 2 ^ v "ehM"
  modulus_odd : v "N" % 2 = 1

theorem scalars_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs F c cxTopReq.requires) : ScalarConditions v := by
  have hs : SProp'.holds cxDefs F c scalarFields := by
    unfold cxTopReq at htop
    simp only [scalarFields, List.foldr, SProp'.holds] at htop ⊢
    tauto
  simp only [scalarFields, List.foldr, SProp'.holds] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := hs
  have x (s : String) := valN_var cxDefs F c s (v s) (hv s)
  have p2 (s : String) := valN_pow cxDefs F c (.lit 2) (.var s) 2 (v s) (evalF_lit_any _ _ _ _) (x s)
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x "g") h1
  have hn := lt_of_holds _ _ _ _ _ _ _ (x "g") (x "N") h2
  have hN : 1 < v "N" := by omega
  have hi' := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x "g") (x "gInv")) (x "N") (by omega))
    (evalF_lit_any _ _ _ _) h3
  have hi : v "g" * v "gInv" % v "N" = 1 % v "N" := by rw [hi', Nat.mod_eq_of_lt hN]
  have hl := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x "ehL") h4
  have hm := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x "ehM") h5
  have hd := lt_of_holds _ _ _ _ _ _ _ (x "ehD") (p2 "ehM") h6
  have hna := eq_of_holds _ _ _ _ _ _ _ (x "nA") (evalF_add_nat _ _ _ _ _ _ _ (x "ehL") (x "ehM")) h7
  have hb := le_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 4 _ (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _ (x "ehB") (evalF_lit_any _ _ _ _)))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x "numMults"))
        (x "numWinMul")))
    (p2 "cm") h8
  have h5' := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x "nA") h9
  have hA := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x "ehA") h10
  have hR := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x "ehR0") h11
  have hRM := le_of_holds _ _ _ _ _ _ _ (x "ehR0") (p2 "ehM") h12
  have ho := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ 2 (x "N") (evalF_lit_any _ _ _ _) (by decide)) (evalF_lit_any _ _ _ _) h13
  exact ⟨hN, Nat.coprime_of_mul_modEq_one (v "gInv") hi, hi, by omega, hm, hd, hna, hb, h5', hA,
    hR, hRM, ho⟩

theorem period_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs F c cxTopReq.requires) :
    ∀ t < 2 ^ v "nA" + v "ehD" * (2 ^ v "ehL" - 1),
      t = 0 ∨ v "g" ^ t % v "N" ≠ 1 := by
  have h := (scalars_of_top F c v hv htop).modulus_gt_one
  apply period_guard_of_clause cxDefs F c _ _ _ _ _ (hv "nA") (hv "ehD") (hv "ehL")
    (hv "g") (hv "N") (by omega)
  unfold cxTopReq at htop
  simp only [periodClause, SProp'.holds] at htop ⊢
  repeat' first | assumption | obtain ⟨hfield, htop⟩ := htop

#verify_clean cx_offset_defs
#verify_clean factorization_of_top
#verify_clean scalars_of_top
#verify_clean period_of_top
end FormalRV.Audit.CainXu2026.HoareSuccessConditions
