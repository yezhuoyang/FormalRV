import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqRow
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeReq2

/-!
# Scalar facts of the `abOnePrime` row's `requires`

This module reads the `abOnePrime` row's `requires` as numbers: the unit's layout and the scalar bounds
its calls use, collected in `ABNum` and derived by `ab_num`. It follows Gidney2025's `OnePrimeReq2`
(`OPNum`, `op_num`).

`ABNum v` has the fields of Gidney2025's `OPNum v` with two weaker bounds, as the row states them:
`w3cl : W3a*w3 ≤ cl + 1` where `OPNum` has `W3a*w3 ≤ cl`, and `ellW4 : ell ≤ W4*w4` where `OPNum` has
`ell + 1 ≤ W4*w4`. The layout `OPGeo` is Gidney2025's. `OPNum v` gives `ABNum v` (`abNum_of_opNum`), and
`ABNum v` with the two stronger bounds gives `OPNum v` (`ABNum.opNum`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open ResourceProof (gDefs pAtN)
open HoarePrimeRecordWidth (widthInt width_app_value widthInt_nonneg)

/-- the scalar facts of the unit's `requires` its calls use -/
structure ABNum (v : String → Nat) : Prop where
  geo : OPGeo v
  D2 : 2 ≤ v "D"
  W3a2 : 2 ≤ v "W3a"
  w3cl : v "W3a" * v "w3" ≤ v "cl" + 1
  w3D : v "W3a" * v "w3" ≤ v "D"
  resW : v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase"
  W1pos : 0 < v "W1"
  w1two : 2 ≤ v "w1"
  mW1 : v "m" ≤ v "W1" * v "w1"
  W1m : v "W1" * v "w1" < v "m" + v "w1"
  off1 : v "offL1" = 0
  w4two : 2 ≤ v "w4"
  f1 : 1 ≤ v "f"
  ellW4 : v "ell" ≤ v "W4" * v "w4"
  ell2 : 2 ≤ v "ell"
  w3pos : 0 < v "w3"
  ellW3 : v "ell" ≤ v "W3b" * v "w3"
  trunc_f : v "trunc" ≤ 2 ^ v "f"
  addr_pp3 : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  addr_pp1 : v "addrBase" + v "w1" ≤ v "ppBase"
  addr_pp4 : v "addrBase" + v "w4" ≤ v "ppBase"
  pp_top1 : v "ppBase" + 2 ^ v "w1" ≤ v "top"
  pp_top3 : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top"
  pp_top4 : v "ppBase" + 2 ^ v "w4" ≤ v "top"
  res_pad : v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase"

/-- Gidney2025's scalar facts give this unit's: its two bounds are the weaker ones -/
theorem abNum_of_opNum {v : String → Nat} (N : OPNum v) : ABNum v :=
  ⟨N.geo, N.D2, N.W3a2, Nat.le_succ_of_le N.w3cl, N.w3D, N.resW, N.W1pos, N.w1two, N.mW1, N.W1m,
    N.off1, N.w4two, N.f1, Nat.le_of_succ_le N.ellW4, N.ell2, N.w3pos, N.ellW3, N.trunc_f,
    N.addr_pp3, N.addr_pp1, N.addr_pp4, N.pp_top1, N.pp_top3, N.pp_top4, N.res_pad⟩

/-- this unit's scalar facts with Gidney2025's two bounds are Gidney2025's -/
theorem ABNum.opNum {v : String → Nat} (N : ABNum v) (h3 : v "W3a" * v "w3" ≤ v "cl")
    (h4 : v "ell" + 1 ≤ v "W4" * v "w4") : OPNum v :=
  ⟨N.geo, N.D2, N.W3a2, h3, N.w3D, N.resW, N.W1pos, N.w1two, N.mW1, N.W1m, N.off1, N.w4two, N.f1,
    h4, N.ell2, N.w3pos, N.ellW3, N.trunc_f, N.addr_pp3, N.addr_pp1, N.addr_pp4, N.pp_top1,
    N.pp_top3, N.pp_top4, N.res_pad⟩

/-- the fourth loop has a window: `2 ≤ ell ≤ W4*w4` -/
theorem ABNum.W4pos {v : String → Nat} (N : ABNum v) : 0 < v "W4" := by
  rcases Nat.eq_zero_or_pos (v "W4") with h | h
  · have e := N.ellW4
    have := N.ell2
    rw [h, Nat.zero_mul] at e
    omega
  · exact h

/-- the fourth loop's bound at the residue's top qubit left out: `(ell - 1) + 1 ≤ W4*w4` -/
theorem ABNum.ellW4_low {v : String → Nat} (N : ABNum v) :
    v "ell" - 1 + 1 ≤ v "W4" * v "w4" := by
  have := N.ellW4
  have := N.ell2
  omega

theorem ab_num (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c abrow.requires) : ABNum v := by
  have hb : 2 ≤ v "D" ∧ v "cl" ≤ v "D" ∧ 2 ≤ v "W3a" ∧ v "i" < v "P" := by
    have hr' := hr
    unfold abrow at hr'
    simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, hv, toI_natCast] at hr'
    exact_mod_cast (show (2 : Int) ≤ v "D" ∧ (v "cl" : Int) ≤ v "D" ∧ (2 : Int) ≤ v "W3a" ∧
      (v "i" : Int) < v "P" from by tauto)
  obtain ⟨hD, hcl, hW3, hiP⟩ := hb
  have vwP : SExpr.evalF gDefs (F + 1) c (.app "cWidthPrimes" [(SExpr.var "P").sub (.var "i")]) =
      (((v "P" - v "i") * pW v : Nat) : ℂ) := by
    rw [width_app_value F c v _ (v "P" - v "i") hv (valN_sub _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (hv "P")) (valN_var _ _ _ _ _ (hv "i")) hiP.le),
      ← pW_int v hD hcl hW3]
    push_cast; ring
  have vp (n : String) := evalF_pow_two_var gDefs (F + 1) c n (v n) (hv n)
  have vp2 : SExpr.evalF gDefs (F + 1) c ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "w3"))) =
      ((2 ^ (2 * v "w3") : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv "w3")))
  unfold abrow at hr
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any, vp, vp2, vwP,
    evalF_var_any, evalF_lit_any, hv, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_sub hW3,
    toI_natCast] at hr
  have hi :
      (v "cl" : Int) ≤ v "D" ∧ (2 : Int) ≤ v "cl" ∧
      ((v "W3a" * v "w3" : Nat) : Int) ≤ ((v "cl" + 1 : Nat) : Int) ∧
      ((v "W3a" * v "w3" : Nat) : Int) ≤ v "D" ∧
      ((v "resBase" + 3 * (v "W3b" * v "w3") : Nat) : Int) ≤ v "helpBase" ∧
      (0 : Int) < v "W1" ∧ (2 : Int) ≤ v "w1" ∧ (v "m" : Int) ≤ ((v "W1" * v "w1" : Nat) : Int) ∧
      ((v "W1" * v "w1" : Nat) : Int) < ((v "m" + v "w1" : Nat) : Int) ∧ (v "offL1" : Int) = 0 ∧
      (2 : Int) ≤ v "w4" ∧ (1 : Int) ≤ v "f" ∧
      (v "ell" : Int) ≤ ((v "W4" * v "w4" : Nat) : Int) ∧ (2 : Int) ≤ v "ell" ∧
      (0 : Int) < v "w3" ∧ (v "ell" : Int) ≤ ((v "W3b" * v "w3" : Nat) : Int) ∧
      (v "trunc" : Int) ≤ ((2 ^ v "f" : Nat) : Int) ∧
      ((v "expBase" + v "m" : Nat) : Int) ≤ v "dlogBase" ∧
      ((v "dlogBase" + 3 * (v "D" + 2) : Nat) : Int) ≤ v "accBase" ∧
      ((v "accBase" + 3 * (v "f" + 2) : Nat) : Int) ≤ v "resBase" ∧
      ((v "resBase" + 3 * (v "ell" + 2) : Nat) : Int) ≤ v "helpBase" ∧
      ((v "helpBase" + 3 * (v "ell" + 2) : Nat) : Int) ≤ v "addrBase" ∧
      ((v "addrBase" + 2 * v "w3" : Nat) : Int) ≤ v "ppBase" ∧
      ((v "addrBase" + v "w1" : Nat) : Int) ≤ v "ppBase" ∧
      ((v "addrBase" + v "w4" : Nat) : Int) ≤ v "ppBase" ∧
      ((v "ppBase" + 2 ^ v "w1" : Nat) : Int) ≤ v "top" ∧
      ((v "ppBase" + 2 ^ (2 * v "w3") : Nat) : Int) ≤ v "top" ∧
      ((v "ppBase" + 2 ^ v "w4" : Nat) : Int) ≤ v "top" ∧
      (v "top" : Int) ≤ v "dim" ∧ (v "top" : Int) ≤ v "cb" ∧
      ((v "cb" + (v "P" - v "i") * pW v : Nat) : Int) ≤ v "recBase" ∧
      ((v "recBase" + (v "i" + 1) * ((v "W3a" - 2) * v "W3b" + 2) : Nat) : Int) ≤ v "recTop" ∧
      (v "recTop" : Int) ≤ v "dim" ∧
      ((v "resBase" + 3 * (v "W4" * v "w4") : Nat) : Int) ≤ v "addrBase" := by
    tauto
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34⟩ := hi
  have hrb : rb v + rs v ≤ v "recTop" := by
    have : ((v "recBase" + (v "i" + 1) * ((v "W3a" - 2) * v "W3b" + 2) : Nat) : Int) ≤
        v "recTop" := e32
    have h' : v "recBase" + (v "i" + 1) * ((v "W3a" - 2) * v "W3b" + 2) ≤ v "recTop" := by
      exact_mod_cast this
    unfold rb rs; rw [Nat.add_mul, one_mul] at h'; omega
  have n23 : v "addrBase" + 2 * v "w3" ≤ v "ppBase" := by exact_mod_cast e23
  have n27 : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top" := by exact_mod_cast e27
  have n31 : v "cb" + (v "P" - v "i") * pW v ≤ v "recBase" := by exact_mod_cast e31
  exact ⟨⟨by exact_mod_cast e2, by exact_mod_cast e1, hiP, by exact_mod_cast e18,
      by exact_mod_cast e19, by exact_mod_cast e20, by exact_mod_cast e21,
      by exact_mod_cast e22,
      le_trans (le_trans (Nat.le_add_right _ _) n23) (le_trans (Nat.le_add_right _ _) n27),
      by exact_mod_cast e29, by exact_mod_cast e30, n31,
      hrb, by exact_mod_cast e33⟩,
    hD, hW3, by exact_mod_cast e3, by exact_mod_cast e4, by exact_mod_cast e5,
    by exact_mod_cast e6, by exact_mod_cast e7, by exact_mod_cast e8, by exact_mod_cast e9,
    by exact_mod_cast e10, by exact_mod_cast e11, by exact_mod_cast e12, by exact_mod_cast e13,
    by exact_mod_cast e14, by exact_mod_cast e15, by exact_mod_cast e16, by exact_mod_cast e17,
    n23, by exact_mod_cast e24, by exact_mod_cast e25, by exact_mod_cast e26,
    n27, by exact_mod_cast e28, by exact_mod_cast e34⟩

#verify_clean ab_num

end FormalRV.Audit.AliceBob.Semantic.OnePrime
