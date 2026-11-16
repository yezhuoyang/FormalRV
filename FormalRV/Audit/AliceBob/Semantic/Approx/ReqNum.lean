import FormalRV.Audit.AliceBob.Semantic.Approx.ReqRow
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxLab

/-!
# Scalar facts of the `abApproxModexp` row's `requires`

This module reads the `abApproxModexp` row's `requires` as numbers. `ApproxNum u` collects the scalar
clauses that the layouts and the callees' `requires` read, with the record clause read through the
approximate width (`crec`) and the truncation modulus as a number (`m_pos`, `m_trunc`); `ab_approx_num`
derives it from `abarow.requires`.

From `ApproxNum u` follow the layouts Gidney2025's proof of the `gApproxModexp` row reads off its own
`requires` (`Composition/ApproxModexp/ApproxReq2`, `ApproxRun3`): the prime loop's layout `PGeo u`
(`ApproxNum.geo`) and the layout `ALay u` of the master label (`ApproxNum.lay`). Neither of the two
clauses in which the row differs from `gApproxModexp`'s, clauses 15 and 20, is among these facts: they
are clauses of the prime loop's `requires` (`ReqCall.ab_a_prow`), from which `Primes/Req` and
`Primes/CallRow` read each prime's scalar facts and modulus tables.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Approx

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open ApproxFramed (ALay cwa_value)
open PrimesFramed (PGeo mt_at)
open OnePrimeFramed (holds_conj pW rs)
open ResourceProof (gDefs)
open HoareTailRow (tailWidth)

/-- the scalar facts of the row's `requires` that the layouts and the callees' `requires` read -/
structure ApproxNum (u : String → Nat) : Prop where
  mb_pos : 0 < u "maskBits"
  mb_f : u "maskBits" ≤ u "f" + 1
  w1two : 2 ≤ u "w1"
  D2 : 2 ≤ u "D"
  P_pos : 0 < u "P"
  clD : u "cl" ≤ u "D"
  W3a2 : 2 ≤ u "W3a"
  mb_trunc : 2 ^ u "maskBits" ≤ u "trunc"
  trunc_f : u "trunc" ≤ 2 ^ u "f"
  exp_dlog : u "expBase" + u "m" ≤ u "dlogBase"
  dlog_acc : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase"
  acc_res : u "accBase" + 3 * (u "f" + 2) ≤ u "resBase"
  res_help : u "resBase" + 3 * (u "ell" + 2) ≤ u "helpBase"
  help_addr : u "helpBase" + 3 * (u "ell" + 2) ≤ u "addrBase"
  addr_pp1 : u "addrBase" + u "w1" ≤ u "ppBase"
  pp_top1 : u "ppBase" + 2 ^ u "w1" ≤ u "top"
  top_dim : u "top" ≤ u "dim"
  top_cb : u "top" ≤ u "cb"
  crec : u "cb" + (u "P" * pW u + tailWidth u) ≤ u "recBase"
  rec_top : u "recBase" + u "P" * ((u "W3a" - 2) * u "W3b" + 2) ≤ u "recTop"
  recTop_dim : u "recTop" ≤ u "dim"
  m_pos : 1 ≤ u "modN" / 2 ^ u "shT"
  m_trunc : u "modN" / 2 ^ u "shT" ≤ u "trunc"

/-! ### The layouts -/

/-- the prime loop's layout, from the row's scalar facts -/
theorem ApproxNum.geo {u : String → Nat} (N : ApproxNum u) : PGeo u := by
  have h28 := N.res_help; have h29 := N.help_addr; have h31 := N.addr_pp1
  have h33 := N.pp_top1; have h38 := N.crec
  have hrs : rs u = (u "W3a" - 2) * u "W3b" + 2 := rfl
  have h2w := Nat.two_pow_pos (u "w1")
  exact ⟨N.P_pos, N.exp_dlog, N.dlog_acc, N.acc_res, by omega, by omega, N.top_dim, N.top_cb,
    by omega, by rw [hrs]; exact N.rec_top, N.recTop_dim, N.trunc_f, N.mb_pos, N.mb_trunc, N.mb_f,
    by omega, by omega, by omega, N.m_pos, N.m_trunc⟩

/-- the layout the master label's lemmas read, from the row's scalar facts -/
theorem ApproxNum.lay {u : String → Nat} (N : ApproxNum u) : ALay u :=
  ⟨N.geo, N.crec, N.pp_top1, N.addr_pp1⟩

/-! ### The row's `requires` as numbers -/

section num
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abarow.requires)
include hFL hu hr

/-- the row's `requires` gives its scalar facts -/
theorem ab_approx_num : ApproxNum u := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have A (a b : SExpr) (x y : Nat) (ha : SExpr.evalF gDefs FL c a = (x : ℂ))
      (hb : SExpr.evalF gDefs FL c b = (y : ℂ)) := evalF_add_nat gDefs FL c a b x y ha hb
  have M (a b : SExpr) (x y : Nat) (ha : SExpr.evalF gDefs FL c a = (x : ℂ))
      (hb : SExpr.evalF gDefs FL c b = (y : ℂ)) := evalF_mul_nat gDefs FL c a b x y ha hb
  have P2 (b : SExpr) (k : Nat) (hb : SExpr.evalF gDefs FL c b = (k : ℂ)) :=
    valN_pow gDefs FL c (.lit 2) b 2 k (L 2) hb
  have C (n : Nat) := holds_conj gDefs FL c n _ hr
  have M3 (s : String) (n : Nat) := M _ _ _ _ (L 3) (A _ _ _ _ (VC s) (L n))
  have hMt := mt_at FL (by omega) c u (hu "modN") (hu "shT")
  have p4 : 2 ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "D") (C 4)
  have p10 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl") (VC "D") (C 10)
  have p13 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "W3a") (C 13)
  have p38 : u "cb" + (u "P" * pW u + tailWidth u) ≤ u "recBase" := by
    obtain ⟨G, rfl⟩ : ∃ G, FL = G + 2 := ⟨FL - 2, by omega⟩
    exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "cb"))
      (cwa_value G c u hu (.var "P") (u "P") (valN_var _ _ _ _ _ (hu "P")) p4 p10 p13))
      (valN_var _ _ _ _ _ (hu "recBase")) (holds_conj _ _ _ 38 _ hr)
  exact
    { mb_pos := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "maskBits") (C 0)
      mb_f := le_of_holds _ _ _ _ _ _ _ (VC "maskBits") (A _ _ _ _ (VC "f") (L 1)) (C 1)
      w1two := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w1") (C 3)
      D2 := p4
      P_pos := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "P") (C 5)
      clD := p10
      W3a2 := p13
      mb_trunc := le_of_holds _ _ _ _ _ _ _ (P2 _ _ (VC "maskBits")) (VC "trunc") (C 23)
      trunc_f := le_of_holds _ _ _ _ _ _ _ (VC "trunc") (P2 _ _ (VC "f")) (C 24)
      exp_dlog := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "expBase") (VC "m")) (VC "dlogBase")
        (C 25)
      dlog_acc := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "dlogBase") (M3 "D" 2)) (VC "accBase")
        (C 26)
      acc_res := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "accBase") (M3 "f" 2)) (VC "resBase")
        (C 27)
      res_help := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "resBase") (M3 "ell" 2))
        (VC "helpBase") (C 28)
      help_addr := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "helpBase") (M3 "ell" 2))
        (VC "addrBase") (C 29)
      addr_pp1 := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "addrBase") (VC "w1")) (VC "ppBase")
        (C 31)
      pp_top1 := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "ppBase") (P2 _ _ (VC "w1"))) (VC "top")
        (C 33)
      top_dim := le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "dim") (C 36)
      top_cb := le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "cb") (C 37)
      crec := p38
      rec_top := le_of_holds _ _ _ _ _ _ _ (A _ _ _ _ (VC "recBase") (M _ _ _ _ (VC "P")
        (A _ _ _ _ (M _ _ _ _ (valN_sub _ _ _ _ _ _ _ (VC "W3a") (L 2) p13) (VC "W3b")) (L 2))))
        (VC "recTop") (C 39)
      recTop_dim := le_of_holds _ _ _ _ _ _ _ (VC "recTop") (VC "dim") (C 40)
      m_pos := le_of_holds _ _ _ _ _ _ _ (L 1) hMt (C 47)
      m_trunc := le_of_holds _ _ _ _ _ _ _ hMt (VC "trunc") (C 48) }

end num

#verify_clean ApproxNum.geo
#verify_clean ApproxNum.lay
#verify_clean ab_approx_num

end FormalRV.Audit.AliceBob.Semantic.Approx
