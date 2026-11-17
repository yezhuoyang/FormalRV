import FormalRV.Audit.AliceBob.Semantic.Primes.Row
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqCall2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLoop3

/-!
# Each prime's `abOnePrime` requirement from the `abPrimes` requirement

This module reads the `abPrimes` row's `requires` as numbers and derives each prime's `abOnePrime`
requirement from it. It follows Gidney2025's `PrimesRow/PrimesReq2` (`p_layout`, `prime_req`) and the
layout part of `PrimesRow/PrimesLoop1` (`p_geo`).

- `ab_p_layout` and `ab_p_geo` give the loop's layout facts. Neither `W3a*w3 ≤ cl + 1` nor
  `ell ≤ W4*w4` is among them, so the ordering facts are Gidney2025's structure `PGeo u`.
- `ab_prime_req` gives the `k`-th prime's `abOnePrime` requirement at Gidney2025's call context
  `ck c u k`: the callee's per-prime clauses are the caller's at that prime (Gidney2025's `via_loop`),
  its global clauses the caller's (`ab_via_glob`), and its record-layout clauses the caller's layout
  read at that prime's record base. The two clauses that differ from Gidney2025's are global clauses:
  clause 9 of the callee is clause 13 of the caller, and clause 21 of the callee is clause 18 of the
  caller.
- `ab_prime_req_unit` states the same at the unit's fuel, `ab_prime_num` gives the unit's scalar facts
  `ABNum (vk u k)` at Gidney2025's per-prime values `vk u k`, and `ab_prime_p` the bounds on the `k`-th
  prime.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open OnePrimeFramed (conj holds_conj cwE pW rs)
open FormalRV.Audit.AliceBob.Semantic.OnePrime (abrow abrow_nconj ABNum ab_num)

/-- a clause of `abOnePrime` that is a global clause of `abPrimes` holds at each prime's context -/
theorem ab_via_glob (c : Ctx) (u : String → Nat) (k FL : Nat)
    (hr : SProp'.holds gDefs FL c abprow.requires) (j n : Nat)
    (hj : conj j abrow.requires = conj n abprow.requires)
    (hok : okFree ["i", "cb"] (conj n abprow.requires) = true) :
    SProp'.holds gDefs FL (ck c u k) (conj j abrow.requires) := by
  rw [hj]
  exact (holds_free FL ["i", "cb"] _ hok (ck c u k) c (ag_glob c u k)).mpr
    (holds_conj _ _ _ n _ hr)

section req
variable (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abprow.requires)
include hFL hu hr

/-- the layout facts of the `abPrimes` row the record clauses use -/
theorem ab_p_layout :
    2 ≤ u "D" ∧ u "cl" ≤ u "D" ∧ 2 ≤ u "W3a" ∧ u "top" ≤ u "cb" ∧
      u "cb" + u "P" * pW u ≤ u "recBase" ∧
      u "recBase" + u "P" * ((u "W3a" - 2) * u "W3b" + 2) ≤ u "recTop" ∧
      0 < u "maskBits" ∧ 2 ^ u "maskBits" ≤ u "trunc" ∧
      1 ≤ (u "modN" / 2 ^ u "shT") ∧ u "modN" / 2 ^ u "shT" ≤ u "trunc" := by
  have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
  have p2 : 2 ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (VC "D" _)
    (holds_conj _ _ _ 2 _ hr)
  have p8 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl" _) (VC "D" _)
    (holds_conj _ _ _ 8 _ hr)
  have p11 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (VC "W3a" _)
    (holds_conj _ _ _ 11 _ hr)
  have hM : 1 ≤ (u "modN" / 2 ^ u "shT") := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1)
    (mt_at FL hFL c u (hu "modN") (hu "shT")) (holds_conj _ _ _ 46 _ hr)
  refine ⟨p2, p8, p11, ?_, ?_, ?_, ?_, ?_, hM, ?_⟩
  · exact le_of_holds _ _ _ _ _ _ _ (VC "top" _) (VC "cb" _) (holds_conj _ _ _ 37 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "cb" _)
      (cw_at FL hFL c u hu p2 p8 p11 _ _ (VC "P" _))) (VC "recBase" _) (holds_conj _ _ _ 38 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "recBase" _)
      (evalF_mul_nat _ _ _ _ _ _ _ (VC "P" _) (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (VC "W3a" _) (evalF_lit_any _ _ _ _) p11) (VC "W3b" _))
        (evalF_lit_any _ _ _ _)))) (VC "recTop" _) (holds_conj _ _ _ 39 _ hr)
  · exact lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (VC "maskBits" _)
      (holds_conj _ _ _ 21 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (VC "maskBits" _)) (VC "trunc" _) (holds_conj _ _ _ 23 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (mt_at FL hFL c u (hu "modN") (hu "shT")) (VC "trunc" _)
      (holds_conj _ _ _ 47 _ hr)

/-- the ordering facts of the `abPrimes` row's `requires` are Gidney2025's -/
theorem ab_p_geo : PGeo u := by
  obtain ⟨p2, p8, p11, p37, p38, p39, p21, p23, pM, pMt⟩ := ab_p_layout FL hFL c u hu hr
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have A (s : String) (n : Nat) := evalF_add_nat _ _ _ _ _ _ _ (VC s) (L n)
  have M3 (s : String) (n : Nat) := evalF_mul_nat _ _ _ _ _ _ _ (L 3) (A s n)
  have p3 : 0 < u "P" := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "P") (holds_conj _ _ _ 3 _ hr)
  have p24 : u "trunc" ≤ 2 ^ u "f" := le_of_holds _ _ _ _ _ _ _ (VC "trunc")
    (valN_pow _ _ _ _ _ _ _ (L 2) (VC "f")) (holds_conj _ _ _ 24 _ hr)
  have p25 : u "expBase" + u "m" ≤ u "dlogBase" := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (VC "expBase") (VC "m")) (VC "dlogBase") (holds_conj _ _ _ 25 _ hr)
  have p26 : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase" := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (VC "dlogBase") (M3 "D" 2)) (VC "accBase") (holds_conj _ _ _ 26 _ hr)
  have p27 : u "accBase" + 3 * (u "f" + 2) ≤ u "resBase" := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (VC "accBase") (M3 "f" 2)) (VC "resBase") (holds_conj _ _ _ 27 _ hr)
  have p28 : u "resBase" + 3 * (u "ell" + 2) ≤ u "helpBase" := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase") (M3 "ell" 2)) (VC "helpBase")
    (holds_conj _ _ _ 28 _ hr)
  have p29 : u "helpBase" + 3 * (u "ell" + 2) ≤ u "addrBase" := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (VC "helpBase") (M3 "ell" 2)) (VC "addrBase")
    (holds_conj _ _ _ 29 _ hr)
  have p31 : u "addrBase" + u "w1" ≤ u "ppBase" := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (VC "addrBase") (VC "w1")) (VC "ppBase") (holds_conj _ _ _ 31 _ hr)
  have p33 : u "ppBase" + 2 ^ u "w1" ≤ u "top" := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase") (valN_pow _ _ _ _ _ _ _ (L 2) (VC "w1"))) (VC "top")
    (holds_conj _ _ _ 33 _ hr)
  have p36 : u "top" ≤ u "dim" := le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "dim")
    (holds_conj _ _ _ 36 _ hr)
  have p40 : u "recTop" ≤ u "dim" := le_of_holds _ _ _ _ _ _ _ (VC "recTop") (VC "dim")
    (holds_conj _ _ _ 40 _ hr)
  have p22 : u "maskBits" ≤ u "f" + 1 := le_of_holds _ _ _ _ _ _ _ (VC "maskBits") (A "f" 1)
    (holds_conj _ _ _ 22 _ hr)
  have hrs : rs u = (u "W3a" - 2) * u "W3b" + 2 := rfl
  exact ⟨p3, p25, p26, p27, by omega,
    le_trans (by omega : u "helpBase" ≤ u "ppBase") (le_trans (Nat.le_add_right _ _) p33), p36,
    p37, p38, by rw [hrs]; exact p39, p40, p24,
    p21, p23, p22, by omega, by omega, le_trans (Nat.le_add_right _ _) p33, pM, pMt⟩

/-- the `k`-th prime's `abOnePrime` requirement at its call context -/
theorem ab_prime_req (k : Nat) (hk : k < u "P") :
    SProp'.holds gDefs FL (ck c u k) abrow.requires := by
  obtain ⟨p2, p8, p11, p37, p38, p39, p21, -, hM, hMt⟩ := ab_p_layout FL hFL c u hu hr
  have hw := ck_values c u hu k
  have hvk (s : String) (hs : s ∉ ["i", "cb"]) : (ck c u k).lookupVar s = (u s : ℂ) := by
    rw [hw, vk_ne u k s hs]
  have hi : (ck c u k).lookupVar "i" = (k : ℂ) := by rw [hw, vk_i]
  have hcb : (ck c u k).lookupVar "cb" = ((u "cb" + k * pW u : Nat) : ℂ) := by rw [hw, vk_cb]
  have V (s : String) (hs : s ∉ ["i", "cb"]) (f : Nat) := valN_var gDefs f (ck c u k) s (u s)
    (hvk s hs)
  have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
  have cwk (K : SExpr) (n : Nat) (hK : SExpr.evalF gDefs (FL - 1) (ck c u k) K = (n : ℂ)) :
      SExpr.evalF gDefs FL (ck c u k) (cwE K) = ((n * pW u : Nat) : ℂ) := by
    have := cw_at FL hFL (ck c u k) (vk u k) hw (by rw [vk_ne u k "D" (by decide)]; exact p2)
      (by rw [vk_ne u k "D" (by decide), vk_ne u k "cl" (by decide)]; exact p8)
      (by rw [vk_ne u k "W3a" (by decide)]; exact p11) K n hK
    rwa [pW_vk] at this
  have hkP : (k + 1) * pW u ≤ u "P" * pW u := Nat.mul_le_mul_right _ hk
  have hkR : (k + 1) * ((u "W3a" - 2) * u "W3b" + 2) ≤
      u "P" * ((u "W3a" - 2) * u "W3b" + 2) := Nat.mul_le_mul_right _ hk
  have hPk : (u "P" - k) * pW u + k * pW u = u "P" * pW u := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk.le]
  have n24 : SProp'.holds gDefs FL (ck c u k) (conj 24 abrow.requires) :=
    holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi) (V "P" (by decide) _) hk
  have n25 : SProp'.holds gDefs FL (ck c u k) (conj 25 abrow.requires) :=
    holds_le _ _ _ _ _ _ _ (mt_at FL hFL _ u (hvk "modN" (by decide)) (hvk "shT" (by decide)))
      (V "trunc" (by decide) _) hMt
  have n43 : SProp'.holds gDefs FL (ck c u k) (conj 43 abrow.requires) :=
    holds_le _ _ _ _ _ _ _ (V "top" (by decide) _) (valN_var _ _ _ _ _ hcb) (by omega)
  have n44 : SProp'.holds gDefs FL (ck c u k) (conj 44 abrow.requires) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb)
      (cwk _ 1 (evalF_lit_any _ _ _ _))) (V "recBase" (by decide) _) (by rw [Nat.add_mul] at hkP; omega)
  have n45 : SProp'.holds gDefs FL (ck c u k) (conj 45 abrow.requires) :=
    holds_le _ _ _ _ _ _ _ (V "top" (by decide) _) (valN_sub _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ hcb) (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi)
        (cwk _ 1 (evalF_lit_any _ _ _ _))) (by rw [Nat.one_mul]; omega)) (by rw [Nat.one_mul]; omega)
  have n46 : SProp'.holds gDefs FL (ck c u k) (conj 46 abrow.requires) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb)
      (cwk _ (u "P" - k) (valN_sub _ _ _ _ _ _ _ (V "P" (by decide) _)
        (valN_var _ _ _ _ _ hi) hk.le))) (V "recBase" (by decide) _) (by omega)
  have n47 : SProp'.holds gDefs FL (ck c u k) (conj 47 abrow.requires) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "recBase" (by decide) _)
      (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi) (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
          (V "W3a" (by decide) _) (evalF_lit_any _ _ _ _) p11) (V "W3b" (by decide) _))
          (evalF_lit_any _ _ _ _)))) (V "recTop" (by decide) _) (by omega)
  have hkP' : k < toN (SExpr.evalF gDefs FL c (.var "P")) := by
    rw [valN_toN (VC "P" FL)]; exact hk
  have hB41 : SProp'.holds gDefs FL (c.withVar "i" (k : ℂ)) B41 := by
    have h := prow_clause FL c hr 41 (by norm_num) (by norm_num) (by norm_num)
    rw [c41] at h
    exact h k hkP'
  have hB42 : SProp'.holds gDefs FL (c.withVar "i" (k : ℂ)) B42 := by
    have h := prow_clause FL c hr 42 (by norm_num) (by norm_num) (by norm_num)
    rw [c42] at h
    exact h k hkP'
  have hB45 : SProp'.holds gDefs FL (c.withVar "i" (k : ℂ)) B45 := by
    have h := prow_clause FL c hr 45 (by norm_num) (by norm_num) (by norm_num)
    rw [c45] at h
    exact h k hkP'
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [abrow_nconj] at hj
  interval_cases j
  · exact via_loop c u k FL (conj 0 abrow.requires) (conj 0 B41) rfl (by decide)
      (holds_conj _ _ _ 0 _ hB41)
  · exact via_loop c u k FL (conj 1 abrow.requires) (conj 1 B41) rfl (by decide)
      (holds_conj _ _ _ 1 _ hB41)
  · exact via_loop c u k FL (conj 2 abrow.requires) (conj 2 B41) rfl (by decide)
      (holds_conj _ _ _ 2 _ hB41)
  · exact via_loop c u k FL (conj 3 abrow.requires) (conj 3 B41) rfl (by decide)
      (holds_conj _ _ _ 3 _ hB41)
  · exact via_loop c u k FL (conj 4 abrow.requires) (conj 4 B41) rfl (by decide)
      (holds_conj _ _ _ 4 _ hB41)
  · exact ab_via_glob c u k FL hr 5 7 rfl (by decide)
  · exact ab_via_glob c u k FL hr 6 8 rfl (by decide)
  · exact ab_via_glob c u k FL hr 7 11 rfl (by decide)
  · exact ab_via_glob c u k FL hr 8 12 rfl (by decide)
  · exact ab_via_glob c u k FL hr 9 13 rfl (by decide)
  · exact ab_via_glob c u k FL hr 10 14 rfl (by decide)
  · exact ab_via_glob c u k FL hr 11 15 rfl (by decide)
  · exact ab_via_glob c u k FL hr 12 0 rfl (by decide)
  · exact ab_via_glob c u k FL hr 13 1 rfl (by decide)
  · exact ab_via_glob c u k FL hr 14 2 rfl (by decide)
  · exact ab_via_glob c u k FL hr 15 4 rfl (by decide)
  · exact ab_via_glob c u k FL hr 16 5 rfl (by decide)
  · exact ab_via_glob c u k FL hr 17 6 rfl (by decide)
  · exact ab_via_glob c u k FL hr 18 10 rfl (by decide)
  · exact ab_via_glob c u k FL hr 19 16 rfl (by decide)
  · exact ab_via_glob c u k FL hr 20 17 rfl (by decide)
  · exact ab_via_glob c u k FL hr 21 18 rfl (by decide)
  · exact ab_via_glob c u k FL hr 22 19 rfl (by decide)
  · exact ab_via_glob c u k FL hr 23 20 rfl (by decide)
  · exact n24
  · exact n25
  · exact ab_via_glob c u k FL hr 26 24 rfl (by decide)
  · exact via_loop c u k FL (conj 27 abrow.requires) (conj 5 B41) rfl (by decide)
      (holds_conj _ _ _ 5 _ hB41)
  · exact via_loop c u k FL (conj 28 abrow.requires) (conj 6 B41) rfl (by decide)
      (holds_conj _ _ _ 6 _ hB41)
  · exact via_loop c u k FL (conj 29 abrow.requires) (conj 7 B41) rfl (by decide)
      (holds_conj _ _ _ 7 _ hB41)
  · exact via_loop c u k FL (conj 30 abrow.requires) B42 rfl (by decide) hB42
  · exact ab_via_glob c u k FL hr 31 25 rfl (by decide)
  · exact ab_via_glob c u k FL hr 32 26 rfl (by decide)
  · exact ab_via_glob c u k FL hr 33 27 rfl (by decide)
  · exact ab_via_glob c u k FL hr 34 28 rfl (by decide)
  · exact ab_via_glob c u k FL hr 35 29 rfl (by decide)
  · exact ab_via_glob c u k FL hr 36 30 rfl (by decide)
  · exact ab_via_glob c u k FL hr 37 31 rfl (by decide)
  · exact ab_via_glob c u k FL hr 38 32 rfl (by decide)
  · exact ab_via_glob c u k FL hr 39 33 rfl (by decide)
  · exact ab_via_glob c u k FL hr 40 34 rfl (by decide)
  · exact ab_via_glob c u k FL hr 41 35 rfl (by decide)
  · exact ab_via_glob c u k FL hr 42 36 rfl (by decide)
  · exact n43
  · exact n44
  · exact n45
  · exact n46
  · exact n47
  · exact ab_via_glob c u k FL hr 48 40 rfl (by decide)
  · exact ab_via_glob c u k FL hr 49 44 rfl (by decide)
  · exact via_loop c u k FL (conj 50 abrow.requires) (conj 0 B45) rfl (by decide)
      (holds_conj _ _ _ 0 _ hB45)
  · exact via_loop c u k FL (conj 51 abrow.requires) (conj 1 B45) rfl (by decide)
      (holds_conj _ _ _ 1 _ hB45)
  · exact via_loop c u k FL (conj 52 abrow.requires) (conj 2 B45) rfl (by decide)
      (holds_conj _ _ _ 2 _ hB45)
  · exact via_loop c u k FL (conj 53 abrow.requires) (conj 3 B45) rfl (by decide)
      (holds_conj _ _ _ 3 _ hB45)
  · exact via_loop c u k FL (conj 54 abrow.requires) (conj 4 B45) rfl (by decide)
      (holds_conj _ _ _ 4 _ hB45)
  · exact via_loop c u k FL (conj 55 abrow.requires) (conj 5 B45) rfl (by decide)
      (holds_conj _ _ _ 5 _ hB45)
  · exact holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1)
      (mt_at FL hFL _ u (hvk "modN" (by decide)) (hvk "shT" (by decide))) hM

/-- the `k`-th prime's scalar facts, at Gidney2025's per-prime values -/
theorem ab_prime_num (k : Nat) (hk : k < u "P") : ABNum (vk u k) :=
  ab_num (FL - 1) (ck c u k) (vk u k) (ck_values c u hu k) (by
    rw [Nat.sub_add_cancel hFL]
    exact ab_prime_req FL hFL c u hu hr k hk)

end req

/-- the `k`-th prime: at least two, its order below `2^cl`, itself at most `2^ell` -/
theorem ab_prime_p (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs FL c abprow.requires) (k : Nat) (hk : k < u "P") :
    2 ≤ TB.pr k ∧ TB.pr k - 1 < 2 ^ u "cl" ∧ TB.pr k ≤ 2 ^ u "ell" := by
  have h := OnePrime.op_p FL hFL (ck c u k) TB (vk u k) (ck_values c u hu k) hT
    (ab_prime_req FL (by omega) c u hu hr k hk)
  rwa [vk_i, vk_ne u k "cl" (by decide), vk_ne u k "ell" (by decide)] at h

/-- the `k`-th prime's `abOnePrime` requirement at its call context and at the unit's fuel -/
theorem ab_prime_req_unit (F : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs (pFuel F u) c abprow.requires) (k : Nat) (hk : k < u "P") :
    SProp'.holds gDefs (OnePrimeFramed.unitFuel (F + 2 * (u "P" - k)) (vk u k)) (ck c u k)
      abrow.requires := by
  rw [unit_fuel_k F u k hk.le]
  exact ab_prime_req (pFuel F u) (pFuel_pos F u) c u hu hr k hk

#verify_clean ab_p_layout
#verify_clean ab_p_geo
#verify_clean ab_prime_req
#verify_clean ab_prime_num
#verify_clean ab_prime_p
#verify_clean ab_prime_req_unit

end FormalRV.Audit.AliceBob.Semantic.Primes
