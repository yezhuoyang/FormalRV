import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesReq
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionBounds

/-!
Each prime's `gOnePrime` requirement at its call context, from the `gPrimes` requirement: the
callee's per-prime clauses are the caller's at that prime, its global clauses the caller's, and
its record-layout clauses the caller's layout read at that prime's record base.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj oprow cwE pW pW_int)
open HoareContributionBounds (mtrunc_app_value)
open HoarePrimeRecordWidth (width_app_value)

/-- the truncation modulus -/
theorem mt_at (FL : Nat) (hFL : 1 ≤ FL) (c' : Ctx) (u : String → Nat)
    (hn : c'.lookupVar "modN" = (u "modN" : ℂ)) (hs : c'.lookupVar "shT" = (u "shT" : ℂ)) :
    SExpr.evalF gDefs FL c' (.app "Mtrunc" [.var "modN", .var "shT"]) =
      ((u "modN" / 2 ^ u "shT" : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, FL = G + 1 := ⟨FL - 1, by omega⟩
  exact mtrunc_app_value G c' _ _ _ _ (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hs)

/-- the width of `n` primes' records -/
theorem cw_at (FL : Nat) (hFL : 1 ≤ FL) (c' : Ctx) (w : String → Nat)
    (hw : ∀ s, c'.lookupVar s = (w s : ℂ)) (hD : 2 ≤ w "D") (hcl : w "cl" ≤ w "D")
    (ha : 2 ≤ w "W3a") (K : SExpr) (n : Nat) (hK : SExpr.evalF gDefs (FL - 1) c' K = (n : ℂ)) :
    SExpr.evalF gDefs FL c' (cwE K) = ((n * pW w : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, FL = G + 1 := ⟨FL - 1, by omega⟩
  rw [cwE, width_app_value G c' w K n hw hK, ← pW_int w hD hcl ha]
  push_cast; ring

/-- a callee clause that is a per-prime clause of the caller -/
theorem via_loop (c : Ctx) (u : String → Nat) (k FL : Nat) (P Q : SProp') (hj : P = Q)
    (hok : OnePrimeFramed.Subst.okP gDefs ["cb"] [] [] Q = true)
    (hQ : SProp'.holds gDefs FL (c.withVar "i" (k : ℂ)) Q) :
    SProp'.holds gDefs FL (ck c u k) P := by
  rw [hj]
  exact (holds_agree ["cb"] envOK_loop FL Q hok (ck c u k) _ (ag_loop c u k)).mpr hQ

/-- a callee clause that is a global clause of the caller -/
theorem via_glob (c : Ctx) (u : String → Nat) (k FL : Nat)
    (hr : SProp'.holds gDefs FL c prow.requires) (j n : Nat)
    (hj : conj j oprow.requires = conj n prow.requires)
    (hok : okFree ["i", "cb"] (conj n prow.requires) = true) :
    SProp'.holds gDefs FL (ck c u k) (conj j oprow.requires) := by
  rw [hj]
  exact (holds_free FL ["i", "cb"] _ hok (ck c u k) c (ag_glob c u k)).mpr
    (holds_conj _ _ _ n _ hr)

section req
variable (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c prow.requires)
include hFL hu hr

/-- the caller's layout facts the record clauses use -/
theorem p_layout :
    2 ≤ u "D" ∧ u "cl" ≤ u "D" ∧ 2 ≤ u "W3a" ∧ u "top" ≤ u "cb" ∧
      u "cb" + u "P" * pW u ≤ u "recBase" ∧
      u "recBase" + u "P" * ((u "W3a" - 2) * u "W3b" + 2) ≤ u "recTop" ∧
      0 < u "maskBits" ∧ 2 ^ u "maskBits" + u "P" * u "W4" * ((u "modN" / 2 ^ u "shT") - 1) ≤ u "trunc" ∧
      1 ≤ (u "modN" / 2 ^ u "shT") := by
  have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
  have p2 : 2 ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (VC "D" _)
    (holds_conj _ _ _ 2 _ hr)
  have p8 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl" _) (VC "D" _)
    (holds_conj _ _ _ 8 _ hr)
  have p11 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (VC "W3a" _)
    (holds_conj _ _ _ 11 _ hr)
  have hM : 1 ≤ (u "modN" / 2 ^ u "shT") := le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ 1)
    (mt_at FL hFL c u (hu "modN") (hu "shT")) (holds_conj _ _ _ 46 _ hr)
  refine ⟨p2, p8, p11, ?_, ?_, ?_, ?_, ?_, hM⟩
  · exact le_of_holds _ _ _ _ _ _ _ (VC "top" _) (VC "cb" _) (holds_conj _ _ _ 37 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (VC "cb" _)
      (cw_at FL hFL c u hu p2 p8 p11 _ _ (VC "P" _))) (VC "recBase" _) (holds_conj _ _ _ 38 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (VC "recBase" _)
      (valN_mul _ _ _ _ _ _ _ (VC "P" _) (valN_add _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (VC "W3a" _) (valN_lit _ _ _ _) p11) (VC "W3b" _))
        (valN_lit _ _ _ _)))) (VC "recTop" _) (holds_conj _ _ _ 39 _ hr)
  · exact lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (VC "maskBits" _)
      (holds_conj _ _ _ 21 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _
      (valN_lit _ _ _ _) (VC "maskBits" _)) (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _
        (VC "P" _) (VC "W4" _)) (valN_sub _ _ _ _ _ _ _ (mt_at FL hFL c u (hu "modN") (hu "shT")) (valN_lit _ _ _ _)
          hM))) (VC "trunc" _) (holds_conj _ _ _ 23 _ hr)

/-- ★ the `k`-th prime's `gOnePrime` requirement at its call context -/
theorem prime_req (k : Nat) (hk : k < u "P") :
    SProp'.holds gDefs FL (ck c u k) oprow.requires := by
  obtain ⟨p2, p8, p11, p37, p38, p39, p21, p23, hM⟩ := p_layout FL hFL c u hu hr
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
  have hW4 : u "W4" * ((u "modN" / 2 ^ u "shT") - 1) ≤ u "P" * u "W4" * ((u "modN" / 2 ^ u "shT") - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have hmb : 0 < 2 ^ u "maskBits" := Nat.two_pow_pos _
  have n24 : SProp'.holds gDefs FL (ck c u k) (conj 24 oprow.requires) :=
    holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi) (V "P" (by decide) _) hk
  have n25 : SProp'.holds gDefs FL (ck c u k) (conj 25 oprow.requires) :=
    holds_lt _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (V "W4" (by decide) _)
      (valN_sub _ _ _ _ _ _ _ (mt_at FL hFL _ u (hvk "modN" (by decide))
        (hvk "shT" (by decide))) (valN_lit _ _ _ 1) hM))
      (V "trunc" (by decide) _) (by omega)
  have n43 : SProp'.holds gDefs FL (ck c u k) (conj 43 oprow.requires) :=
    holds_le _ _ _ _ _ _ _ (V "top" (by decide) _) (valN_var _ _ _ _ _ hcb) (by omega)
  have n44 : SProp'.holds gDefs FL (ck c u k) (conj 44 oprow.requires) :=
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb)
      (cwk _ 1 (valN_lit _ _ _ _))) (V "recBase" (by decide) _) (by rw [Nat.add_mul] at hkP; omega)
  have n45 : SProp'.holds gDefs FL (ck c u k) (conj 45 oprow.requires) :=
    holds_le _ _ _ _ _ _ _ (V "top" (by decide) _) (valN_sub _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ hcb) (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi)
        (cwk _ 1 (valN_lit _ _ _ _))) (by rw [Nat.one_mul]; omega)) (by rw [Nat.one_mul]; omega)
  have n46 : SProp'.holds gDefs FL (ck c u k) (conj 46 oprow.requires) :=
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb)
      (cwk _ (u "P" - k) (valN_sub _ _ _ _ _ _ _ (V "P" (by decide) _)
        (valN_var _ _ _ _ _ hi) hk.le))) (V "recBase" (by decide) _) (by omega)
  have n47 : SProp'.holds gDefs FL (ck c u k) (conj 47 oprow.requires) :=
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (V "recBase" (by decide) _)
      (valN_mul _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi) (valN_lit _ _ _ _))
        (valN_add _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
          (V "W3a" (by decide) _) (valN_lit _ _ _ _) p11) (V "W3b" (by decide) _))
          (valN_lit _ _ _ _)))) (V "recTop" (by decide) _) (by omega)
  have hkP' : k < toN (SExpr.evalF gDefs FL c (.var "P")) := by
    rw [valN_toN (VC "P" FL)]; exact hk
  have hB41 : SProp'.holds gDefs FL (c.withVar "i" (k : ℂ)) B41 := by
    have h := holds_conj _ _ _ 41 _ hr
    rw [c41] at h
    exact h k hkP'
  have hB42 : SProp'.holds gDefs FL (c.withVar "i" (k : ℂ)) B42 := by
    have h := holds_conj _ _ _ 42 _ hr
    rw [c42] at h
    exact h k hkP'
  have hB45 : SProp'.holds gDefs FL (c.withVar "i" (k : ℂ)) B45 := by
    have h := holds_conj _ _ _ 45 _ hr
    rw [c45] at h
    exact h k hkP'
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [nconj_op] at hj
  interval_cases j
  · exact via_loop c u k FL (conj 0 oprow.requires) (conj 0 B41) rfl (by decide)
      (holds_conj _ _ _ 0 _ hB41)
  · exact via_loop c u k FL (conj 1 oprow.requires) (conj 1 B41) rfl (by decide)
      (holds_conj _ _ _ 1 _ hB41)
  · exact via_loop c u k FL (conj 2 oprow.requires) (conj 2 B41) rfl (by decide)
      (holds_conj _ _ _ 2 _ hB41)
  · exact via_loop c u k FL (conj 3 oprow.requires) (conj 3 B41) rfl (by decide)
      (holds_conj _ _ _ 3 _ hB41)
  · exact via_loop c u k FL (conj 4 oprow.requires) (conj 4 B41) rfl (by decide)
      (holds_conj _ _ _ 4 _ hB41)
  · exact via_glob c u k FL hr 5 7 rfl (by decide)
  · exact via_glob c u k FL hr 6 8 rfl (by decide)
  · exact via_glob c u k FL hr 7 11 rfl (by decide)
  · exact via_glob c u k FL hr 8 12 rfl (by decide)
  · exact via_glob c u k FL hr 9 13 rfl (by decide)
  · exact via_glob c u k FL hr 10 14 rfl (by decide)
  · exact via_glob c u k FL hr 11 15 rfl (by decide)
  · exact via_glob c u k FL hr 12 0 rfl (by decide)
  · exact via_glob c u k FL hr 13 1 rfl (by decide)
  · exact via_glob c u k FL hr 14 2 rfl (by decide)
  · exact via_glob c u k FL hr 15 4 rfl (by decide)
  · exact via_glob c u k FL hr 16 5 rfl (by decide)
  · exact via_glob c u k FL hr 17 6 rfl (by decide)
  · exact via_glob c u k FL hr 18 10 rfl (by decide)
  · exact via_glob c u k FL hr 19 16 rfl (by decide)
  · exact via_glob c u k FL hr 20 17 rfl (by decide)
  · exact via_glob c u k FL hr 21 18 rfl (by decide)
  · exact via_glob c u k FL hr 22 19 rfl (by decide)
  · exact via_glob c u k FL hr 23 20 rfl (by decide)
  · exact n24
  · exact n25
  · exact via_glob c u k FL hr 26 24 rfl (by decide)
  · exact via_loop c u k FL (conj 27 oprow.requires) (conj 5 B41) rfl (by decide)
      (holds_conj _ _ _ 5 _ hB41)
  · exact via_loop c u k FL (conj 28 oprow.requires) (conj 6 B41) rfl (by decide)
      (holds_conj _ _ _ 6 _ hB41)
  · exact via_loop c u k FL (conj 29 oprow.requires) (conj 7 B41) rfl (by decide)
      (holds_conj _ _ _ 7 _ hB41)
  · exact via_loop c u k FL (conj 30 oprow.requires) B42 rfl (by decide) hB42
  · exact via_glob c u k FL hr 31 25 rfl (by decide)
  · exact via_glob c u k FL hr 32 26 rfl (by decide)
  · exact via_glob c u k FL hr 33 27 rfl (by decide)
  · exact via_glob c u k FL hr 34 28 rfl (by decide)
  · exact via_glob c u k FL hr 35 29 rfl (by decide)
  · exact via_glob c u k FL hr 36 30 rfl (by decide)
  · exact via_glob c u k FL hr 37 31 rfl (by decide)
  · exact via_glob c u k FL hr 38 32 rfl (by decide)
  · exact via_glob c u k FL hr 39 33 rfl (by decide)
  · exact via_glob c u k FL hr 40 34 rfl (by decide)
  · exact via_glob c u k FL hr 41 35 rfl (by decide)
  · exact via_glob c u k FL hr 42 36 rfl (by decide)
  · exact n43
  · exact n44
  · exact n45
  · exact n46
  · exact n47
  · exact via_glob c u k FL hr 48 40 rfl (by decide)
  · exact via_glob c u k FL hr 49 44 rfl (by decide)
  · exact via_loop c u k FL (conj 50 oprow.requires) (conj 0 B45) rfl (by decide)
      (holds_conj _ _ _ 0 _ hB45)
  · exact via_loop c u k FL (conj 51 oprow.requires) (conj 1 B45) rfl (by decide)
      (holds_conj _ _ _ 1 _ hB45)
  · exact via_loop c u k FL (conj 52 oprow.requires) (conj 2 B45) rfl (by decide)
      (holds_conj _ _ _ 2 _ hB45)
  · exact via_loop c u k FL (conj 53 oprow.requires) (conj 3 B45) rfl (by decide)
      (holds_conj _ _ _ 3 _ hB45)
  · exact via_loop c u k FL (conj 54 oprow.requires) (conj 4 B45) rfl (by decide)
      (holds_conj _ _ _ 4 _ hB45)
  · exact via_loop c u k FL (conj 55 oprow.requires) (conj 5 B45) rfl (by decide)
      (holds_conj _ _ _ 5 _ hB45)
  · exact holds_le _ _ _ _ _ _ _ (valN_lit _ _ _ 1)
      (mt_at FL hFL _ u (hvk "modN" (by decide)) (hvk "shT" (by decide))) hM

end req

end FormalRV.Audit.Gidney2025.PrimesFramed
