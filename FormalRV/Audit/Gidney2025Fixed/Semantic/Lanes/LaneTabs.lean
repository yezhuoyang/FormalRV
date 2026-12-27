import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneReq2

/-!
# The lanes' extra loop-1 tables, from the `requires`

`gPrimesL`'s `requires` states three table laws beyond Gidney2025's per-prime ones: lane `k`'s
first-trip table at slot `P + K + 1 + k` is the window row of its first prime `k*Lp`, lane `k`'s
tail table at slot `P + 1 + k` is the serial step into prime `(k+1)*Lp`, and the slot `P + K` the
last lane's tail reads is zero. Read through the ANF fold the first loop executes, these are the
facts the prime loop takes (`tab_first`, `tab_tail`, `tab_zero`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj)
open PrimesFramed (pFuel)
open HoareDlogTables (Tables)
open HoareDlogValues (dAtN dwAtP_app_value)
open HoareLoop1Lookup (delta lookup1_app_value)
open AnfFold (anfFuel anfFoldN lookupVal_value_at)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.Program.GateLang (ArrEnv)

/-- `lookupVal(w1, D, T, addr)` at a fuel above its fold's -/
theorem lookupVal_at (FL : Nat) (cc : Ctx) (tanf : Nat → Nat)
    (harr : ∀ n, cc.lookupArr "Tanf" n = ((tanf n : Nat) : ℂ)) (w D off a : Nat)
    (hFL : anfFuel w D (2 ^ w) + 2 ≤ FL) (Te : SExpr)
    (hw : ∀ f, SExpr.evalF gDefs f cc (.var "w1") = (w : ℂ))
    (hD : ∀ f, SExpr.evalF gDefs f cc (.var "D") = (D : ℂ))
    (hT : ∀ f, SExpr.evalF gDefs f cc Te = (off : ℂ))
    (ha : ∀ f, SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ)) :
    SExpr.evalF gDefs FL cc (.app "lookupVal" [.var "w1", .var "D", Te, .var "addr"]) =
      ((anfFoldN tanf w D off a (2 ^ w) : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, FL = G + anfFuel w D (2 ^ w) + 2 := ⟨FL - (anfFuel w D (2 ^ w) + 2), by omega⟩
  exact lookupVal_value_at tanf w D off a G cc harr _ _ _ _ hw hD hT ha

/-- the row's fuel covers the first loop's table fold -/
theorem pFuel_fold (F : Nat) (u : String → Nat) : anfFuel (u "w1") (u "D") (2 ^ u "w1") + 2 + 3 ≤ pFuel F u := by
  unfold pFuel OnePrimeFramed.ovh OnePrimeFramed.o1; omega

/-- the body context of a three-binder table clause -/
def cK (c : Ctx) (k j a : Nat) : Ctx :=
  ((c.withVar "k" (k : ℂ)).withVar "j" (j : ℂ)).withVar "addr" (a : ℂ)

theorem cK_var (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (k j a : Nat) (s : String) (h1 : s ≠ "k") (h2 : s ≠ "j") (h3 : s ≠ "addr") (f : Nat) :
    SExpr.evalF gDefs f (cK c k j a) (.var s) = (u s : ℂ) := by
  simp only [SExpr.evalF]
  simpa [cK, Ctx.withVar, Ctx.lookupVar, Ne.symm h1, Ne.symm h2, Ne.symm h3] using! hu s

theorem cK_k (c : Ctx) (k j a f : Nat) : SExpr.evalF gDefs f (cK c k j a) (.var "k") = (k : ℂ) := by
  simp [cK, SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
theorem cK_j (c : Ctx) (k j a f : Nat) : SExpr.evalF gDefs f (cK c k j a) (.var "j") = (j : ℂ) := by
  simp [cK, SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
theorem cK_a (c : Ctx) (k j a f : Nat) : SExpr.evalF gDefs f (cK c k j a) (.var "addr") = (a : ℂ) := by
  simp [cK, SExpr.evalF, Ctx.withVar, Ctx.lookupVar]

section tabs
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (pFuel F u) c prowL.requires)
include hu ht hr

include hT in
/-- lane `k`'s first-trip table is the window row of its first prime -/
theorem tab_first : ∀ k < u "K", ∀ j < u "W1", ∀ a < 2 ^ u "w1",
    anfFoldN (arrAt aenv "Tanf") (u "w1") (u "D")
      ((u "P" + u "K" + 1 + k) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a (2 ^ u "w1") =
        dAtN TB (u "P") (u "W1") (u "w1") (k * (u "P" / u "K")) j a % 2 ^ u "D" := by
  intro k hk j hj a ha
  have hK : 0 < u "K" := by omega
  have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
  have h := holds_conj _ _ _ 56 _ hr
  have h1 := h k (by rw [valN_toN (VC "K" _)]; exact hk)
  have h2 := h1 j (by
    rw [valN_toN (valN_var _ _ _ "W1" _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hu "W1"))]
    exact hj)
  have h3 := h2 a (by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (u "w1") (evalF_lit_any _ _ _ _) (valN_var _ _ _ "w1" _ (by
      simpa [Ctx.withVar, Ctx.lookupVar] using! hu "w1")))]
    exact ha)
  simp only [SProp'.holds, CmpOp.rel] at h3
  have V (s : String) (h1 : s ≠ "k") (h2 : s ≠ "j") (h3 : s ≠ "addr") (f : Nat) :=
    cK_var c u hu k j a s h1 h2 h3 f
  have hl := lookupVal_at (pFuel F u) (cK c k j a) (arrAt aenv "Tanf") ht (u "w1") (u "D")
    ((u "P" + u "K" + 1 + k) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a
    (by have := pFuel_fold F u; omega) _
    (V "w1" (by decide) (by decide) (by decide)) (V "D" (by decide) (by decide) (by decide))
    (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (V "P" (by decide) (by decide) (by decide) f) (V "K" (by decide) (by decide) (by decide) f))
        (evalF_lit_any _ _ _ _)) (cK_k c k j a f)) (V "primeStride" (by decide) (by decide) (by decide) f))
      (V "offL1" (by decide) (by decide) (by decide) f))
      (evalF_mul_nat _ _ _ _ _ _ _ (cK_j c k j a f) (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (V "w1" (by decide) (by decide) (by decide) f))))
    (cK_a c k j a)
  obtain ⟨G, hG⟩ : ∃ G, pFuel F u = G + 3 :=
    ⟨pFuel F u - 3, by have := pFuel_fold F u; omega⟩
  have hd := dwAtP_app_value G (cK c k j a) (.var "P") (.var "w1")
    (.mul (.var "k") (.fdiv (.var "P") (.var "K"))) (.var "j") (.var "addr")
    (u "P") (u "w1") (k * (u "P" / u "K")) j a (u "W1") TB hT
    (by simpa [cK, Ctx.withVar, Ctx.lookupVar] using! hu "W1")
    (V "P" (by decide) (by decide) (by decide) _) (V "w1" (by decide) (by decide) (by decide) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (cK_k c k j a _) (valN_fdiv _ _ _ _ _ _ _
      (V "P" (by decide) (by decide) (by decide) _) (V "K" (by decide) (by decide) (by decide) _) hK))
    (cK_j c k j a _) (cK_a c k j a _)
  rw [← hG] at hd
  have hm := valN_mod gDefs (pFuel F u) (cK c k j a) _ _ _ _ hd
    (valN_pow _ _ _ _ _ 2 (u "D") (evalF_lit_any _ _ _ _) (V "D" (by decide) (by decide) (by decide) _))
    (Nat.two_pow_pos _)
  change toI (SExpr.evalF gDefs (pFuel F u) (cK c k j a) _) =
    toI (SExpr.evalF gDefs (pFuel F u) (cK c k j a) _) at h3
  rw [hl, hm, toI_natCast, toI_natCast] at h3
  exact_mod_cast h3

include hT in
/-- lane `k`'s tail table is the serial step into the next lane's first prime -/
theorem tab_tail : ∀ k, k + 1 < u "K" → ∀ j < u "W1", ∀ a < 2 ^ u "w1",
    anfFoldN (arrAt aenv "Tanf") (u "w1") (u "D")
      ((u "P" + 1 + k) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a (2 ^ u "w1") =
        delta TB ((k + 1) * (u "P" / u "K")) (u "W1") (u "D") (u "w1")
          ((k + 1) * (u "P" / u "K")) j a % 2 ^ u "D" := by
  intro k hk j hj a ha
  have hK : 0 < u "K" := by omega
  have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
  have h := holds_conj _ _ _ 57 _ hr
  have h1 := h k (by
    rw [valN_toN (valN_sub _ _ _ _ _ _ _ (VC "K" _) (evalF_lit_any _ _ _ 1) (by omega))]; omega)
  have h2 := h1 j (by
    rw [valN_toN (valN_var _ _ _ "W1" _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hu "W1"))]
    exact hj)
  have h3 := h2 a (by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (u "w1") (evalF_lit_any _ _ _ _) (valN_var _ _ _ "w1" _ (by
      simpa [Ctx.withVar, Ctx.lookupVar] using! hu "w1")))]
    exact ha)
  simp only [SProp'.holds, CmpOp.rel] at h3
  have V (s : String) (h1 : s ≠ "k") (h2 : s ≠ "j") (h3 : s ≠ "addr") (f : Nat) :=
    cK_var c u hu k j a s h1 h2 h3 f
  have hl := lookupVal_at (pFuel F u) (cK c k j a) (arrAt aenv "Tanf") ht (u "w1") (u "D")
    ((u "P" + 1 + k) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a
    (by have := pFuel_fold F u; omega) _
    (V "w1" (by decide) (by decide) (by decide)) (V "D" (by decide) (by decide) (by decide))
    (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (V "P" (by decide) (by decide) (by decide) f) (evalF_lit_any _ _ _ _)) (cK_k c k j a f))
        (V "primeStride" (by decide) (by decide) (by decide) f))
      (V "offL1" (by decide) (by decide) (by decide) f))
      (evalF_mul_nat _ _ _ _ _ _ _ (cK_j c k j a f) (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (V "w1" (by decide) (by decide) (by decide) f))))
    (cK_a c k j a)
  obtain ⟨G, hG⟩ : ∃ G, pFuel F u = G + u "w1" + 7 :=
    ⟨pFuel F u - (u "w1" + 7), by unfold pFuel; omega⟩
  have hn (f : Nat) : SExpr.evalF gDefs f (cK c k j a)
      (.mul (.add (.var "k") (.lit 1)) (.fdiv (.var "P") (.var "K"))) =
        (((k + 1) * (u "P" / u "K") : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (cK_k c k j a f) (evalF_lit_any _ _ _ _))
      (valN_fdiv _ _ _ _ _ _ _ (V "P" (by decide) (by decide) (by decide) f)
        (V "K" (by decide) (by decide) (by decide) f) hK)
  have hd := lookup1_app_value G (cK c k j a) _ (.var "mx") (.var "D") (.var "w1") _ (.var "j")
    (.var "addr") ((k + 1) * (u "P" / u "K")) (u "mx") (u "D") (u "w1") ((k + 1) * (u "P" / u "K"))
    j a TB hT (u "W1") (by simpa [cK, Ctx.withVar, Ctx.lookupVar] using! hu "W1") (hn _)
    (V "mx" (by decide) (by decide) (by decide) _) (V "D" (by decide) (by decide) (by decide) _)
    (V "w1" (by decide) (by decide) (by decide) _) (hn _) (cK_j c k j a _) (cK_a c k j a _)
  rw [← hG] at hd
  change toI (SExpr.evalF gDefs (pFuel F u) (cK c k j a) _) =
    toI (SExpr.evalF gDefs (pFuel F u) (cK c k j a) _) at h3
  rw [hl, hd, toI_natCast, toI_natCast] at h3
  exact_mod_cast h3

omit hT in
/-- the slot the last lane's tail reads is zero -/
theorem tab_zero : ∀ j < u "W1", ∀ a < 2 ^ u "w1",
    anfFoldN (arrAt aenv "Tanf") (u "w1") (u "D")
      ((u "P" + 1 + (u "K" - 1)) * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a
        (2 ^ u "w1") = 0 := by
  intro j hj a ha
  have hK : 0 < u "K" := by
    have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
    exact lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 0) (VC "K" _) (holds_conj _ _ _ 25 _ hr)
  have hPK : u "P" + 1 + (u "K" - 1) = u "P" + u "K" := by omega
  rw [hPK]
  have h := holds_conj _ _ _ 58 _ hr
  have h1 := h j (by rw [valN_toN (valN_var _ _ _ "W1" _ (hu "W1"))]; exact hj)
  have h2 := h1 a (by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (u "w1") (evalF_lit_any _ _ _ _) (valN_var _ _ _ "w1" _ (by
      simpa [Ctx.withVar, Ctx.lookupVar] using! hu "w1")))]
    exact ha)
  simp only [SProp'.holds, CmpOp.rel] at h2
  let cc := (c.withVar "j" (j : ℂ)).withVar "addr" (a : ℂ)
  have V (s : String) (h1 : s ≠ "j") (h2 : s ≠ "addr") (f : Nat) :
      SExpr.evalF gDefs f cc (.var s) = (u s : ℂ) := by
    simp only [SExpr.evalF]
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm h1, Ne.symm h2] using! hu s
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (a : ℂ) := by
    simp [cc, SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
  have hl := lookupVal_at (pFuel F u) cc (arrAt aenv "Tanf") ht (u "w1") (u "D")
    ((u "P" + u "K") * u "primeStride" + u "offL1" + j * 2 ^ u "w1") a
    (by have := pFuel_fold F u; omega) _
    (V "w1" (by decide) (by decide)) (V "D" (by decide) (by decide))
    (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (V "P" (by decide) (by decide) f) (V "K" (by decide) (by decide) f))
        (V "primeStride" (by decide) (by decide) f)) (V "offL1" (by decide) (by decide) f))
      (evalF_mul_nat _ _ _ _ _ _ _ (vj f) (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (V "w1" (by decide) (by decide) f))))
    va
  change toI (SExpr.evalF gDefs (pFuel F u) cc _) = toI (SExpr.evalF gDefs (pFuel F u) cc _) at h2
  rw [hl, evalF_lit_any, toI_natCast, toI_natCast] at h2
  exact_mod_cast h2

end tabs

#verify_clean tab_first
#verify_clean tab_tail
#verify_clean tab_zero

end FormalRV.Audit.Gidney2025Fixed.Lanes
