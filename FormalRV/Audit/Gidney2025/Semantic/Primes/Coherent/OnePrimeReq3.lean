import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeReq2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeValues
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2LoopValue
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Power
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter

/-!
The framed `gOnePrime` row's value clauses, read as numbers at the row's fuel: the second loop's
window bound, the third loop's power law, and the next prime's dlog bound.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareUnloop3Coherent (allLt_iff_de)

/-- the row's fuel: enough for every define its `requires` calls -/
def opFuel (F : Nat) (v : String → Nat) : Nat :=
  F + 2 * (v "D" - v "cl") + 2 * v "W3a" + v "W3b" + 2 * v "i" + v "W1" + v "w1" + 40

section val
variable (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
include hv

theorem pAt_at (fl : Nat) (hfl : 2 ≤ fl) (c' : Ctx) (hc : c'.lookupVar "i" = (v "i" : ℂ))
    (hcT : TB.At c') :
    SExpr.evalF gDefs fl c' (.app "pAt" [.var "i"]) = ((TB.pr (v "i") : Nat) : ℂ) := by
  obtain ⟨g, rfl⟩ : ∃ g, fl = g + 2 := ⟨fl - 2, by omega⟩
  exact pAt_app_value g c' (.var "i") (v "i") (valN_var _ _ _ _ _ hc) TB.pr hcT.1

end val

/-- ★ the row's value clauses, as numbers -/
theorem op_val (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hT : TB.At c)
    (hr : SProp'.holds gDefs (opFuel F v) c oprow.requires) : OPVal TB v := by
  have N := op_num (opFuel F v - 1) c v hv (by
    rw [show opFuel F v - 1 + 1 = opFuel F v by unfold opFuel; omega]; exact hr)
  have hcl := N.geo.clD
  unfold oprow at hr
  have h1 := hr.1
  have h29 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h31 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set FL := opFuel F v with hFL
  have hFLb :
      2 * (v "D" - v "cl") + 2 * v "W3a" + v "W3b" + 2 * v "i" + v "W1" + v "w1" + 40 ≤ FL := by
    rw [hFL]; unfold opFuel; omega
  have hp2 : 2 ≤ TB.pr (v "i") :=
    le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (pAt_at c TB v hv FL (by omega) c (hv "i") hT) h1
  have hbd (c' : Ctx) (hc : ∀ s, s ≠ "x0" → s ≠ "y" → c'.lookupVar s = (v s : ℂ)) (hcT : TB.At c') (fl : Nat)
      (hfl : 2 ≤ fl) :
      SExpr.evalF gDefs fl c' ((((SExpr.app "pAt" [.var "i"]).sub (.lit 1)).mul
        ((SExpr.lit 2).pow ((SExpr.var "D").sub (.var "cl"))))) =
        (((TB.pr (v "i") - 1) * 2 ^ (v "D" - v "cl") : Nat) : ℂ) :=
    valN_mul _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (pAt_at c TB v hv fl hfl c' (hc "i" (by decide)
      (by decide)) hcT) (valN_lit _ _ _ _) (by omega))
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_sub _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (hc "D" (by decide) (by decide)))
        (valN_var _ _ _ _ _ (hc "cl" (by decide) (by decide))) hcl))
  -- the contexts binding a quantified variable
  have ectx (x : String) (n : Nat) (s : String) (hs : s ≠ x) :
      (c.withVar x (n : ℂ)).lookupVar s = (v s : ℂ) := by
    rw [bind_values c v hv x n s]; simp [bindValues, hs]
  have exv (x : String) (n : Nat) : (c.withVar x (n : ℂ)).lookupVar x = (n : ℂ) := by
    rw [bind_values c v hv x n x]; simp [bindValues]
  -- the second loop's value at a bound `x0`
  have hpy2 (x0 : Nat) (fl : Nat) (hfl : 2 * (v "D" - v "cl") + 8 ≤ fl) :
      SExpr.evalF gDefs fl (c.withVar "x0" (x0 : ℂ)) (.app "pyLoop2" [.var "D", .var "cl",
        (SExpr.app "pAt" [.var "i"]).sub (.lit 1), .var "x0"]) =
        ((HoareLoop2Coherent.valT (v "D") (v "cl") (TB.pr (v "i") - 1) x0 (v "D" - v "cl") :
          Nat) : ℂ) := by
    obtain ⟨G, rfl⟩ : ∃ G, fl = 2 * (v "D" - v "cl") + G + 6 := ⟨fl - 2 * (v "D" - v "cl") - 6,
      by omega⟩
    rw [HoareLoop2Coherent.valT_eq_foldl]
    exact Loop2LoopValue.gPyLoop2_value G _ _ _ _ _ (v "D") (v "cl") (TB.pr (v "i") - 1) x0
      (valN_var _ _ _ _ _ (ectx "x0" x0 "D" (by decide)))
      (valN_var _ _ _ _ _ (ectx "x0" x0 "cl" (by decide)))
      (valN_sub _ _ _ _ _ _ _ (pAt_at c TB v hv _ (by omega) _ (ectx "x0" x0 "i" (by decide)) hT)
        (valN_lit _ _ _ _) (by omega))
      (valN_var _ _ _ _ _ (exv "x0" x0)) hcl
  have hbd0 := hbd c (fun s _ _ ↦ hv s) hT FL (by omega)
  rw [allLt_iff_de gDefs FL c "x0" _ _ _ hbd0] at h29 h30
  rw [allLt_iff_de gDefs FL c "y" _ _ (2 ^ v "m") (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ (hv "m")))] at h31
  refine ⟨fun x0 hx0 ↦ ?_, fun x0 hx0 ↦ ?_, fun y hy ↦ ?_⟩
  · exact lt_of_holds gDefs FL _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (hpy2 x0 FL (by omega))
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (ectx "x0" x0 "cl"
        (by decide)))) (Nat.two_pow_pos _))
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (ectx "x0" x0 "W3a" (by decide)))
        (valN_var _ _ _ _ _ (ectx "x0" x0 "w3" (by decide))))) (h29 x0 hx0)
  · have h := h30 x0 hx0
    have hcap : TB.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3") :=
      le_trans (le_of_holds _ _ _ _ _ _ _ (pAt_at c TB v hv FL (by omega) c (hv "i") hT)
        (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hv "ell")))
        hr.2.2.1) (Nat.pow_le_pow_right (by norm_num) N.ellW3)
    obtain ⟨G3, hG3⟩ : ∃ G3, FL = G3 + 2 * (v "W3a" - 2) + v "W3b" + 10 :=
      ⟨FL - 2 * (v "W3a" - 2) - v "W3b" - 10, by omega⟩
    have hl := HoareLoop3Power.pyLoop3_app_value G3 (c.withVar "x0" (x0 : ℂ)) (.var "w3")
      (.var "W3a") (.var "W3b") (.var "i") (.mod (.app "pyLoop2" [.var "D", .var "cl",
        (SExpr.app "pAt" [.var "i"]).sub (.lit 1), .var "x0"]) ((SExpr.lit 2).pow (.var "cl")))
      (v "w3") (v "W3a") (v "W3b") (v "i")
      (HoareLoop2Coherent.valT (v "D") (v "cl") (TB.pr (v "i") - 1) x0 (v "D" - v "cl") %
        2 ^ v "cl") TB hT (by omega)
      (valN_var _ _ _ _ _ (ectx "x0" x0 "w3" (by decide)))
      (valN_var _ _ _ _ _ (ectx "x0" x0 "W3a" (by decide)))
      (valN_var _ _ _ _ _ (ectx "x0" x0 "W3b" (by decide)))
      (valN_var _ _ _ _ _ (ectx "x0" x0 "i" (by decide)))
      (valN_mod _ _ _ _ _ _ _ (hpy2 x0 _ (by omega)) (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ (ectx "x0" x0 "cl" (by decide)))) (Nat.two_pow_pos _))
      N.W3a2 hcap
    rw [← hG3] at hl
    obtain ⟨G4, hG4⟩ : ∃ G4, FL = G4 + 1 := ⟨FL - 1, by omega⟩
    have hg : SExpr.evalF gDefs G4 (c.withVar "x0" (x0 : ℂ)) (.app "gpAt" [.var "i"]) =
        (TB.gr (v "i") : ℂ) := by
      obtain ⟨G5, rfl⟩ : ∃ G5, G4 = G5 + 2 := ⟨G4 - 2, by omega⟩
      exact gpAt_app_value G5 _ (.var "i") (v "i")
        (valN_var _ _ _ _ _ (ectx "x0" x0 "i" (by decide))) TB.gr hT.2.1
    have hm := powMod_app_value G4 (c.withVar "x0" (x0 : ℂ)) (.app "gpAt" [.var "i"])
      (.var "x0") (.app "pAt" [.var "i"]) (TB.gr (v "i")) x0 (TB.pr (v "i")) hg
      (valN_var _ _ _ _ _ (exv "x0" x0))
      (pAt_at c TB v hv G4 (by omega) _ (ectx "x0" x0 "i" (by decide)) hT) (by omega)
    rw [← hG4] at hm
    exact eq_of_holds gDefs FL _ _ _ _ _ hl hm h
  · have h := h31 y hy
    obtain ⟨G6, hG6⟩ : ∃ G6, FL = G6 + 2 * (v "i" + 1) + v "W1" + v "w1" + 10 :=
      ⟨FL - 2 * (v "i" + 1) - v "W1" - v "w1" - 10, by omega⟩
    have hd := HoareDlogAfter.dlogAfter_app_value (v "i" + 1) G6 (c.withVar "y" (y : ℂ))
      (.add (.var "i") (.lit 1)) (.var "y") (v "P") (v "mx") (v "D") (v "w1") (v "W1") y TB hT (v "my") (ectx "y" y "my" (by decide))
      (ectx "y" y "P" (by decide)) (ectx "y" y "mx" (by decide)) (ectx "y" y "D" (by decide))
      (ectx "y" y "w1" (by decide)) (ectx "y" y "W1" (by decide))
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (ectx "y" y "i" (by decide)))
        (valN_lit _ _ _ _)) (valN_var _ _ _ _ _ (exv "y" y))
    rw [← hG6] at hd
    have hprev : HoareDlogValues.dPrevN TB (v "P") (v "mx") (v "my") (v "i" + 1) =
        HoareDlogValues.dAtN TB (v "P") (v "mx") (v "my") (v "i") := by
      funext k; simp [HoareDlogValues.dPrevN]
    rw [hprev] at hd
    exact lt_of_holds gDefs FL _ _ _ _ _ hd
      (hbd _ (fun s h1 h2 ↦ ectx "y" y s h2) hT FL (by omega)) h

#verify_clean op_val

end FormalRV.Audit.Gidney2025.OnePrimeFramed
