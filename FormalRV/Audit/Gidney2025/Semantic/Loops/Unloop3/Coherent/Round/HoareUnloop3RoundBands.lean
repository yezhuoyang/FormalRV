import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundDefVals
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfARow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundFamily

/-!
# Bands of the round row at a context

This module evaluates the round row's bands at a context: the forward records' base, their positions
(`recPosW`, `recWires`) and every band's wires, as the parsed `assumes` and `ensures` of `gUnloop3Round`
evaluate them (`rd_bands`); and writing a word on a duplicate-free mapped band (`writeBits_map_at`,
`writeBits_map_off`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareUnloop3StepCells (bandWidth widthE)

/-! ### Writing on a mapped band -/

theorem writeBits_map_at (pos : Nat → Nat) (v : Nat) :
    ∀ (n : Nat), (∀ s t, s < n → t < n → pos s = pos t → s = t) →
      ∀ (f : BasisFn) (j : Nat), j < n → writeBits ((List.range n).map pos) v f (pos j) =
        Nat.testBit v j := by
  intro n
  induction n with
  | zero => intro _ f j hj; omega
  | succ m ih =>
    intro hinj f j hj
    have hz : ((List.range (m + 1)).map pos).zipIdx =
        ((List.range m).map pos).zipIdx ++ [(pos m, m)] := by
      rw [List.range_succ, List.map_append, List.zipIdx_append, List.length_map,
        List.length_range]
      simp
    simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hj' : j = m
    · subst hj'; simp [setAt]
    · have hb : (pos j == pos m) = false := by
        simp only [beq_eq_false_iff_ne]
        intro he
        exact hj' (hinj j m hj (by omega) he)
      simp only [setAt, hb, Bool.false_eq_true, if_false]
      exact ih (fun s t hs ht he ↦ hinj s t (by omega) (by omega) he) f j (by omega)

theorem writeBits_map_off (pos : Nat → Nat) (v : Nat) :
    ∀ (n : Nat) (f : BasisFn) (q : Nat), (∀ t, t < n → pos t ≠ q) →
      writeBits ((List.range n).map pos) v f q = f q := by
  intro n
  induction n with
  | zero => intro f q _; rfl
  | succ m ih =>
    intro f q h
    have hz : ((List.range (m + 1)).map pos).zipIdx =
        ((List.range m).map pos).zipIdx ++ [(pos m, m)] := by
      rw [List.range_succ, List.map_append, List.zipIdx_append, List.length_map,
        List.length_range]
      simp
    simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hb : (q == pos m) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun he ↦ h m (by omega) he.symm
    simp only [setAt, hb, Bool.false_eq_true, if_false]
    exact ih f q (fun t ht ↦ h t (by omega))

/-! ### The forward records' base and positions -/

def lkN (w : String → Nat) : Nat := 2 ^ (2 * w "w3") - 2 * w "w3" - 1
def swN (w : String → Nat) : Nat := 2 ^ (2 * w "w3") - 2 * w "w3" + 3 * w "ell"
def owN (w : String → Nat) : Nat := w "W3b" * swN w + w "ell" + 1
def CWFN (w : String → Nat) : Nat := lkN w + (w "W3a" - 2) * owN w + w "ell" + 1

def cbFN (w : String → Nat) : Nat :=
  w "cb" - w "u2" * (2 * w "W3b" * bandWidth w) - CWFN w - HoareUnloop3RecordSource.fourthWidth w
def recNN (w : String → Nat) : Nat := (w "W3a" - 2) * (w "W3b" + w "ell" + 1)
def recPosW (w : String → Nat) (t : Nat) : Nat :=
  recPosN (w "w3") (w "W3a") (w "W3b") (w "ell") (w "recBase") (cbFN w) t
def recWires (w : String → Nat) : List Nat := (List.range (recNN w)).map (recPosW w)

theorem pw_facts (w : String → Nat) : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3") := Nat.lt_two_pow_self

section vals
variable (fl : Nat) (ck : Ctx) (w : String → Nat) (hw : ∀ s, ck.lookupVar s = (w s : ℂ))
include hw


theorem lkwE_value : SExpr.evalF l3Defs fl ck lkwE = ((lkN w : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (w s) (hw s)
  have hp := pw_facts w
  exact valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3")))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3")) (by omega)) (evalF_lit_any _ _ _ 1)
    (by omega)

theorem swE_value : SExpr.evalF l3Defs fl ck HoareLoop3Input.stepExpr = ((swN w : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (w s) (hw s)
  have hp := pw_facts w
  exact evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3")))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3")) (by omega))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vv "ell"))

theorem cwfE_value (ha : 2 ≤ w "W3a") : SExpr.evalF l3Defs fl ck cwfE = ((CWFN w : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (w s) (hw s)
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (lkwE_value fl ck w hw) (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a")
      (evalF_lit_any _ _ _ 2) ha) (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (swE_value fl ck w hw)) (vv "ell"))
        (evalF_lit_any _ _ _ 1)))) (vv "ell")) (evalF_lit_any _ _ _ 1)

theorem l4wE_value : SExpr.evalF l3Defs fl ck l4wE = ((HoareUnloop3RecordSource.fourthWidth w : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (w s) (hw s)
  have h1 : w "w4" ≤ 2 ^ w "w4" := (Nat.lt_two_pow_self).le
  have h2 : w "w4" / 2 < 2 ^ (w "w4" / 2) := Nat.lt_two_pow_self
  have h3 : w "w4" - w "w4" / 2 < 2 ^ (w "w4" - w "w4" / 2) := Nat.lt_two_pow_self
  have hhalf := valN_fdiv l3Defs fl ck _ _ _ _ (vv "w4") (evalF_lit_any _ _ _ 2) (by norm_num)
  exact evalF_mul_nat _ _ _ _ _ _ _ (vv "W4") (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w4")) (vv "w4")
        h1)) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 5) (vv "f")))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) hhalf))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (valN_sub _ _ _ _ _ _ _ (vv "w4") hhalf
        (Nat.div_le_self _ _)))) (vv "w4") (by omega))

theorem bw2E_value : SExpr.evalF l3Defs fl ck bw2E =
    ((2 * w "W3b" * bandWidth w : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
    (valN_var _ _ _ _ _ (hw "W3b"))) (widthE_l3 fl ck w hw)

theorem cbFE_value (ha : 2 ≤ w "W3a")
    (htop : w "u2" * (2 * w "W3b" * bandWidth w) + CWFN w + HoareUnloop3RecordSource.fourthWidth w ≤ w "cb") :
    SExpr.evalF l3Defs fl ck cbFE = ((cbFN w : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (w s) (hw s)
  exact valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "cb")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "u2") (bw2E_value fl ck w hw)) (by omega))
    (cwfE_value fl ck w hw ha) (by omega)) (l4wE_value fl ck w hw) (by omega)

end vals

/-! ### The round's bands -/

section bands
variable (F : Nat) (ck : Ctx) (w : String → Nat) (hw : ∀ s, ck.lookupVar s = (w s : ℂ))
  (ha : 2 ≤ w "W3a")
  (htop : w "u2" * (2 * w "W3b" * bandWidth w) + CWFN w + HoareUnloop3RecordSource.fourthWidth w ≤ w "cb")
include hw ha htop

theorem strided3 (fl : Nat) (lo hi : SExpr) (a n : Nat)
    (hlo : SExpr.evalF l3Defs fl ck lo = (a : ℂ))
    (hhi : SExpr.evalF l3Defs fl ck hi = ((a + 3 * n : Nat) : ℂ)) :
    (Band.strided .q lo hi (.lit 3)).wires l3Defs fl ck = strideWires a 3 n := by
  rw [wires_strided_q _ _ _ _ _ _ a (a + 3 * n) 3 hlo hhi (evalF_lit_any _ _ _ 3) (by decide),
    show a + 3 * n - a + 3 - 1 = 3 * n + 3 - 1 by omega, stride_cells _ _ (by decide)]

/-- Every new band of the round's `assumes` and `ensures`, at fuel `F + 1`. -/
theorem rd_bands :
    (Band.range .q (.lit 0) (.var "dim")).wires l3Defs (F + 1) ck = strideWires 0 1 (w "dim") ∧
    (Band.range .q (.lit 0) (.var "cb")).wires l3Defs (F + 1) ck = strideWires 0 1 (w "cb") ∧
    (Band.range .q ((SExpr.var "cb").add bw2E) (.var "dim")).wires l3Defs (F + 1) ck =
      strideWires (w "cb" + 2 * w "W3b" * bandWidth w) 1
        (w "dim" - (w "cb" + 2 * w "W3b" * bandWidth w)) ∧
    dlogFullBand.wires l3Defs (F + 1) ck = strideWires (w "dlogBase" + 1) 3 (w "W3a" * w "w3") ∧
    resWBand.wires l3Defs (F + 1) ck = strideWires (w "resBase" + 1) 3 (RWn w) ∧
    roundBand.wires l3Defs (F + 1) ck = strideWires (w "cb") 1 (2 * w "W3b" * bandWidth w) ∧
    recMapBand.wires l3Defs (F + 1) ck = recWires w := by
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl ck s (w s) (hw s)
  have lit (fl n : Nat) := evalF_lit_any l3Defs fl ck n
  have hbw := bw2E_value (F + 1) ck w hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using wires_range_q l3Defs (F + 1) ck _ _ 0 (w "dim") (lit _ 0) (vv _ "dim")
  · simpa using wires_range_q l3Defs (F + 1) ck _ _ 0 (w "cb") (lit _ 0) (vv _ "cb")
  · exact wires_range_q l3Defs (F + 1) ck _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "cb") hbw)
      (vv _ "dim")
  · apply strided3 ck w hw ha htop (F + 1) _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "dlogBase")
      (lit _ 1))
    rw [show w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") =
      w "dlogBase" + 3 * (w "W3a" * w "w3") + 1 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv _ "W3a") (vv _ "w3"))))
      (lit _ 1)
  · have hrw : SExpr.evalF l3Defs (F + 1) ck resWE = ((RWn w : Nat) : ℂ) := by
      have := l3ResW_app_value F ck (.var "W3b") (.var "w3") (.var "ell") (w "W3b") (w "w3")
        (w "ell") (vv _ "W3b") (vv _ "w3") (vv _ "ell")
      unfold resWE; rw [this]; rfl
    apply strided3 ck w hw ha htop (F + 1) _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "resBase")
      (lit _ 1))
    rw [show w "resBase" + 1 + 3 * RWn w = w "resBase" + 3 * RWn w + 1 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) hrw)) (lit _ 1)
  · have := wires_range_q l3Defs (F + 1) ck _ _ _ _ (vv _ "cb")
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ "cb") hbw)
    rw [show w "cb" + 2 * w "W3b" * bandWidth w - w "cb" = 2 * w "W3b" * bandWidth w by omega]
      at this
    exact this
  · unfold recMapBand recWires
    simp only [Band.wires]
    have hn : SExpr.evalF l3Defs (F + 1) ck recNE = ((recNN w : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv _ "W3a") (lit _ 2) ha)
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "W3b") (vv _ "ell")) (lit _ 1))
    rw [valN_toN hn]
    have hsp : ((Space.q == Space.c) = false) := by decide
    simp only [hsp, Bool.false_eq_true, if_false, zero_add]
    apply List.map_congr_left
    intro t _
    dsimp only
    have hwt := HoareLoop4LawNumeric.bind_values ck w hw "t" t
    have vt (s : String) (hs : s ≠ "t") (fl : Nat) :
        SExpr.evalF l3Defs fl (ck.withVar "t" (t : ℂ)) (.var s) = (w s : ℂ) := by
      apply valN_var
      simpa [HoareLoop4LawNumeric.bindValues, hs] using hwt s
    have hcf : SExpr.evalF l3Defs F (ck.withVar "t" (t : ℂ)) cbFE = ((cbFN w : Nat) : ℂ) := by
      have hw' : ∀ s, (ck.withVar "t" (t : ℂ)).lookupVar s =
          (HoareLoop4LawNumeric.bindValues w "t" t s : ℂ) := hwt
      have := cbFE_value F _ (HoareLoop4LawNumeric.bindValues w "t" t) hw'
        (by simpa [HoareLoop4LawNumeric.bindValues] using ha)
        (by simpa [HoareLoop4LawNumeric.bindValues, cbFN, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN,
          bandWidth] using htop)
      rw [this]
      simp [cbFN, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN, bandWidth, HoareLoop4LawNumeric.bindValues]
    have hp := l3RecPos_app_value F (ck.withVar "t" (t : ℂ)) (.var "t") (.var "w3") (.var "W3a")
      (.var "W3b") (.var "ell") (.var "recBase") cbFE t (w "w3") (w "W3a") (w "W3b") (w "ell")
      (w "recBase") (cbFN w)
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
      (vt "w3" (by decide) _) (vt "W3a" (by decide) _) (vt "W3b" (by decide) _)
      (vt "ell" (by decide) _) (vt "recBase" (by decide) _) hcf ha
    unfold recPosRE
    rw [hp, toN_natCast]
    rfl

end bands

#verify_clean writeBits_map_at
#verify_clean writeBits_map_off
#verify_clean cbFE_value
#verify_clean rd_bands

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
