import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackFamily

/-!
# Add-back row: writer interpretation

This module interprets the writers of the proposed persistent add-back row with the maintained writer
semantics: spectator words are written first and the specified data bands override them (`spectator`,
`core`, `writer`, `writer_basis`, `rail_wires`). The postcondition omits only the conditional adder's
scratch band.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackWriter

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareModAddBackPlacement (Layout)
open HoareModAddBackFamily (label)
open HoareModAddBackChain (result)
open ModAddBackRow (flagW)
open ResourceProof (gDefs)

def baseE : SExpr := .var "base"
def widthE : SExpr := .add (.var "bits") (.lit 1)
def railEnd : SExpr := .add baseE (.mul (.lit 3) widthE)
def flagAt : SExpr := .add railEnd (.lit 2)
def scratchEnd : SExpr := .add (.var "cb") (.var "bits")
def recAt : SExpr := .add (.var "cb") (.var "rOff")

def rail (r : Nat) : Band :=
  .strided .q (if r = 0 then baseE else .add baseE (.lit r))
    (if r = 0 then railEnd else .add railEnd (.lit r)) (.lit 3)

def spectator (post : Bool) : Writer :=
  if post then
    (Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
      (.ketE (.shr (.var "z") scratchEnd) (.range .q scratchEnd (.var "dim")))
  else .ketE (.var "z") (.range .q (.lit 0) (.var "dim"))

def core (post : Bool) : Writer :=
  ((((spectator post).tensor (.ketConst false (rail 0))).tensor
    (.ketE (if post then HoareModAddBackSource.resultExpr else .var "b") (rail 1))).tensor
      (.ketConst false (rail 2))).tensor (.ketConst false (.one .q flagAt))

def writer (post : Bool) : Writer :=
  if post then (core true).tensor (.ketE (.var "m") (.one .q recAt))
  else ((core false).tensor
    (.ketConst false (.range .q (.var "cb") scratchEnd))).tensor
      (.ketConst false (.one .q recAt))

theorem is_basis (post : Bool) : isBasisWriter (writer post) = true := by
  cases post <;> rfl

theorem rail_wires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (r : Nat) :
    Band.wires gDefs F c (rail r) = strideWires (v "base" + r) 3 (v "bits" + 1) := by
  have vb := valN_var gDefs F c "base" (v "base") (hv "base")
  have vw := HoareModAddSub.width_value F (v "bits") c (hv "bits")
  have ve : SExpr.evalF gDefs F c railEnd =
      ((v "base" + 3 * (v "bits" + 1) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ vb (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vw)
  have hlo : SExpr.evalF gDefs F c (if r = 0 then baseE else .add baseE (.lit r)) =
      ((v "base" + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst r; simpa using! vb
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ vb (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c (if r = 0 then railEnd else .add railEnd (.lit r)) =
      ((v "base" + 3 * (v "bits" + 1) + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst r; simpa using! ve
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ ve (evalF_lit_any _ _ _ _)
  rw [rail, wires_strided_q _ _ _ _ _ _ _ _ 3 hlo hhi (evalF_lit_any _ _ _ _) (by decide)]
  congr 1
  rw [show v "base" + 3 * (v "bits" + 1) + r - (v "base" + r) + 3 - 1 =
    3 * (v "bits" + 1) + 3 - 1 by omega, stride_cells _ 3 (by decide)]

theorem writer_basis (post : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hz : v "z" < 2 ^ v "dim") :
    basisOf gDefs (F + 1) c (writer post) (fun _ ↦ false) =
      label (v "base") (v "bits") (v "cb") (v "rOff") (v "z")
        (if post then result (v "bits") (v "p") (v "b") else v "b")
        (if post then v "m" else 0) := by
  have hd := h.records_after
  have hp := h.persistent_after
  have hr := h.records_fit
  have va (n : String) := valN_var gDefs (F + 1) c n (v n) (hv n)
  have ve : SExpr.evalF gDefs (F + 1) c railEnd =
      ((v "base" + 3 * (v "bits" + 1) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (va "base")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
        (HoareModAddSub.width_value (F + 1) (v "bits") c (hv "bits")))
  have vf : SExpr.evalF gDefs (F + 1) c flagAt =
      ((v "base" + flagW (v "bits") : Nat) : ℂ) := by
    simpa only [flagW, Nat.add_assoc] using!
      evalF_add_nat gDefs (F + 1) c railEnd (.lit 2) _ 2 ve (evalF_lit_any _ _ _ _)
  have vs : SExpr.evalF gDefs (F + 1) c scratchEnd =
      ((v "cb" + v "bits" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (va "cb") (va "bits")
  have vr : SExpr.evalF gDefs (F + 1) c recAt =
      ((v "cb" + v "rOff" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (va "cb") (va "rOff")
  have hfl := wires_one_q gDefs (F + 1) c flagAt _ vf
  have hrec := wires_one_q gDefs (F + 1) c recAt _ vr
  have hsc := wires_range_q gDefs (F + 1) c (.var "cb") scratchEnd _ _ (va "cb") vs
  have hz0 := wires_range_q gDefs (F + 1) c (.lit 0) (.var "dim") _ _
    (evalF_lit_any _ _ _ _) (va "dim")
  have hzl := wires_range_q gDefs (F + 1) c (.lit 0) (.var "cb") _ _
    (evalF_lit_any _ _ _ _) (va "cb")
  have hzh := wires_range_q gDefs (F + 1) c scratchEnd (.var "dim") _ _ vs (va "dim")
  have vshift := valN_toN
    (valN_shr gDefs (F + 1) c (.var "z") scratchEnd _ _ (va "z") vs)
  have vresult := valN_toN (HoareModAddBackSource.result_value F (v "bits") (v "p")
    (v "b") c (hv "bits") (hv "p") (hv "b"))
  have high (q : Nat) (hq : v "dim" ≤ q) : (v "z").testBit q = false :=
    Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) hq))
  funext q
  cases post <;>
    simp only [writer, core, spectator, Bool.false_eq_true, ite_false, ite_true, basisOf] <;>
    simp only [hfl, hrec, hsc, hz0, hzl, hzh, rail_wires _ _ _ hv,
      valN_toN (va "z"), valN_toN (va "b"), valN_toN (va "m"), vshift, vresult] <;>
    simp only [HoareConstAddCoherent.writeBits_ite1, HoareConstAddCoherent.writeBits_ite3,
      HoareConstAddCoherent.writeBits_one_ite, HoareConstAddCoherent.clear_ite1,
      HoareConstAddCoherent.clear_ite3, HoareConstAddCoherent.testBit_div_pow,
      List.foldl_cons, List.foldl_nil, setAt, label, HoareConstAddCoherent.labIn,
      Nat.zero_testBit, true_and, Nat.sub_zero, Nat.add_zero, beq_iff_eq] <;>
    rcases (show q = v "cb" + v "rOff" ∨ q = v "base" + flagW (v "bits") ∨
        (v "base" ≤ q ∧ q < v "base" + 3 * (v "bits" + 1) ∧
          (q - v "base") % 3 = 0) ∨
        (v "base" ≤ q ∧ q < v "base" + 3 * (v "bits" + 1) ∧
          (q - v "base") % 3 = 1) ∨
        (v "base" ≤ q ∧ q < v "base" + 3 * (v "bits" + 1) ∧
          (q - v "base") % 3 = 2) ∨
        (v "cb" ≤ q ∧ q < v "cb" + v "bits") ∨
        (q < v "dim" ∧ q ≠ v "cb" + v "rOff" ∧
          q ≠ v "base" + flagW (v "bits") ∧
          ¬ (v "base" ≤ q ∧ q < v "base" + 3 * (v "bits" + 1)) ∧
          ¬ (v "cb" ≤ q ∧ q < v "cb" + v "bits")) ∨ v "dim" ≤ q by
            unfold flagW; omega) with hq | hq | hq | hq | hq | hq | hq | hq <;>
    simp (disch := unfold flagW at *; omega) only [ite_eq_left, ite_eq_right, ite_true] <;>
    first | rfl | (congr 1; omega) | (rw [high q (by omega)]) |
      (split_ifs <;> first | rfl | (congr 1; omega) | omega)

#verify_clean is_basis
#verify_clean rail_wires
#verify_clean writer_basis

end FormalRV.Audit.Gidney2025.HoareModAddBackWriter
