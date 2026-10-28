import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4TableAtoms

/-!
# Numeric forms of the fourth-loop table clauses

This module gives numeric forms of the source table clauses, shared by the step and the parent loop. The
lookup values are the tables' (`T.At c`) at the row's `P`, `modN`, `shT`. `LookupNumeric` and `VentNumeric`
are the numeric clauses with `lookup_iff` and `vent_iff`, `step_shape` and `loop_shape` read the rows'
clauses, and `trunc_pos_of_comparison` shows that the comparison clause forces `0 < trunc`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LawNumeric

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gL4StepReq gL4Req)
open HoareLoop4StepCells (fuel)
open HoareLoop4TableAtoms
open HoareDlogTables (Tables)

def bindValues (v : String → Nat) (s : String) (n : Nat) : String → Nat :=
  fun t ↦ if t = s then n else v t

theorem bind_values (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (s : String) (n : Nat) :
    ∀ t, (c.withVar s (n : ℂ)).lookupVar t = (bindValues v s n t : ℂ) := by
  intro t
  by_cases he : t = s
  · subst t; simp [Ctx.withVar, Ctx.lookupVar, bindValues]
  · simpa [Ctx.withVar, Ctx.lookupVar, bindValues, he, Ne.symm he] using hv t

def offsetExpr (loop : Bool) : SExpr := if loop then
  .add (.var "tOff") (.mul (.mul (.var "j") (.lit 2)) (.pow (.lit 2) (.var "w4")))
  else .var "tOff"

def offset (loop : Bool) (v : String → Nat) : Nat :=
  if loop then v "tOff" + v "j" * 2 * 2 ^ v "w4" else v "tOff"

theorem offset_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (loop : Bool) :
    SExpr.evalF gDefs F c (offsetExpr loop) = (offset loop v : ℂ) := by
  cases loop with
  | false => exact valN_var _ _ _ _ _ (hv "tOff")
  | true =>
    exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "tOff"))
      (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "j")) (evalF_lit_any _ _ _ _))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "w4"))))

def lookupOffset (loop cmp : Bool) : SExpr := if cmp then
  .add (offsetExpr loop) (.pow (.lit 2) (.var "w4")) else offsetExpr loop

def lookupLaw (loop cmp : Bool) : SProp' := .allLt "addr" (.pow (.lit 2) (.var "w4"))
  (.cmp .eq (.app "lookupVal" [.var "w4", .add (.var "f") (.lit 1),
    lookupOffset loop cmp, .var "addr"]) (if cmp then comparisonRhs else lawRhs))

def LookupNumeric (T : Tables) (loop cmp : Bool) (v : String → Nat) (tanf : Nat → Nat) : Prop :=
  ∀ addr < 2 ^ v "w4",
    AnfFold.anfFoldN tanf (v "w4") (v "f" + 1)
        (if cmp then offset loop v + 2 ^ v "w4" else offset loop v) addr (2 ^ v "w4") =
      if cmp then 2 ^ (v "f" + 1) - (v "trunc" - (v "trunc" -
        HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i")
          (v "j") addr) % v "trunc")
      else (2 ^ (v "f" + 1) - (v "trunc" -
        HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i")
          (v "j") addr) % v "trunc") % 2 ^ (v "f" + 1)

/-- The comparison clause forces `0 < trunc`: at `trunc = 0` its right side would be
`2^(f+1)`, beyond every `(f+1)`-bit lookup word. -/
theorem trunc_pos_of_comparison (T : Tables) (loop : Bool) (v : String → Nat)
    (tanf : Nat → Nat) (h : LookupNumeric T loop true v tanf) : 0 < v "trunc" := by
  rcases Nat.eq_zero_or_pos (v "trunc") with h0 | hp
  · exfalso
    have he := h 0 (Nat.two_pow_pos _)
    have hl := HoareLoop3StepValue.fold_lt tanf (v "w4") (v "f" + 1)
      (offset loop v + 2 ^ v "w4") 0 (2 ^ v "w4")
    rw [if_pos rfl, if_pos rfl, h0] at he
    simp only [Nat.zero_sub, Nat.zero_mod, Nat.sub_zero] at he
    omega
  · exact hp

theorem allLt_iff (F : Nat) (c : Ctx) (s : String) (bd : SExpr) (body : SProp')
    (n : Nat) (hn : SExpr.evalF gDefs F c bd = (n : ℂ)) :
    SProp'.holds gDefs F c (.allLt s bd body) ↔
      ∀ x < n, SProp'.holds gDefs F (c.withVar s (x : ℂ)) body := by
  change (∀ x < toN (SExpr.evalF gDefs F c bd), _) ↔ _
  rw [hn, toN_natCast]

theorem lookup_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (loop cmp : Bool) (tanf : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ)) (T : Tables) (hT : T.At c)
    (hM : v "modN" / 2 ^ v "shT" ≤ v "trunc") (htl : v "trunc" ≤ 2 ^ v "f") :
    SProp'.holds gDefs (fuel F v) c (lookupLaw loop cmp) ↔ LookupNumeric T loop cmp v tanf := by
  rw [lookupLaw, allLt_iff _ _ _ _ _ (2 ^ v "w4")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "w4")))]
  apply forall_congr'
  intro addr
  apply forall_congr'
  intro ha
  let cc := c.withVar "addr" (addr : ℂ)
  have vv (fl : Nat) (s : String) (hne : s ≠ "addr") :
      SExpr.evalF gDefs fl cc (.var s) = (v s : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using hv s
  have va (fl : Nat) : SExpr.evalF gDefs fl cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have hcv (s : String) (hne : s ≠ "addr") : cc.lookupVar s = (v s : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using hv s
  have vo (fl : Nat) : SExpr.evalF gDefs fl cc (offsetExpr loop) = (offset loop v : ℂ) := by
    have he := offset_value fl cc (bindValues v "addr" addr) (bind_values c v hv _ _) loop
    cases loop <;> exact he
  cases cmp with
  | false =>
    exact law_cmp_iff F cc _ _ _ _ _ _ _ tanf ht _ vo
      (fun fl ↦ vv fl "w4" (by decide)) (fun fl ↦ vv fl "f" (by decide))
      (fun fl ↦ vv fl "trunc" (by decide)) (fun fl ↦ vv fl "i" (by decide))
      (fun fl ↦ vv fl "j" (by decide)) va T hT (v "P") (v "modN") (v "shT")
      (hcv "P" (by decide)) (hcv "modN" (by decide)) (hcv "shT" (by decide)) hM htl
  | true =>
    have vo' (fl : Nat) : SExpr.evalF gDefs fl cc (lookupOffset loop true) =
        ((offset loop v + 2 ^ v "w4" : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (vo fl)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv fl "w4" (by decide)))
    exact comparison_cmp_iff F cc _ _ _ _ _ _ _ tanf ht _ vo'
      (fun fl ↦ vv fl "w4" (by decide)) (fun fl ↦ vv fl "f" (by decide))
      (fun fl ↦ vv fl "trunc" (by decide)) (fun fl ↦ vv fl "i" (by decide))
      (fun fl ↦ vv fl "j" (by decide)) va T hT (v "P") (v "modN") (v "shT")
      (hcv "P" (by decide)) (hcv "modN" (by decide)) (hcv "shT" (by decide)) hM htl

def cubeExpr (loop : Bool) : SExpr :=
  .add (offsetExpr loop) (.mul (.var "cube") (.pow (.lit 2) (.var "w4")))

def ventLaw (loop : Bool) : SProp' := .allLt "cube" (.lit 2)
  (.allLt "b" (.add (.var "f") (.lit 1))
    (.allLt "mL" (.pow (.lit 2) HoareLoop4TableLaws.halfExpr)
      (.allLt "mH" (.pow (.lit 2) HoareLoop4TableLaws.restExpr) (ventAtom (cubeExpr loop)))))

def VentNumeric (loop : Bool) (v : String → Nat) (tanf tb : Nat → Nat) : Prop :=
  ∀ k < 2, ∀ b < v "f" + 1, ∀ lo < 2 ^ (v "w4" / 2),
    ∀ hi < 2 ^ (v "w4" - v "w4" / 2),
      (tb ((offset loop v + k * 2 ^ v "w4") * 4096 + b * 2 ^ (v "w4" / 2) + lo)).testBit hi =
        (tanf (offset loop v + k * 2 ^ v "w4" + lo + 2 ^ (v "w4" / 2) * hi)).testBit b

theorem vent_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (loop : Bool) (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) :
    SProp'.holds gDefs (F + 1) c (ventLaw loop) ↔ VentNumeric loop v tanf tb := by
  rw [ventLaw, allLt_iff _ _ _ _ _ 2 (evalF_lit_any _ _ _ _)]
  apply forall_congr'; intro k
  apply forall_congr'; intro hk
  let ck := c.withVar "cube" (k : ℂ)
  let vk := bindValues v "cube" k
  have hvk := bind_values c v hv "cube" k
  rw [allLt_iff _ _ _ _ _ (v "f" + 1)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvk "f")) (evalF_lit_any _ _ _ _))]
  apply forall_congr'; intro b
  apply forall_congr'; intro hbit
  let cb := ck.withVar "b" (b : ℂ)
  let vb := bindValues vk "b" b
  have hvb := bind_values ck vk hvk "b" b
  have vhalf : SExpr.evalF gDefs (F + 1) cb HoareLoop4TableLaws.halfExpr =
      ((v "w4" / 2 : Nat) : ℂ) := valN_fdiv _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hvb "w4")) (evalF_lit_any _ _ _ _) (by decide)
  rw [allLt_iff _ _ _ _ _ (2 ^ (v "w4" / 2))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vhalf)]
  apply forall_congr'; intro lo
  apply forall_congr'; intro hlo
  let cl := cb.withVar "mL" (lo : ℂ)
  let vl := bindValues vb "mL" lo
  have hvl := bind_values cb vb hvb "mL" lo
  have vrest : SExpr.evalF gDefs (F + 1) cl HoareLoop4TableLaws.restExpr =
      ((v "w4" - v "w4" / 2 : Nat) : ℂ) := valN_sub _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hvl "w4"))
    (valN_fdiv _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvl "w4")) (evalF_lit_any _ _ _ _)
      (by decide)) (Nat.div_le_self _ _)
  rw [allLt_iff _ _ _ _ _ (2 ^ (v "w4" - v "w4" / 2))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vrest)]
  apply forall_congr'; intro hi
  apply forall_congr'; intro hhi
  let cc := cl.withVar "mH" (hi : ℂ)
  let vc := bindValues vl "mH" hi
  have hvc := bind_values cl vl hvl "mH" hi
  have vo : SExpr.evalF gDefs F cc (offsetExpr loop) = (offset loop v : ℂ) := by
    have he := offset_value F cc vc hvc loop
    cases loop <;> exact he
  have vcu : SExpr.evalF gDefs F cc (cubeExpr loop) =
      ((offset loop v + k * 2 ^ v "w4" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ vo (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvc "cube"))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hvc "w4"))))
  exact vent_atom_iff F cc _ _ _ _ _ tanf tb ht hb _ vcu
    (valN_var _ _ _ _ _ (hvc "w4")) (valN_var _ _ _ _ _ (hvc "b"))
    (valN_var _ _ _ _ _ (hvc "mL")) (valN_var _ _ _ _ _ (hvc "mH"))

theorem step_shape : HoareLoop4Admission.stepLaw =
    .and (lookupLaw false false) (.and (ventLaw false) (lookupLaw false true)) := rfl

theorem loop_shape : HoareLoop4Admission.loopLaw =
    .and (.allLt "j" (.var "W4") (lookupLaw true false))
      (.and (.allLt "j" (.var "W4") (ventLaw true))
        (.allLt "j" (.var "W4") (lookupLaw true true))) := rfl

#verify_clean bind_values
#verify_clean offset_value
#verify_clean allLt_iff
#verify_clean lookup_iff
#verify_clean trunc_pos_of_comparison
#verify_clean vent_iff
#verify_clean step_shape
#verify_clean loop_shape

end FormalRV.Audit.Gidney2025.HoareLoop4LawNumeric
