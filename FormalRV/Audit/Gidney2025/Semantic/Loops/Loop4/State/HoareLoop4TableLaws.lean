import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepChannel

/-!
# Table laws read from the parsed fourth-step row

This module reads the two table laws `ventLaw` and `comparisonLaw` from the actual parsed fourth-step row
(`laws_split`, `vent_shape`, `comparison_shape`) and gives their numeric forms (`vent_numeric`,
`comparison_numeric`). These lemmas discharge the channel's hypotheses; they do not assume table correctness.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4TableLaws

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gL4StepReq)
open HoareLoop4Admission (stepLaw step_requires_split)
open HoareLoop4StepCells (fuel guard_of_requires)
open HoareLoop4StepLowering (half rest)
open HoareLoop4StepChannel (VentLaw)
open HoareDlogTables (Tables)

def ventLaw : SProp' := match stepLaw with
  | .and _ (.and l _) => l
  | _ => .tt

def comparisonLaw : SProp' := match stepLaw with
  | .and _ (.and _ r) => r
  | _ => .tt

def cubeExpr : SExpr := .add (.var "tOff")
  (.mul (.var "cube") (.pow (.lit 2) (.var "w4")))
def halfExpr : SExpr := .fdiv (.var "w4") (.lit 2)
def restExpr : SExpr := .sub (.var "w4") halfExpr
def barIndex : SExpr := .add (.add (.mul cubeExpr (.lit 4096))
  (.mul (.var "b") (.pow (.lit 2) halfExpr))) (.var "mL")
def anfIndex : SExpr := .add (.add cubeExpr (.var "mL"))
  (.mul (.pow (.lit 2) halfExpr) (.var "mH"))

theorem vent_shape : ventLaw = .allLt "cube" (.lit 2)
    (.allLt "b" (.add (.var "f") (.lit 1))
      (.allLt "mL" (.pow (.lit 2) halfExpr)
        (.allLt "mH" (.pow (.lit 2) restExpr)
          (.cmp .eq (.app "bit" [.idx "Tbar" barIndex, .var "mH"])
            (.app "bit" [.idx "Tanf" anfIndex, .var "b"]))))) := rfl

theorem comparison_shape : comparisonLaw = .allLt "addr" (.pow (.lit 2) (.var "w4"))
    (.cmp .eq
      (.app "lookupVal" [.var "w4", .add (.var "f") (.lit 1),
        .add (.var "tOff") (.pow (.lit 2) (.var "w4")), .var "addr"])
      (.sub (.pow (.lit 2) (.add (.var "f") (.lit 1)))
        (.sub (.var "trunc") (.mod (.sub (.var "trunc")
          (.app "lookup4Val" [.var "w4", .var "i", .var "j", .var "addr"]))
            (.var "trunc"))))) := rfl

theorem laws_split : stepLaw =
    .and HoareLoop4Admission.stepMainLaw (.and ventLaw comparisonLaw) := rfl

theorem vent_numeric (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4StepReq.requires)
    (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (k : Nat) (hk : k < 2) :
    VentLaw v tanf tb (v "tOff" + k * 2 ^ v "w4") := by
  have law : SProp'.holds gDefs (F + 1) c ventLaw := by
    rw [step_requires_split, laws_split] at hr
    exact hr.1.2.1
  rw [vent_shape] at law
  have h0 := law k (by simpa only [evalF_lit_any, toN_natCast] using! hk)
  intro b hbit lo hlo hi hhi
  let ck := c.withVar "cube" (k : ℂ)
  let cb := ck.withVar "b" (b : ℂ)
  let cl := cb.withVar "mL" (lo : ℂ)
  let cc := cl.withVar "mH" (hi : ℂ)
  have vf : SExpr.evalF gDefs (F + 1) ck (.add (.var "f") (.lit 1)) =
      ((v "f" + 1 : Nat) : ℂ) := by
    simpa [ck, evalF_add_any, evalF_var_any, evalF_lit_any, Ctx.lookupVar, Ctx.withVar,
      Nat.cast_add] using! congrArg (fun x : ℂ ↦ x + 1) (hv "f")
  have h1 := h0 b (by
    change b < toN (SExpr.evalF gDefs (F + 1) ck _)
    rw [vf, toN_natCast]
    exact hbit)
  have wcb : cb.lookupVar "w4" = (v "w4" : ℂ) := by
    simpa [cb, ck, Ctx.lookupVar, Ctx.withVar] using! hv "w4"
  have vhalf : SExpr.evalF gDefs (F + 1) cb halfExpr = (half v : ℂ) :=
    valN_fdiv _ _ _ _ _ _ _ (valN_var _ _ _ _ _ wcb) (evalF_lit_any _ _ _ _) (by decide)
  have h2 := h1 lo (by
    change lo < toN (SExpr.evalF gDefs (F + 1) cb _)
    rw [valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vhalf)]
    exact hlo)
  have wcl : cl.lookupVar "w4" = (v "w4" : ℂ) := by
    simpa [cl, cb, ck, Ctx.lookupVar, Ctx.withVar] using! hv "w4"
  have vrhalf : SExpr.evalF gDefs (F + 1) cl halfExpr = (half v : ℂ) :=
    valN_fdiv _ _ _ _ _ _ _ (valN_var _ _ _ _ _ wcl) (evalF_lit_any _ _ _ _) (by decide)
  have vrest : SExpr.evalF gDefs (F + 1) cl restExpr = (rest v : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ wcl) vrhalf (Nat.div_le_self _ _)
  have he := h2 hi (by
    change hi < toN (SExpr.evalF gDefs (F + 1) cl _)
    rw [valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vrest)]
    exact hhi)
  have vv (s : String) (h0 : s ≠ "cube") (h1 : s ≠ "b")
      (h2 : s ≠ "mL") (h3 : s ≠ "mH") :
      SExpr.evalF gDefs F cc (.var s) = (v s : ℂ) := by
    simpa [cc, cl, cb, ck, evalF_var_any, Ctx.lookupVar, Ctx.withVar,
      Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3] using! hv s
  have vk : SExpr.evalF gDefs F cc (.var "cube") = (k : ℂ) := by
    simp [cc, cl, cb, ck, evalF_var_any, Ctx.lookupVar, Ctx.withVar]
  have vb : SExpr.evalF gDefs F cc (.var "b") = (b : ℂ) := by
    simp [cc, cl, cb, ck, evalF_var_any, Ctx.lookupVar, Ctx.withVar]
  have vl : SExpr.evalF gDefs F cc (.var "mL") = (lo : ℂ) := by
    simp [cc, cl, cb, ck, evalF_var_any, Ctx.lookupVar, Ctx.withVar]
  have vh : SExpr.evalF gDefs F cc (.var "mH") = (hi : ℂ) := by
    simp [cc, cl, cb, ck, evalF_var_any, Ctx.lookupVar, Ctx.withVar]
  have vp := valN_pow gDefs F cc (.lit 2) (.var "w4") 2 (v "w4")
    (evalF_lit_any _ _ _ _) (vv "w4" (by decide) (by decide) (by decide) (by decide))
  have vc : SExpr.evalF gDefs F cc cubeExpr = ((v "tOff" + k * 2 ^ v "w4" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "tOff" (by decide) (by decide) (by decide) (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ vk vp)
  have vhf : SExpr.evalF gDefs F cc halfExpr = (half v : ℂ) :=
    valN_fdiv _ _ _ _ _ _ _ (vv "w4" (by decide) (by decide) (by decide) (by decide))
      (evalF_lit_any _ _ _ _) (by decide)
  have vph := valN_pow gDefs F cc (.lit 2) halfExpr 2 (half v) (evalF_lit_any _ _ _ _) vhf
  have viB : SExpr.evalF gDefs F cc barIndex =
      (((v "tOff" + k * 2 ^ v "w4") * 4096 + b * 2 ^ half v + lo : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ vc (evalF_lit_any _ _ _ _)) (evalF_mul_nat _ _ _ _ _ _ _ vb vph)) vl
  have viA : SExpr.evalF gDefs F cc anfIndex =
      ((v "tOff" + k * 2 ^ v "w4" + lo + 2 ^ half v * hi : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vc vl) (evalF_mul_nat _ _ _ _ _ _ _ vph vh)
  have vB := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F cc
    (.idx "Tbar" barIndex) (.var "mH")
    (tb ((v "tOff" + k * 2 ^ v "w4") * 4096 + b * 2 ^ half v + lo)) hi
    (by rw [evalF_idx_any, viB, toN_natCast]; exact hb _) vh
  have vA := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F cc
    (.idx "Tanf" anfIndex) (.var "b")
    (tanf (v "tOff" + k * 2 ^ v "w4" + lo + 2 ^ half v * hi)) b
    (by rw [evalF_idx_any, viA, toN_natCast]; exact ht _) vb
  change toI (SExpr.evalF gDefs (F + 1) cc _) =
    toI (SExpr.evalF gDefs (F + 1) cc _) at he
  rw [vB, vA, toI_natCast, toI_natCast] at he
  unfold bitN at he
  split at he <;> split at he <;> simp_all

theorem comparison_numeric (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4StepReq.requires)
    (tanf : Nat → Nat) (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (T : Tables) (hT : T.At c)
    (addr : Nat) (ha : addr < 2 ^ v "w4") :
    AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) (v "tOff" + 2 ^ v "w4") addr
        (2 ^ v "w4") =
      2 ^ (v "f" + 1) - (v "trunc" - (v "trunc" -
        HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4") (v "i")
          (v "j") addr) % v "trunc") := by
  have hg := HoareLoop4StepCells.layout v (guard_of_requires F c v hv hr)
  have law : SProp'.holds gDefs (fuel F v) c comparisonLaw := by
    rw [step_requires_split, laws_split] at hr
    exact hr.1.2.2
  rw [comparison_shape] at law
  have he := law addr (by
    rw [valN_toN (valN_pow gDefs (fuel F v) c _ _ 2 (v "w4") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv "w4")))]
    exact ha)
  let cc := c.withVar "addr" (addr : ℂ)
  have vv (f : Nat) (s : String) (hne : s ≠ "addr") :
      SExpr.evalF gDefs f cc (.var s) = (v s : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using! hv s
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vw (f : Nat) := evalF_add_nat gDefs f cc _ _ (v "f") 1 (vv f "f" (by decide))
    (evalF_lit_any _ _ _ _)
  have vo (f : Nat) : SExpr.evalF gDefs f cc
      (.add (.var "tOff") (.pow (.lit 2) (.var "w4"))) =
      ((v "tOff" + 2 ^ v "w4" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv f "tOff" (by decide))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv f "w4" (by decide)))
  have hl := AnfFold.lookupVal_value_at tanf (v "w4") (v "f" + 1)
    (v "tOff" + 2 ^ v "w4") addr (F + v "w4" + 6) cc ht _ _ _ _
    (fun f ↦ vv f "w4" (by decide)) vw vo va
  have hf : F + v "w4" + 6 + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 2 =
      fuel F v := by unfold fuel; omega
  rw [hf] at hl
  have hcv (s : String) (hne : s ≠ "addr") : cc.lookupVar s = (v s : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using! hv s
  have hi := HoareContributionValues.lookup4_app_value
    (F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3) cc (.var "w4") (.var "i")
    (.var "j") (.var "addr") (v "w4") (v "i") (v "j") addr T hT (v "P") (v "modN") (v "shT")
    (hcv "P" (by decide)) (hcv "modN" (by decide)) (hcv "shT" (by decide))
    (vv _ "w4" (by decide)) (vv _ "i" (by decide)) (vv _ "j" (by decide)) (va _)
  have hf2 : F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3 + v "w4" + 5 =
      fuel F v := by unfold fuel; omega
  rw [hf2] at hi
  have hp := hg.trunc_pos
  have h730 := hg.trunc_ge
  have hx := HoareLoop4StepCells.window_lt_trunc T v hp h730 (v "w4") (v "i") (v "j") addr
  set x := HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4")
    (v "i") (v "j") addr
  have htl := hg.trunc_le
  have hpow : 2 ^ v "f" ≤ 2 ^ (v "f" + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hs : (v "trunc" - x) % v "trunc" < v "trunc" := Nat.mod_lt _ hp
  have vr := valN_sub gDefs (fuel F v) cc _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "f" + 1) (evalF_lit_any _ _ _ _) (vw _))
    (valN_sub _ _ _ _ _ _ _ (vv _ "trunc" (by decide))
      (valN_mod _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (vv _ "trunc" (by decide)) hi (by omega))
        (vv _ "trunc" (by decide)) hp) (by omega)) (by omega)
  change toI (SExpr.evalF gDefs (fuel F v) cc _) = toI (SExpr.evalF gDefs (fuel F v) cc _) at he
  rw [hl, vr, toI_natCast, toI_natCast] at he
  exact_mod_cast he

#verify_clean vent_shape
#verify_clean comparison_shape
#verify_clean laws_split
#verify_clean vent_numeric
#verify_clean comparison_numeric

end FormalRV.Audit.Gidney2025.HoareLoop4TableLaws
