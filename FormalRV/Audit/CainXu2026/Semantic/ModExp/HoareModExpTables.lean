import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpScalars
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource

/-!
# Cain–Xu modexp table admission from the top row

This module admits the modexp call's two table clauses from the parsed Cain–Xu top row. The phase polynomial
is evaluated by the shared GE proof (`phase_word_value`, with `phase_agree` and `phase_closed` checking its
define dependencies against this source); `phase_of_top` supplies every packed phase-table block and
`truth_of_top` bounds the truth-table addresses each nested loop uses. `table_guard_iff_values` decodes both
table clauses without strengthening their quantifier domains, `table_guard_of_values` encodes them back, and
`modexp_pre_of_top` gives the full admission of the call.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CainXu2026.HoareModExpTables
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr FormalRV.QParamSpec.BasisRail
open ProgramProof (cxDefs cxTopReq)
open HoareModExpIQFT
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (phaseWordN)

private theorem lookup_update {c : Ctx} {v : String → Nat}
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (key : String) (n : Nat) :
    ∀ name, (c.withVar key (n : ℂ)).lookupVar name = (Function.update v key n name : ℂ) := by
  intro name
  by_cases h : key = name
  · subst name
    simp [CtxCongr.lookupVar_withVar]
  · rw [CtxCongr.lookupVar_withVar, ite_eq_right h, Function.update_of_ne (Ne.symm h)]
    exact hv name

private def phaseDefinitions : List String :=
  ["gePhaseWord", "gePhaseCoeff", "halfLo", "halfHi", "bit", "ppSpec"]

private theorem phase_agree : DefAgreeOn
    FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs cxDefs phaseDefinitions := by
  intro nm hn
  simp only [phaseDefinitions, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem phase_closed : DefClosedOn
    FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs phaseDefinitions := by
  intro nm hn d hd x hx
  simp only [phaseDefinitions, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs] at hd
    subst d
    simp_all [SExpr.appsOf, phaseDefinitions] <;> tauto

/-- Reuse the existing polynomial evaluator, with its dependencies checked against this source. -/
theorem phase_word_value (F : Nat) (c : Ctx) (WE TE IE LE : SExpr) (w t i lo : Nat)
    (T : Nat → Nat)
    (hargs : ∀ e ∈ [WE, TE, IE, LE], SExpr.appsOf e = [])
    (hw : SExpr.evalF cxDefs (F + 3) c WE = (w : ℂ))
    (ht : SExpr.evalF cxDefs (F + 3) c TE = (t : ℂ))
    (hi : SExpr.evalF cxDefs (F + 3) c IE = (i : ℂ))
    (hl : SExpr.evalF cxDefs (F + 3) c LE = (lo : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (.app "gePhaseWord" [WE, TE, IE, LE]) =
      (phaseWordN (w / 2) (w - w / 2) (fun a => bitN (T (t + a)) i) lo : ℂ) := by
  have cv (f : Nat) (e : SExpr) (he : ∀ x ∈ SExpr.appsOf e, x ∈ phaseDefinitions) :=
    evalF_defEnv_congr FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs cxDefs
      phaseDefinitions phase_agree phase_closed f e he c
  have ca (f : Nat) (e : SExpr) (he : e ∈ [WE, TE, IE, LE]) :=
    cv f e (by simp [hargs e he])
  rw [← cv (F + 4) (.app "gePhaseWord" [WE, TE, IE, LE]) (by
    simp [SExpr.appsOf, hargs WE (by simp), hargs TE (by simp),
      hargs IE (by simp), hargs LE (by simp), phaseDefinitions])]
  apply FormalRV.Audit.GidneyEkera2021.HoarePhaseTableSource.word_value F c WE TE IE LE w t i lo T
  · exact (ca _ WE (by simp)).trans hw
  · exact (ca _ TE (by simp)).trans ht
  · exact (ca _ IE (by simp)).trans hi
  · exact (ca _ LE (by simp)).trans hl
  · intro a _; exact hT _

private def ww : SExpr := .add (.var "wExp") (.var "wMul")
private def half : SExpr := .pow (.lit 2) (.app "halfLo" [ww])
private def offset : SExpr := .mul (.var "b") (.var "tSize")
private def phaseIndex : SExpr :=
  .add (.add (.mul offset (.mul (.var "W") half)) (.mul (.var "i") half)) (.var "lo")
private def phaseField : SProp' :=
  .allLt "b" (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
    (.allLt "i" (.var "W") (.allLt "lo" half
      (.cmp .eq (.idx "Tbar" phaseIndex) (.app "gePhaseWord" [ww, offset, .var "i", .var "lo"]))))

private theorem phase_field (F : Nat) (c : Ctx)
    (h : SProp'.holds cxDefs F c cxTopReq.requires) :
    SProp'.holds cxDefs F c phaseField := by
  unfold cxTopReq at h
  simp only [phaseField, phaseIndex, offset, half, ww, SProp'.holds] at h ⊢
  tauto

private theorem width_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    SExpr.evalF cxDefs F c ww = ((v "wExp" + v "wMul" : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "wExp")) (valN_var _ _ _ _ _ (hv "wMul"))

private theorem half_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c half = ((2 ^ ((v "wExp" + v "wMul") / 2) : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    (ResourceProof.halfLo_value_at F c ww _ (width_value F c v hv))

/-- The caller's phase law supplies every packed phase-table block. -/
theorem phase_of_top (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hB : ∀ a, c.lookupArr "Tbar" a = (tb a : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    ∀ b, b < 2 * v "numMults" * v "numWinMul" → ∀ i, i < v "W" →
      ∀ lo, lo < 2 ^ ((v "wExp" + v "wMul") / 2) →
        tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
          i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) =
        phaseWordN ((v "wExp" + v "wMul") / 2)
          ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
          (fun a => bitN (T (b * v "tSize" + a)) i) lo := by
  have hp := phase_field (F + 5) c htop
  intro b hb i hi lo hlo
  let cv := Function.update (Function.update (Function.update v "b" b) "i" i) "lo" lo
  let cc := ((c.withVar "b" (b : ℂ)).withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)
  have hc : ∀ name, cc.lookupVar name = (cv name : ℂ) := by
    exact lookup_update (lookup_update (lookup_update hv "b" b) "i" i) "lo" lo
  have hci : ∀ name, ((c.withVar "b" (b : ℂ)).withVar "i" (i : ℂ)).lookupVar name =
      (Function.update (Function.update v "b" b) "i" i name : ℂ) := by
    exact lookup_update (lookup_update hv "b" b) "i" i
  have he := hp b (by
    simpa only [evalF_mul_any, evalF_lit_any, evalF_var_any, hv,
      ← Nat.cast_mul, toN_natCast] using! hb) i (by
    simpa only [evalF_var_any, CtxCongr.lookupVar_withVar, String.reduceEq,
      ↓reduceIte, hv, toN_natCast] using! hi) lo (by
    rw [half_value (F + 4) _ _ hci, toN_natCast]
    simpa using! hlo)
  have hh := half_value (F + 4) cc cv hc
  have hw (f : Nat) := width_value f cc cv hc
  have vv (f : Nat) (name : String) := valN_var cxDefs f cc name (cv name) (hc name)
  have ho (f : Nat) : SExpr.evalF cxDefs f cc offset = ((b * v "tSize" : Nat) : ℂ) := by
    simpa [cv] using! evalF_mul_nat cxDefs f cc (.var "b") (.var "tSize") _ _ (vv f "b") (vv f "tSize")
  have hidx : SExpr.evalF cxDefs (F + 5) cc phaseIndex =
      (((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
        i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo : Nat) : ℂ) := by
    simpa [cv] using! evalF_add_nat cxDefs (F + 5) cc _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (ho _) (evalF_mul_nat _ _ _ _ _ _ _ (vv _ "W") hh))
        (evalF_mul_nat _ _ _ _ _ _ _ (vv _ "i") hh)) (vv _ "lo")
  have hr : SExpr.evalF cxDefs (F + 5) cc (.idx "Tbar" phaseIndex) =
      (tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
        i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) : ℂ) := by
    rw [evalF_idx_any, hidx, toN_natCast]
    exact hB _
  have hwrd := phase_word_value (F + 1) cc ww offset (.var "i") (.var "lo")
    (v "wExp" + v "wMul") (b * v "tSize") i lo T
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [ww, offset, SExpr.appsOf])
    (by simpa [cv] using! hw (F + 4)) (ho _) (by simpa [cv] using! vv (F + 4) "i")
    (by simpa [cv] using! vv (F + 4) "lo") (fun a => hT a)
  exact eq_of_holds _ _ _ _ _ _ _ hr hwrd he

#verify_clean phase_word_value
#verify_clean phase_of_top

/-- The caller bounds the exact truth-table addresses used by every nested loop. -/
theorem truth_of_top (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    ∀ m, m < v "numMults" → ∀ p, p < 2 → ∀ k, k < v "numWinMul" →
      ∀ a, a < 2 ^ (v "wExp" + v "wMul") →
        T (((2 * m + p) * v "numWinMul" + k) * v "tSize" + a) < 2 ^ v "W" := by
  have hb : SProp'.holds cxDefs (F + 5) c
      (.allLt "a" (.mul (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul")) (.var "tSize"))
        (.cmp .lt (.idx "T" (.var "a")) (.pow (.lit 2) (.var "W")))) := by
    unfold cxTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have hs : SProp'.holds cxDefs (F + 5) c
      (.cmp .eq (.var "tSize") (.pow (.lit 2) ww)) := by
    unfold cxTopReq at htop
    simp only [ww, SProp'.holds] at htop ⊢
    tauto
  have hts := eq_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "tSize"))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (width_value (F + 5) c v hv)) hs
  intro m hm p hp k hk a ha
  have hblock := FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires.block_index_lt
    (v "numMults") (v "numWinMul") m p k hm hp hk
  let j := ((2 * m + p) * v "numWinMul" + k) * v "tSize" + a
  have hj : j < 2 * v "numMults" * v "numWinMul" * v "tSize" := by
    have hmul := Nat.mul_le_mul_right (v "tSize") (Nat.succ_le_of_lt hblock)
    dsimp [j]
    nlinarith
  have he := hb j (by
    simpa only [evalF_mul_any, evalF_var_any, evalF_lit_any, hv,
      ← Nat.cast_mul, toN_natCast] using! hj)
  apply lt_of_holds _ _ _ _ _ _ _ ?_ ?_ he
  · rw [evalF_idx_any, evalF_var_any, lookupVar_withVar_shadows, toN_natCast]
    exact hT j
  · exact valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (by
      simpa [Ctx.withVar, Ctx.lookupVar] using! hv "W"))

#verify_clean truth_of_top

private def block : SExpr := .add
  (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass")) (.var "numWinMul")) (.var "k")
private def loopOffset : SExpr := .mul block (.var "tSize")
private def loopIndex : SExpr :=
  .add (.add (.mul loopOffset (.mul (.var "W") half)) (.mul (.var "i") half)) (.var "lo")
private def truthClause : SProp' :=
  .allLt "m" (.var "numMults") (.allLt "pass" (.lit 2) (.allLt "k" (.var "numWinMul")
    (.allLt "a" (.pow (.lit 2) ww)
      (.and (.cmp .le (.lit 0) (.idx "T" (.add loopOffset (.var "a"))))
        (.cmp .lt (.idx "T" (.add loopOffset (.var "a"))) (.pow (.lit 2) (.var "W")))))))
private def phaseClause : SProp' :=
  .allLt "m" (.var "numMults") (.allLt "pass" (.lit 2) (.allLt "k" (.var "numWinMul")
    (.allLt "i" (.var "W") (.allLt "lo" half
      (.cmp .eq (.idx "Tbar" loopIndex)
        (.app "gePhaseWord" [ww, loopOffset, .var "i", .var "lo"]))))))

theorem table_guard_pin : HoareModExpScalars.tableGuard = .and truthClause phaseClause := rfl

/-- Decode both source table clauses without strengthening their quantifier domains. -/
theorem table_guard_iff_values (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hB : ∀ a, c.lookupArr "Tbar" a = (tb a : ℂ)) :
    SProp'.holds cxDefs (F + 5) c HoareModExpScalars.tableGuard ↔
    (∀ m, m < v "numMults" → ∀ p, p < 2 → ∀ k, k < v "numWinMul" →
      ∀ a, a < 2 ^ (v "wExp" + v "wMul") →
        T (((2 * m + p) * v "numWinMul" + k) * v "tSize" + a) < 2 ^ v "W") ∧
    (∀ m, m < v "numMults" → ∀ p, p < 2 → ∀ k, k < v "numWinMul" →
      ∀ i, i < v "W" → ∀ lo, lo < 2 ^ ((v "wExp" + v "wMul") / 2) →
        tb ((((2 * m + p) * v "numWinMul" + k) * v "tSize") *
            (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
          i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) =
        phaseWordN ((v "wExp" + v "wMul") / 2)
          ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
          (fun a ↦ bitN (T (((2 * m + p) * v "numWinMul" + k) * v "tSize" + a)) i) lo) := by
  rw [table_guard_pin]
  change (SProp'.holds cxDefs (F + 5) c truthClause ∧
    SProp'.holds cxDefs (F + 5) c phaseClause) ↔ _
  apply and_congr
  · simp only [truthClause, SProp'.holds, CmpOp.rel, ww, loopOffset, block,
      evalF_add_any, evalF_mul_any, evalF_idx_any, evalF_pow_any,
      evalF_var_any, evalF_lit_any, CtxCongr.lookupVar_withVar, String.reduceEq,
      ↓reduceIte, hv, ← Nat.cast_add, ← Nat.cast_mul, toN_natCast,
      lookupArr_withVar, hT, toI_natCast, zpow_natCast, ← Nat.cast_pow]
    norm_cast
    simp
  · simp only [phaseClause, SProp'.holds, evalF_var_any, evalF_lit_any,
      CtxCongr.lookupVar_withVar, String.reduceEq, ↓reduceIte, hv, toN_natCast]
    apply forall_congr'; intro m
    apply forall_congr'; intro hm
    apply forall_congr'; intro p
    apply forall_congr'; intro hp
    apply forall_congr'; intro k
    apply forall_congr'; intro hk
    apply forall_congr'; intro i
    apply forall_congr'; intro hi
    have hci : ∀ name,
        ((((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "i" (i : ℂ)).lookupVar name =
        (Function.update (Function.update (Function.update (Function.update v "m" m) "pass" p) "k" k) "i" i name : ℂ) := by
      exact lookup_update (lookup_update (lookup_update (lookup_update hv "m" m) "pass" p) "k" k) "i" i
    rw [half_value (F + 4) _ _ hci, toN_natCast]
    simp only [Function.update_apply, String.reduceEq, ↓reduceIte]
    apply forall_congr'; intro lo
    apply forall_congr'; intro hlo
    let cc := ((((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar
      "i" (i : ℂ)).withVar "lo" (lo : ℂ)
    let cv := Function.update (Function.update (Function.update (Function.update
      (Function.update v "m" m) "pass" p) "k" k) "i" i) "lo" lo
    have hc : ∀ name, cc.lookupVar name = (cv name : ℂ) := by
      exact lookup_update (lookup_update (lookup_update (lookup_update
        (lookup_update hv "m" m) "pass" p) "k" k) "i" i) "lo" lo
    let b := (2 * m + p) * v "numWinMul" + k
    have hh := half_value (F + 4) cc cv hc
    have hw (f : Nat) := width_value f cc cv hc
    have vv (f : Nat) (name : String) := valN_var cxDefs f cc name (cv name) (hc name)
    have ho (f : Nat) : SExpr.evalF cxDefs f cc loopOffset = ((b * v "tSize" : Nat) : ℂ) := by
      simp only [loopOffset, block, evalF_mul_any, evalF_add_any, evalF_var_any, evalF_lit_any, hc]
      simp [cv, b, Nat.cast_add, Nat.cast_mul]
    have hidx : SExpr.evalF cxDefs (F + 5) cc loopIndex =
        (((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
          i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo : Nat) : ℂ) := by
      simpa [cv] using! evalF_add_nat cxDefs (F + 5) cc _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (ho _) (evalF_mul_nat _ _ _ _ _ _ _ (vv _ "W") hh))
          (evalF_mul_nat _ _ _ _ _ _ _ (vv _ "i") hh)) (vv _ "lo")
    have hr : SExpr.evalF cxDefs (F + 5) cc (.idx "Tbar" loopIndex) =
        (tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
          i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) : ℂ) := by
      rw [evalF_idx_any, hidx, toN_natCast]
      exact hB _
    have hwrd := phase_word_value (F + 1) cc ww loopOffset (.var "i") (.var "lo")
      (v "wExp" + v "wMul") (b * v "tSize") i lo T
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> simp [ww, loopOffset, block, SExpr.appsOf])
      (by simpa [cv] using! hw (F + 4)) (ho _) (by simpa [cv] using! vv (F + 4) "i")
      (by simpa [cv] using! vv (F + 4) "lo") (fun a => hT a)
    exact ⟨eq_of_holds _ _ _ _ _ _ _ hr hwrd,
      holds_eq _ _ _ _ _ _ _ hr hwrd⟩

/-- Encode the decoded array laws back into the actual callee requirement. -/
theorem table_guard_of_values (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hB : ∀ a, c.lookupArr "Tbar" a = (tb a : ℂ))
    (htruth : ∀ m, m < v "numMults" → ∀ p, p < 2 → ∀ k, k < v "numWinMul" →
      ∀ a, a < 2 ^ (v "wExp" + v "wMul") →
        T (((2 * m + p) * v "numWinMul" + k) * v "tSize" + a) < 2 ^ v "W")
    (hphase : ∀ b, b < 2 * v "numMults" * v "numWinMul" → ∀ i, i < v "W" →
      ∀ lo, lo < 2 ^ ((v "wExp" + v "wMul") / 2) →
        tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
          i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) =
        phaseWordN ((v "wExp" + v "wMul") / 2)
          ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
          (fun a => bitN (T (b * v "tSize" + a)) i) lo) :
    SProp'.holds cxDefs (F + 5) c HoareModExpScalars.tableGuard := by
  apply (table_guard_iff_values F c v T tb hv hT hB).mpr
  refine ⟨htruth, ?_⟩
  intro m hm p hp k hk i hi lo hlo
  exact hphase _
    (FormalRV.Audit.GidneyEkera2021.HoareArithmeticRequires.block_index_lt
      _ _ m p k hm hp hk) i hi lo hlo

#verify_clean table_guard_iff_values

/-- Full admission follows from the actual caller row, including its two array laws.
The remaining array hypotheses identify source inputs; they assert no table correctness. -/
theorem modexp_pre_of_top (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hB : ∀ a, c.lookupArr "Tbar" a = (tb a : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    FrameInEnsures.cxModExpReq.pre cxDefs (F + 5) (modCtx c v) := by
  apply HoareModExpScalars.pre_of_top_tables F c v hv htop
  show ∀ α : Nat → ℂ, _
  intro α
  apply table_guard_of_values F { modCtx c v with amps := ("α", α) :: (modCtx c v).amps }
    (modValues v) T tb (modCtx_values c v hv) hT hB
  · simpa only [modValues, String.reduceEq, ↓reduceIte] using! truth_of_top F c v T hv hT htop
  · simpa only [modValues, String.reduceEq, ↓reduceIte] using! phase_of_top F c v T tb hv hT hB htop

#verify_clean table_guard_pin
#verify_clean table_guard_of_values
#verify_clean modexp_pre_of_top
end FormalRV.Audit.CainXu2026.HoareModExpTables
