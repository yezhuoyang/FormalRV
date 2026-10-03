import FormalRV.Audit.Gidney2025.Semantic.Bindings.HoareAdmissionDefinitions
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeRecordWidth
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareMaskAdmission
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopCompatibility
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareReductionAdmission
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAdmission
import FormalRV.QParamSpec.QParamCtxCongr

/-! Caller admission for the coherent gOnePrime row. Every iteration's guard is
derived from the parsed gPrimes guard, with its actual index and record offset. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoarePrimeStepAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.QParamSpec.CtxCongr
open ResourceProof (gDefs gPrimesReq gOnePrimeReq)
open HoareAdmissionDefinitions FormalRV.QParamSpec.QParamSpec.DefCongr
open HoarePrimeRecordWidth HoareMaskAdmission HoarePrimeAdmission
open HoarePrimeLoopCompatibility HoareReductionAdmission HoareDlogAdmission

def recordWidth (v : String → Nat) : Nat := (widthInt v).toNat

def scratchWidth (v : String → Nat) : Nat := (v "W3a" - 2) * v "W3b" + 2

/-- Distinct iterations own disjoint persistent-record intervals. -/
theorem scratch_intervals_disjoint (v : String → Nat) (i j : Nat) (hij : i < j) :
    v "recBase" + i * scratchWidth v + scratchWidth v ≤
      v "recBase" + j * scratchWidth v := by
  have h := Nat.mul_le_mul_right (scratchWidth v) (Nat.succ_le_of_lt hij)
  rw [Nat.succ_mul] at h
  omega

def stepCtx (c : Ctx) (v : String → Nat) (i : Nat) : Ctx :=
  (c.withVar "i" (i : ℂ)).withVar "cb" ((v "cb" + i * recordWidth v : Nat) : ℂ)

def stepValues (v : String → Nat) (i : Nat) : String → Nat := fun name ↦
  if name = "i" then i else if name = "cb" then v "cb" + i * recordWidth v else v name

theorem step_values (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) :
    ∀ name, (stepCtx c v i).lookupVar name = (stepValues v i name : ℂ) := by
  intro name
  by_cases hi : name = "i"
  · subst name; simp [stepCtx, stepValues, lookupVar_withVar]
  by_cases hc : name = "cb"
  · subst name; simp [stepCtx, stepValues, lookupVar_withVar]
  simp [stepCtx, stepValues, lookupVar_withVar, hi, hc, Ne.symm hi, Ne.symm hc, hv]

theorem step_width (v : String → Nat) (i : Nat) :
    widthInt (stepValues v i) = widthInt v := by simp [widthInt, stepValues]

private def scalarGuard : SProp' → SProp'
  | .and a b => .and (scalarGuard a) (scalarGuard b)
  | .cmp .lt (.mul (.var "W4") _) (.var "trunc") => .tt
  | .cmp .le (.lit 1) (.app "Mtrunc" _) => .tt
  | .cmp op a b =>
    if (a.varsOf ++ b.varsOf).contains "cb" || (a.varsOf ++ b.varsOf).contains "i"
    then .tt else .cmp op a b
  | _ => .tt

private theorem scalar_guard_of_primes (F : Nat) (c : Ctx)
    (hreq : SProp'.holds gDefs F c gPrimesReq.requires) :
    SProp'.holds gDefs F c (scalarGuard gOnePrimeReq.requires) := by
  unfold gPrimesReq at hreq
  simp [scalarGuard, gOnePrimeReq, SExpr.varsOf, SProp'.holds] at hreq ⊢
  tauto

private theorem scalar_shift (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat) :
    SProp'.holds gDefs F (stepCtx c v i) (scalarGuard gOnePrimeReq.requires) ↔
      SProp'.holds gDefs F c (scalarGuard gOnePrimeReq.requires) := by
  simp [scalarGuard, gOnePrimeReq, SExpr.varsOf, SProp'.holds, SExpr.evalF,
    stepCtx, Ctx.withVar, Ctx.lookupVar]

private def dropIndex : SProp' → SProp'
  | .allLt "i" (.var "P") body => body
  | _ => .tt

private def stepLaws : SProp' := .and primeFields
  (.and (.cmp .eq (.app "powMod" [.app "gpAt" [.var "i"],
    .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) (.lit 1))
    (.and (dropIndex reductionWidthClause)
      (.and (dropIndex compatibilityClause) (dropIndex boundClause))))

private theorem laws_of_primes (F : Nat) (c : Ctx) (p i : Nat)
    (hp : c.lookupVar "P" = (p : ℂ)) (hi : i < p)
    (hreq : SProp'.holds gDefs F c gPrimesReq.requires) :
    SProp'.holds gDefs F (c.withVar "i" (i : ℂ)) stepLaws := by
  have hlaws : SProp'.holds gDefs F c (.allLt "i" (.var "P") stepLaws) := by
    unfold gPrimesReq at hreq
    simp only [stepLaws, dropIndex, primeFields, reductionWidthClause,
      compatibilityClause, compatibilityBody, boundClause, SProp'.holds, forall_and] at hreq ⊢
    tauto
  exact hlaws i (by simpa only [evalF_var_any, hp, toN_natCast] using hi)

private theorem laws_shift (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (h : SProp'.holds gDefs F (c.withVar "i" (i : ℂ)) stepLaws) :
    SProp'.holds gDefs F (stepCtx c v i) stepLaws := by
  apply (holds_cb F stepLaws
    (by simp [stepLaws, dropIndex, primeFields, reductionWidthClause,
      compatibilityClause, compatibilityBody, boundClause, SProp'.appsOf, SExpr.appsOf, names])
    (by simp [FreshOff, stepLaws, dropIndex, primeFields, reductionWidthClause,
      compatibilityClause, compatibilityBody, boundClause, SProp'.varsOf, SExpr.varsOf])
    (c.withVar "i" (i : ℂ)) (stepCtx c v i) ?_).mp h
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro name hn
  have hc : name ≠ "cb" := by simpa only [List.mem_singleton] using hn
  simp [stepCtx, lookupVar_withVar, Ne.symm hc]

/-- leaves of the `∧` spine of a parsed proposition -/
private def leaves : SProp' → List SProp'
  | .and l r => leaves l ++ leaves r
  | p => [p]

private theorem holds_leaves (de : DefEnv) (F : Nat) (c : Ctx) (p : SProp') :
    ∀ q ∈ leaves p, SProp'.holds de F c p → SProp'.holds de F c q := by
  induction p
  case and l r ihl ihr =>
    intro q hq h
    simp only [leaves, List.mem_append] at hq
    exact hq.elim (fun hq ↦ ihl q hq h.1) (fun hq ↦ ihr q hq h.2)
  all_goals
    intro q hq h
    simp only [leaves, List.mem_singleton] at hq
    subst hq
    exact h

/-- the parent guard's per-prime table laws (conjunct 45, `∀ i < P . …`; 2026-09-30; the
`1 ≤ Mtrunc(modN, shT)` conjunct appended 2026-10-01 is the 47th) -/
private def tableClause : SProp' := (leaves gPrimesReq.requires).getD 45 .tt

/-- the table laws at the iteration's index -/
private theorem table_at (F : Nat) (c : Ctx) (p i : Nat)
    (hp : c.lookupVar "P" = (p : ℂ)) (hi : i < p)
    (hreq : SProp'.holds gDefs F c gPrimesReq.requires) :
    SProp'.holds gDefs F (c.withVar "i" (i : ℂ)) (dropIndex tableClause) := by
  have hmem : tableClause ∈ leaves gPrimesReq.requires := by
    have hl : (leaves gPrimesReq.requires).length = 47 := rfl
    unfold tableClause
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have h := holds_leaves gDefs F c _ _ hmem hreq
  have hshape : tableClause = .allLt "i" (.var "P") (dropIndex tableClause) := rfl
  rw [hshape] at h
  exact h i (by simpa only [evalF_var_any, hp, toN_natCast] using hi)

/-- …at the iteration's record offset -/
private theorem table_shift (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (h : SProp'.holds gDefs F (c.withVar "i" (i : ℂ)) (dropIndex tableClause)) :
    SProp'.holds gDefs F (stepCtx c v i) (dropIndex tableClause) := by
  apply (holds_cb F (dropIndex tableClause)
    (by simp [tableClause, leaves, gPrimesReq, dropIndex, SProp'.appsOf, SExpr.appsOf, names])
    (by simp [FreshOff, tableClause, leaves, gPrimesReq, dropIndex, SProp'.varsOf,
      SExpr.varsOf])
    (c.withVar "i" (i : ℂ)) (stepCtx c v i) ?_).mp h
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro name hn
  have hc : name ≠ "cb" := by simpa only [List.mem_singleton] using hn
  simp [stepCtx, lookupVar_withVar, Ne.symm hc]

/-- The parent mask budget leaves a strict reserve for the next prime's windows
(`1 ≤ Mtrunc(modN, shT)` is the parent row's own conjunct, `mtrunc_pos_of_primes`). -/
theorem accumulator_reserve_of_primes (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) :
    2 ^ v "maskBits" + v "P" * v "W4" * (v "modN" / 2 ^ v "shT" - 1) ≤ v "trunc" ∧
      v "W4" * (v "modN" / 2 ^ v "shT" - 1) < v "trunc" := by
  have hm : SProp'.holds gDefs (F + 1) c maskLimit := by
    unfold gPrimesReq at hreq
    simp only [maskLimit, contributionLimit, modulusTrunc, SProp'.holds] at hreq ⊢
    tauto
  have hp : SProp'.holds gDefs (F + 1) c (.cmp .lt (.lit 0) (.var "P")) := by
    unfold gPrimesReq at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  have hM := mtrunc_pos_of_primes F c v hv hreq
  have vv (name : String) := valN_var gDefs (F + 1) c name (v name) (hv name)
  have vmask := valN_pow gDefs (F + 1) c (.lit 2) (.var "maskBits")
    2 (v "maskBits") (valN_lit _ _ _ _) (vv "maskBits")
  have va : SExpr.evalF gDefs (F + 1) c contributionLimit =
      ((v "P" * v "W4" * (v "modN" / 2 ^ v "shT" - 1) : Nat) : ℂ) :=
    valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (vv "P") (vv "W4"))
      (valN_sub _ _ _ _ _ _ 1 (truncated_modulus_value F c _ _ (hv "modN") (hv "shT"))
        (valN_lit _ _ _ _) hM)
  have hb := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ vmask va) (vv "trunc") hm
  have hpos := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vv "P") hp
  have hmul := Nat.mul_le_mul_right (v "W4" * (v "modN" / 2 ^ v "shT" - 1))
    (show 1 ≤ v "P" by omega)
  have hz : 0 < 2 ^ v "maskBits" := Nat.two_pow_pos _
  constructor
  · exact hb
  · nlinarith

private theorem scalar_bounds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs F c gPrimesReq.requires) :
    2 ≤ v "D" ∧ v "cl" ≤ v "D" ∧ 2 ≤ v "W3a" := by
  have h : SProp'.holds gDefs F c
      (.and (.cmp .le (.lit 2) (.var "D"))
        (.and (.cmp .le (.var "cl") (.var "D")) (.cmp .le (.lit 2) (.var "W3a")))) := by
    unfold gPrimesReq at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  simpa only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, hv,
    toI_natCast, Int.ofNat_le] using h

private theorem width_value (F : Nat) (c : Ctx) (v : String → Nat) (N : SExpr) (n : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hn : SExpr.evalF gDefs F c N = (n : ℂ)) (hw : 0 ≤ widthInt v) :
    SExpr.evalF gDefs (F + 1) c (.app "cWidthPrimes" [N]) =
      ((n * recordWidth v : Nat) : ℂ) := by
  have he : (recordWidth v : Int) = widthInt v := Int.toNat_of_nonneg hw
  rw [width_app_value F c v N n hv hn, ← he]
  push_cast
  rfl

def originalRecordBase : SExpr :=
  .sub (.var "cb") (.mul (.var "i") (.app "cWidthPrimes" [.lit 1]))

/-- Reconstruct the original caller record base from the current parsed step arguments. -/
theorem original_record_base_value (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    SExpr.evalF gDefs (F + 1) (stepCtx c v i) originalRecordBase = (v "cb" : ℂ) := by
  have hc := step_values c v i hv
  have hw := widthInt_nonneg v hD hcl ha
  have h1 := width_value F (stepCtx c v i) (stepValues v i) (.lit 1) 1 hc
    (valN_lit _ _ _ _) (by rwa [step_width])
  have hrw : recordWidth (stepValues v i) = recordWidth v := by
    unfold recordWidth; rw [step_width]
  simp only [Nat.one_mul, hrw] at h1
  have vcb : SExpr.evalF gDefs (F + 1) (stepCtx c v i) (.var "cb") =
      ((v "cb" + i * recordWidth v : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [stepValues] using hc "cb")
  have vidx : SExpr.evalF gDefs (F + 1) (stepCtx c v i) (.var "i") = (i : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [stepValues] using hc "i")
  simpa only [Nat.add_sub_cancel_right] using
    valN_sub gDefs (F + 1) (stepCtx c v i) (.var "cb")
      (.mul (.var "i") (.app "cWidthPrimes" [.lit 1]))
      (v "cb" + i * recordWidth v) (i * recordWidth v) vcb
      (valN_mul _ _ _ _ _ _ _ vidx h1) (by omega)

def remainingRecordEnd : SExpr :=
  .add (.var "cb") (.app "cWidthPrimes" [.sub (.var "P") (.var "i")])

/-- The remaining fresh-record interval ends at the original caller allocation end. -/
theorem remaining_record_end_value (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i ≤ v "P")
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    SExpr.evalF gDefs (F + 1) (stepCtx c v i) remainingRecordEnd =
      ((v "cb" + v "P" * recordWidth v : Nat) : ℂ) := by
  have hc := step_values c v i hv
  have hw := widthInt_nonneg v hD hcl ha
  have vp (f : Nat) : SExpr.evalF gDefs f (stepCtx c v i) (.var "P") = (v "P" : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [stepValues] using hc "P")
  have vi (f : Nat) : SExpr.evalF gDefs f (stepCtx c v i) (.var "i") = (i : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [stepValues] using hc "i")
  have hn := width_value F (stepCtx c v i) (stepValues v i)
    (.sub (.var "P") (.var "i")) (v "P" - i) hc
    (valN_sub _ _ _ _ _ _ _ (vp F) (vi F) hi) (by rwa [step_width])
  have hrw : recordWidth (stepValues v i) = recordWidth v := by
    unfold recordWidth; rw [step_width]
  rw [hrw] at hn
  have vcb : SExpr.evalF gDefs (F + 1) (stepCtx c v i) (.var "cb") =
      ((v "cb" + i * recordWidth v : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [stepValues] using hc "cb")
  have hsum : i + (v "P" - i) = v "P" := by omega
  have ht : v "cb" + i * recordWidth v + (v "P" - i) * recordWidth v =
      v "cb" + v "P" * recordWidth v := by
    rw [Nat.add_assoc, ← Nat.add_mul, hsum]
  simpa only [ht] using valN_add gDefs (F + 1) (stepCtx c v i) (.var "cb")
    (.app "cWidthPrimes" [.sub (.var "P") (.var "i")]) _ _ vcb hn

private def recordGuard : SProp' := .and (.cmp .le (.var "top") (.var "cb"))
  (.and (.cmp .le (.add (.var "cb") (.app "cWidthPrimes" [.lit 1])) (.var "recBase"))
    (.and (.cmp .le (.var "top") originalRecordBase)
      (.cmp .le remainingRecordEnd (.var "recBase"))))

/-- The per-iteration record interval fits the parent allocation, including zero-width cases. -/
theorem record_guard_of_primes (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hreq : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) :
    SProp'.holds gDefs (F + 1) (stepCtx c v i) recordGuard := by
  obtain ⟨hD, hcl, ha⟩ := scalar_bounds (F + 1) c v hv hreq
  have hw := widthInt_nonneg v hD hcl ha
  have hn := width_value F c v (.var "P") (v "P") hv (valN_var _ _ _ _ _ (hv "P")) hw
  have hr : SProp'.holds gDefs (F + 1) c
      (.and (.cmp .le (.var "top") (.var "cb"))
        (.cmp .le (.add (.var "cb") (.app "cWidthPrimes" [.var "P"]))
          (.var "recBase"))) := by
    unfold gPrimesReq at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  have vv (name : String) := valN_var gDefs (F + 1) c name (v name) (hv name)
  have htop := le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") hr.1
  have hfit := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (vv "cb") hn) (vv "recBase") hr.2
  have hc := step_values c v i hv
  have h1 := width_value F (stepCtx c v i) (stepValues v i) (.lit 1) 1 hc
    (valN_lit _ _ _ _) (by rwa [step_width])
  have hrw : recordWidth (stepValues v i) = recordWidth v := by
    unfold recordWidth; rw [step_width]
  simp only [Nat.one_mul, hrw] at h1
  have vc (name : String) := valN_var gDefs (F + 1) (stepCtx c v i) name
    (stepValues v i name) (hc name)
  have vi : v "cb" + i * recordWidth v + recordWidth v ≤ v "recBase" := by
    have hle := Nat.mul_le_mul_right (recordWidth v) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hle
    omega
  constructor
  · exact holds_le _ _ _ _ _ _ _ (vc "top") (vc "cb") (by
      simp only [stepValues, String.reduceEq, ↓reduceIte]
      omega)
  · constructor
    · exact holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vc "cb") h1)
        (vc "recBase") (by simpa only [stepValues, String.reduceEq, ↓reduceIte] using vi)
    · constructor
      · exact holds_le _ _ _ _ _ _ _ (vc "top")
          (original_record_base_value F c v i hv hD hcl ha) (by simpa [stepValues] using htop)
      · exact holds_le _ _ _ _ _ _ _
          (remaining_record_end_value F c v i hv (Nat.le_of_lt hi) hD hcl ha)
          (vc "recBase") (by simpa [stepValues] using hfit)

private def scratchExpr : SExpr :=
  .add (.mul (.sub (.var "W3a") (.lit 2)) (.var "W3b")) (.lit 2)

private def scratchGuard : SProp' := .cmp .le
  (.add (.var "recBase") (.mul (.add (.var "i") (.lit 1)) scratchExpr)) (.var "recTop")

/-- The new persistent interval is inside the parent budget for all P iterations. -/
theorem scratch_guard_of_primes (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hreq : SProp'.holds gDefs F c gPrimesReq.requires) :
    SProp'.holds gDefs F (stepCtx c v i) scratchGuard := by
  have ha := (scalar_bounds F c v hv hreq).2.2
  have vv (name : String) := valN_var gDefs F c name (v name) (hv name)
  have vs : SExpr.evalF gDefs F c scratchExpr = (scratchWidth v : ℂ) :=
    valN_add _ _ _ _ _ _ _
      (valN_mul _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (vv "W3a") (valN_lit _ _ _ _) ha) (vv "W3b"))
      (valN_lit _ _ _ _)
  have hr : SProp'.holds gDefs F c (.cmp .le
      (.add (.var "recBase") (.mul (.var "P") scratchExpr)) (.var "recTop")) := by
    unfold gPrimesReq at hreq
    simp only [scratchExpr, SProp'.holds] at hreq ⊢
    tauto
  have hb := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (vv "recBase") (valN_mul _ _ _ _ _ _ _ (vv "P") vs))
    (vv "recTop") hr
  have hc := step_values c v i hv
  have vc (name : String) := valN_var gDefs F (stepCtx c v i) name
    (stepValues v i name) (hc name)
  have vs' : SExpr.evalF gDefs F (stepCtx c v i) scratchExpr = (scratchWidth v : ℂ) := by
    simpa [scratchExpr, evalF_add_any, evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any,
      stepCtx, Ctx.withVar, Ctx.lookupVar] using vs
  apply holds_le _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (vc "recBase")
      (valN_mul _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _ (vc "i") (valN_lit _ _ _ _)) vs')) (vc "recTop")
  simp only [stepValues, String.reduceEq, ↓reduceIte]
  have hmul := Nat.mul_le_mul_right (scratchWidth v) (Nat.succ_le_of_lt hi)
  exact (Nat.add_le_add_left hmul (v "recBase")).trans hb

/-- Every requires clause of the actual gOnePrime source row follows at its call site. -/
theorem one_prime_requires_of_primes (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hreq : SProp'.holds gDefs (F + 1) c gPrimesReq.requires) :
    SProp'.holds gDefs (F + 1) (stepCtx c v i) gOnePrimeReq.requires := by
  have hs := (scalar_shift (F + 1) c v i).mpr (scalar_guard_of_primes (F + 1) c hreq)
  have hl := laws_shift (F + 1) c v i
    (laws_of_primes (F + 1) c (v "P") i (hv "P") hi hreq)
  have hr := record_guard_of_primes F c v i hv hi hreq
  have hpersistent := scratch_guard_of_primes (F + 1) c v i hv hi hreq
  have ht := table_shift (F + 1) c v i (table_at (F + 1) c (v "P") i (hv "P") hi hreq)
  simp only [tableClause, leaves, gPrimesReq, dropIndex, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero] at ht
  have hc := step_values c v i hv
  have vv (name : String) := valN_var gDefs (F + 1) (stepCtx c v i) name
    (stepValues v i name) (hc name)
  have hi' : SProp'.holds gDefs (F + 1) (stepCtx c v i)
      (.cmp .lt (.var "i") (.var "P")) :=
    holds_lt _ _ _ _ _ _ _ (vv "i") (vv "P") (by simpa [stepValues] using hi)
  have hcN : (stepCtx c v i).lookupVar "modN" = (v "modN" : ℂ) := by
    simpa [stepValues] using hc "modN"
  have hcT : (stepCtx c v i).lookupVar "shT" = (v "shT" : ℂ) := by
    simpa [stepValues] using hc "shT"
  have vM := truncated_modulus_value F (stepCtx c v i) _ _ hcN hcT
  have ha' : SProp'.holds gDefs (F + 1) (stepCtx c v i)
      (.cmp .lt (.mul (.var "W4") (.sub modulusTrunc (.lit 1))) (.var "trunc")) := by
    rcases Nat.eq_zero_or_pos (v "modN" / 2 ^ v "shT") with h0 | hM
    · have hw4 : SProp'.holds gDefs (F + 1) c (.cmp .le (.add (.var "ell") (.lit 1))
          (.mul (.var "W4") (.var "w4"))) := by
        unfold gPrimesReq at hreq
        simp only [SProp'.holds] at hreq ⊢
        tauto
      have hW4 := le_of_holds _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "ell")) (valN_lit _ _ _ _))
        (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W4")) (valN_var _ _ _ _ _ (hv "w4"))) hw4
      have hW4pos : 0 < v "W4" := by
        rcases Nat.eq_zero_or_pos (v "W4") with h | h
        · simp [h] at hW4
        · exact h
      simp only [SProp'.holds, CmpOp.rel, evalF_mul_any, evalF_sub_any, vM, h0,
        evalF_var_any, hc "W4", hc "trunc", evalF_lit_any]
      simp [stepValues, toI, Int.floor_neg] <;> omega
    · exact holds_lt _ _ _ _ _ _ _
        (valN_mul _ _ _ _ _ _ _ (vv "W4")
          (valN_sub _ _ _ _ _ _ 1 vM (valN_lit _ _ _ _) hM))
        (vv "trunc") (by simpa [stepValues] using (accumulator_reserve_of_primes F c v hv hreq).2)
  have hmt : SProp'.holds gDefs (F + 1) (stepCtx c v i) mtruncPos :=
    holds_le _ _ _ _ _ 1 _ (valN_lit _ _ _ _) vM (mtrunc_pos_of_primes F c v hv hreq)
  simp [scalarGuard, gOnePrimeReq, SExpr.varsOf, stepLaws, dropIndex, primeFields,
    reductionWidthClause, compatibilityClause, compatibilityBody, boundClause,
    recordGuard, originalRecordBase, remainingRecordEnd, scratchGuard, scratchExpr,
    modulusTrunc, mtruncPos, SProp'.holds]
    at hs hl hr hpersistent hi' ha' ht hmt ⊢
  tauto

/-- Universal amplitudes stay universal: admission requires the parent's actual precondition. -/
theorem one_prime_pre_of_primes (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hi : i < v "P")
    (hreq : gPrimesReq.pre gDefs (F + 1) c) :
    gOnePrimeReq.pre gDefs (F + 1) (stepCtx c v i) := by
  change ∀ a : Nat → ℂ, SProp'.holds gDefs (F + 1)
    { stepCtx c v i with amps := ("α", a) :: c.amps } gOnePrimeReq.requires
  intro a
  exact one_prime_requires_of_primes F { c with amps := ("α", a) :: c.amps } v i hv hi (hreq a)

#verify_clean accumulator_reserve_of_primes
#verify_clean scratch_intervals_disjoint
#verify_clean scratch_guard_of_primes
#verify_clean record_guard_of_primes
#verify_clean original_record_base_value
#verify_clean remaining_record_end_value
#verify_clean one_prime_requires_of_primes
#verify_clean one_prime_pre_of_primes
end FormalRV.Audit.Gidney2025.HoarePrimeStepAdmission
