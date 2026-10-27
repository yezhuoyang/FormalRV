import FormalRV.Audit.Gidney2025.Semantic.Bindings.HoareAdmissionDefinitions
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAdmission
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopCompatibility
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareReductionAdmission
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareRecordAdmission
import FormalRV.QParamSpec.QParam.QParamCtxCongr

/-!
# Gidney 2025 `gApproxModexp` call admission from the top guard

This module derives the admission of the actual `gApproxModexp` call from the top `.prog` guard. The record
slot is rebased once (`guard_rebase`); the scalar comparisons are projected from the parsed guard
(`scalarGuard`, `extra_scalars`, `scalar_guard_of_top`), and the two table-law conjuncts (`tabPrimes`,
`tabTop`) are read off its leaves (`leaves`, `holds_leaves`, `tab_mem`). `approx_requires_of_top` gives the
complete `requires` of the call at physical record start `top`, assuming no callee arithmetic law or
output-state fact, and `approx_pre_of_top` adds the row's universal amplitude binder required by the shared
`SemanticAt` interface.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareArithmeticAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.QParamSpec.CtxCongr
open ResourceProof (gDefs gTopReq gApproxReq)
open HoareAdmissionDefinitions FormalRV.QParamSpec.QParamSpec.DefCongr
open HoarePrimeAdmission HoarePrimeArithmetic HoarePrimeLoopCompatibility
open HoareDlogAdmission HoareReductionAdmission HoareRecordAdmission

def admissionFuel (F : Nat) (v : String → Nat) : Nat :=
  F + 2 * (v "P" + 1) + v "W1" + v "w1" +
    2 * (v "W3a" - 2) + v "W3b" + 2 * (v "D" - v "cl") + 30

/-- Project ordinary scalar comparisons from the parsed guard. Quantified laws
and record-slot comparisons are discharged separately below. -/
private def scalarGuard : SProp' → SProp'
  | .and a b => .and (scalarGuard a) (scalarGuard b)
  | .cmp op a b => if (a.varsOf ++ b.varsOf).contains "cb" then .tt else .cmp op a b
  | _ => .tt

private theorem extra_scalars (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) :
    SProp'.holds gDefs F c (.and (.cmp .lt (.lit 0) (.var "W1"))
      (.and (.cmp .le (.lit 2) (.var "D"))
        (.and (.cmp .le (.var "mx") (.var "m")) (.cmp .lt (.lit 0) (.var "w3"))))) := by
  have hn : SProp'.holds gDefs F c
      (.and (.cmp .le (.lit 2) (.var "cl"))
      (.and (.cmp .le (.var "cl") (.var "D"))
      (.and (.cmp .le (.var "m") (.mul (.var "W1") (.var "w1")))
      (.and (.cmp .eq (.add (.var "mx") (.var "my")) (.var "m"))
      (.and (.cmp .le (.lit 1) (.var "mx")) (.cmp .le (.lit 2) (.var "w3"))))))) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
    evalF_mul_any, evalF_add_any, hv, ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hn ⊢
  norm_cast at hn ⊢
  have hW : 0 < v "W1" := by
    by_contra h
    have hz : v "W1" = 0 := by omega
    simp only [hz, Nat.zero_mul] at hn
    omega
  omega

private theorem scalar_guard_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs (F + 1) c gTopReq.requires) :
    SProp'.holds gDefs (F + 1) c (scalarGuard gApproxReq.requires) := by
  have he := extra_scalars (F + 1) c v hv htop
  -- the callee's `Mtrunc(modN, shT) ≤ trunc` from the top row's `trunc = Mtrunc(modN, shT)`
  have hle : SProp'.holds gDefs (F + 1) c HoareMaskAdmission.mtruncLe :=
    holds_le _ _ _ _ _ _ _
      (HoareMaskAdmission.truncated_modulus_value F c _ _ (hv "modN") (hv "shT"))
      (valN_var _ _ _ _ _ (hv "trunc")) (HoareMaskAdmission.trunc_eq_of_top F c v hv htop).ge
  unfold gTopReq at htop
  simp [scalarGuard, gApproxReq, SExpr.varsOf, SProp'.holds, HoareMaskAdmission.mtruncLe,
    HoareMaskAdmission.modulusTrunc] at htop he hle ⊢
  tauto

private theorem guard_rebase (F : Nat) (c : Ctx) (cb : Nat) (q : SProp')
    (happs : ∀ name ∈ SProp'.appsOf q, name ∈ names)
    (hq : FreshOff ["cb"] q.varsOf) (h : SProp'.holds gDefs F c q) :
    SProp'.holds gDefs F (c.withVar "cb" (cb : ℂ)) q := by
  apply (holds_cb F q happs hq c _ ?_).mp h
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro name hn
  have hne : name ≠ "cb" := by simpa only [List.mem_singleton] using hn
  simp [Ctx.withVar, Ctx.lookupVar, Ne.symm hne]

/-- leaves of the `∧` spine of a parsed proposition -/
def leaves : SProp' → List SProp'
  | .and l r => leaves l ++ leaves r
  | p => [p]

/-- every leaf of a holding conjunction holds -/
theorem holds_leaves (de : DefEnv) (F : Nat) (c : Ctx) (p : SProp') :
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

/-- the top guard's two table-law conjuncts (per prime, and the loop-1 table, conjuncts 57/58 of
its 65); the arithmetic row states the same two conjuncts -/
def tabPrimes : SProp' := (leaves gTopReq.requires).getD 57 .tt
def tabTop : SProp' := (leaves gTopReq.requires).getD 58 .tt

theorem tab_mem (k : Nat) (hk : k < 65) : (leaves gTopReq.requires).getD k .tt ∈
    leaves gTopReq.requires := by
  have hl : (leaves gTopReq.requires).length = 65 := rfl
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- The complete requires of the actual arithmetic call, at physical record
start top. No callee arithmetic law or output-state fact is assumed. -/
theorem approx_requires_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables) (hT : T.At c)
    (htop : SProp'.holds gDefs (admissionFuel F v) c gTopReq.requires) :
    SProp'.holds gDefs (admissionFuel F v) (c.withVar "cb" (v "top" : ℂ))
      gApproxReq.requires := by
  let SF := admissionFuel F v
  let cc := c.withVar "cb" (v "top" : ℂ)
  let fcompat := F + 2 * (v "P" + 1) + v "W1" + v "w1" + 10
  let fdlog := F + 2 * (v "W3a" - 2) + v "W3b" + 2 * (v "D" - v "cl") + 20
  let fbase := F + 2 * (v "P" + 1) + v "W1" + v "w1" +
    2 * (v "W3a" - 2) + v "W3b" + 2 * (v "D" - v "cl") + 28
  have hfcompat : compatibilityFuel fcompat (v "D") (v "cl") (v "W3a") (v "W3b") = SF := by
    dsimp [compatibilityFuel, fcompat, SF, admissionFuel]; omega
  have hfdlog : dlogFuel fdlog (v "P") (v "W1") (v "w1") = SF := by
    dsimp [dlogFuel, fdlog, SF, admissionFuel]; omega
  have hfbase : fbase + 2 = SF := rfl
  have hcompat : SProp'.holds gDefs SF c compatibilityClause := by
    rw [← hfcompat]
    exact compatibility_of_top fcompat c v hv (by rwa [hfcompat])
  have hdlog : SProp'.holds gDefs SF c (.and boundClause tailClause) := by
    rw [← hfdlog]
    exact dlog_clauses_of_top fdlog c v hv T hT (by rwa [hfdlog])
  have hprime := prime_clause_of_top gDefs SF c htop
  have hwidth := reduction_width_of_top SF c v hv htop
  have hfermat : SProp'.holds gDefs SF c (.allLt "i" (.var "P")
      (.cmp .eq (.app "powMod" [.app "gpAt" [.var "i"],
        .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) (.lit 1))) := by
    exact prime_fermat_clause_of_top gDefs SF c htop
  have hs := guard_rebase SF c (v "top") _
    (by simp [scalarGuard, gApproxReq, SProp'.appsOf, SExpr.appsOf, SExpr.varsOf, names])
    (by simp [FreshOff, scalarGuard, gApproxReq, SProp'.varsOf, SExpr.varsOf])
    (scalar_guard_of_top (fbase + 1) c v hv htop)
  have hp := guard_rebase SF c (v "top") _
    (by simp [primeClause, primeFields, SProp'.appsOf, SExpr.appsOf, SExpr.varsOf, names])
    (by simp [FreshOff, primeClause, primeFields, SProp'.varsOf, SExpr.varsOf]) hprime
  have hw := guard_rebase SF c (v "top") _
    (by simp [reductionWidthClause, SProp'.appsOf, SExpr.appsOf, SExpr.varsOf, names])
    (by simp [FreshOff, reductionWidthClause, SProp'.varsOf, SExpr.varsOf]) hwidth
  have hc := guard_rebase SF c (v "top") _
    (by simp [compatibilityClause, compatibilityBody, SProp'.appsOf,
      SExpr.appsOf, SExpr.varsOf, names])
    (by simp [FreshOff, compatibilityClause, compatibilityBody,
      SProp'.varsOf, SExpr.varsOf]) hcompat
  have hd := guard_rebase SF c (v "top") _
    (by simp [boundClause, tailClause, SProp'.appsOf, SExpr.appsOf, SExpr.varsOf, names])
    (by simp [FreshOff, boundClause, tailClause, SProp'.varsOf, SExpr.varsOf]) hdlog
  have hf := guard_rebase SF c (v "top") _
    (by simp [SProp'.appsOf, SExpr.appsOf, SExpr.varsOf, names])
    (by simp [FreshOff, SProp'.varsOf, SExpr.varsOf]) hfermat
  have ht1 := guard_rebase SF c (v "top") tabPrimes
    (by simp [tabPrimes, leaves, gTopReq, SProp'.appsOf, SExpr.appsOf, names])
    (by simp [FreshOff, tabPrimes, leaves, gTopReq, SProp'.varsOf, SExpr.varsOf])
    (holds_leaves _ _ _ _ _ (tab_mem 57 (by omega)) htop)
  have ht2 := guard_rebase SF c (v "top") tabTop
    (by simp [tabTop, leaves, gTopReq, SProp'.appsOf, SExpr.appsOf, names])
    (by simp [FreshOff, tabTop, leaves, gTopReq, SProp'.varsOf, SExpr.varsOf])
    (holds_leaves _ _ _ _ _ (tab_mem 58 (by omega)) htop)
  simp only [tabPrimes, tabTop, leaves, gTopReq, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero] at ht1 ht2
  have hfit := arithmetic_record_fits_of_top fbase c v hv htop
  have vwidth : SExpr.evalF gDefs SF cc (.app "cWidthApprox" [.var "P"]) =
      SExpr.evalF gDefs SF c (.app "cWidthApprox" [.var "P"]) := by
    apply (eval_cb SF _ (by simp [CallsWithin, SExpr.appsOf, names])
      (by simp [FreshOff, SExpr.varsOf]) c cc ?_).symm
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    intro name hn
    have hne : name ≠ "cb" := by simpa only [List.mem_singleton] using hn
    simp [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hne]
  have hrecord : SProp'.holds gDefs SF cc
      (.and (.cmp .le (.var "top") (.var "cb"))
        (.cmp .le (.add (.var "cb") (.app "cWidthApprox" [.var "P"])) (.var "recBase"))) := by
    have vt : cc.lookupVar "top" = (v "top" : ℂ) := by
      simpa [cc, Ctx.withVar, Ctx.lookupVar] using hv "top"
    have vc : cc.lookupVar "cb" = (v "top" : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
    have vr : cc.lookupVar "recBase" = (v "recBase" : ℂ) := by
      simpa [cc, Ctx.withVar, Ctx.lookupVar] using hv "recBase"
    simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_add_any, vt, vc, vr, vwidth,
      toI_natCast]
    refine ⟨le_rfl, ?_⟩
    simp only [toI, Complex.add_re, Complex.natCast_re, Int.floor_natCast_add]
    change v "top" + toN (SExpr.evalF gDefs SF c _) ≤ v "recBase" at hfit
    unfold toN toI at hfit
    omega
  change SProp'.holds gDefs SF cc gApproxReq.requires
  simp [scalarGuard, gApproxReq, SExpr.varsOf, primeClause, primeFields,
    reductionWidthClause, compatibilityClause, compatibilityBody,
    boundClause, tailClause, SProp'.holds] at hs hp hw hc hd hf hrecord ht1 ht2 ⊢
  repeat' apply And.intro
  all_goals first
    | tauto
    | (intro i hi
       have hp' := hp i hi
       have hw' := hw i hi
       have hc' := hc i hi
       have hf' := hf i hi
       tauto)

/-- Admission includes the row's universal amplitude binder, as required by the
shared SemanticAt interface. It does not constrain the caller's amplitudes: the top guard is
taken at every amplitude-extended context (2026-09-30: the former whole-guard `simp` that moved
it across the amplitude list no longer closes on the guard with its table laws). -/
theorem approx_pre_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : HoareDlogTables.Tables) (hT : T.At c)
    (htop : ∀ a : Nat → ℂ, SProp'.holds gDefs (admissionFuel F v)
      { c with amps := ("α", a) :: c.amps } gTopReq.requires) :
    gApproxReq.pre gDefs (admissionFuel F v) (c.withVar "cb" (v "top" : ℂ)) := by
  change ∀ a : Nat → ℂ, SProp'.holds gDefs (admissionFuel F v)
    { c.withVar "cb" (v "top" : ℂ) with amps := ("α", a) :: c.amps } gApproxReq.requires
  intro a
  exact approx_requires_of_top F { c with amps := ("α", a) :: c.amps } v hv T hT (htop a)

#verify_clean approx_requires_of_top
#verify_clean approx_pre_of_top
end FormalRV.Audit.Gidney2025.HoareArithmeticAdmission
