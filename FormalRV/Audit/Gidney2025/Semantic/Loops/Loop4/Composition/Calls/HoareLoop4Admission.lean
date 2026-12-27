import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeRecordPrefix
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionBounds
import FormalRV.QParamSpec.QParam.QParamCtxCongr
import FormalRV.Audit.Gidney2025.Semantic.Bindings.HoareSourceFields

/-!
# Admission for the fourth-loop calls

This module proves admission for the actual fourth-loop calls. The accumulator is a word modulo `trunc`, at
least the truncated modulus (`Mtrunc(modN, shT) ≤ trunc`, the parent row's own conjunct), and each iteration
owns a fresh record interval. These guard proofs do not assume circuit correctness. The truncation modulus is
the source's `Mtrunc(modN, shT) = modN // 2^shT` at the row's own `modN`, `shT` (no instance constant).

The two rows' `requires` split into a table law and an arithmetic guard (`step_requires_split`,
`loop_requires_split`); `step_requires_of_loop`, `loop_requires_of_one_prime` and `step_requires_of_primes`
transfer the guards from the prime loop down to each step, `prefixAccumulator` is the modular prefix of the
loop's lookup sum, and `step_accumulator_at_prefix` and `loop_accumulator_value` show that the step output
advances it to the accumulator in the parsed ensures.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4Admission

open scoped BigOperators
open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open ResourceProof (gDefs gGadgets gL4Req gL4StepReq gOnePrimeReq)
open HoareUnloop3RecordSource (forwardBase loopWidth fourthWidth parentEnv)
open HoarePrimeStepAdmission (recordWidth scratchWidth)

/-! ## The two rows' `requires`: a table law, then the arithmetic guard

Both rows ensure the logical contribution `lookup4Val`; the word the circuit adds is the ANF
table's, so each row's `requires` opens with the law binding the two (as `gLoop3`'s does). The
arithmetic conjuncts are what the guards below read; the laws are read numerically by the rows'
own proofs, at their own fuel. -/

/-- The step's three table laws: the first parsed conjunct. -/
def stepLaw : SProp' := match gL4StepReq.requires with | .and l _ => l | s => s
/-- The original lookup-value law, inside the table-law conjunction. -/
def stepMainLaw : SProp' := match stepLaw with | .and l _ => l | s => s
/-- the step's arithmetic guard: the remaining parsed conjuncts -/
def stepArith : SProp' := match gL4StepReq.requires with | .and _ r => r | s => s
theorem step_requires_split : gL4StepReq.requires = .and stepLaw stepArith := rfl
theorem step_law_shape : stepMainLaw = .allLt "addr" (.pow (.lit 2) (.var "w4")) (.cmp .eq
    (.app "lookupVal" [.var "w4", .add (.var "f") (.lit 1), .var "tOff", .var "addr"])
    (.mod (.sub (.pow (.lit 2) (.add (.var "f") (.lit 1)))
      (.mod (.sub (.var "trunc") (.app "lookup4Val" [.var "w4", .var "i", .var "j", .var "addr"]))
        (.var "trunc")))
      (.pow (.lit 2) (.add (.var "f") (.lit 1))))) := rfl

/-- the loop's table law: every trip's cube -/
def loopLaw : SProp' := match gL4Req.requires with | .and l _ => l | s => s
def loopMainLaw : SProp' := match loopLaw with | .and l _ => l | s => s
def loopArith : SProp' := match gL4Req.requires with | .and _ r => r | s => s
theorem loop_requires_split : gL4Req.requires = .and loopLaw loopArith := rfl
theorem loop_law_shape : loopMainLaw = .allLt "j" (.var "W4") (.allLt "addr"
    (.pow (.lit 2) (.var "w4")) (.cmp .eq
    (.app "lookupVal" [.var "w4", .add (.var "f") (.lit 1),
      .add (.var "tOff") (.mul (.mul (.var "j") (.lit 2)) (.pow (.lit 2) (.var "w4"))),
      .var "addr"])
    (.mod (.sub (.pow (.lit 2) (.add (.var "f") (.lit 1)))
      (.mod (.sub (.var "trunc") (.app "lookup4Val" [.var "w4", .var "i", .var "j", .var "addr"]))
        (.var "trunc")))
      (.pow (.lit 2) (.add (.var "f") (.lit 1)))))) := rfl

def stepSize (v : String → Nat) : Nat :=
  2 * (2 ^ v "w4" - v "w4") + 5 * v "f" +
    2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) - v "w4"

def sizeExpr : SExpr := .sub
  (.add (.add (.add (.mul (.lit 2) (.sub (.pow (.lit 2) (.var "w4")) (.var "w4")))
    (.mul (.lit 5) (.var "f"))) (.pow (.lit 2) (.fdiv (.var "w4") (.lit 2))))
    (.pow (.lit 2) (.sub (.var "w4") (.fdiv (.var "w4") (.lit 2))))) (.var "w4")

theorem step_size_subtraction (v : String → Nat) :
    v "w4" ≤ 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" +
      2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) := by
  have hh := Nat.le_of_lt (Nat.lt_two_pow_self (n := v "w4" / 2))
  have hl := Nat.le_of_lt (Nat.lt_two_pow_self (n := v "w4" - v "w4" / 2))
  have hs := Nat.sub_add_cancel (Nat.div_le_self (v "w4") 2)
  omega

theorem size_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SExpr.evalF gDefs F c sizeExpr = (stepSize v : ℂ) := by
  have vv (n : String) := valN_var gDefs F c n (v n) (hv n)
  have vh := valN_fdiv gDefs F c (.var "w4") (.lit 2) (v "w4") 2
    (vv "w4") (evalF_lit_any _ _ _ _) (by omega)
  have vl := valN_sub gDefs F c (.var "w4") (.fdiv (.var "w4") (.lit 2))
    (v "w4") (v "w4" / 2) (vv "w4") vh (Nat.div_le_self _ _)
  have ph := valN_pow gDefs F c (.lit 2) _ 2 _ (evalF_lit_any _ _ _ _) vh
  have pl := valN_pow gDefs F c (.lit 2) _ 2 _ (evalF_lit_any _ _ _ _) vl
  have pw := valN_pow gDefs F c (.lit 2) (.var "w4") 2 (v "w4")
    (evalF_lit_any _ _ _ _) (vv "w4")
  simp only [sizeExpr, evalF_add_any, evalF_sub_any, evalF_mul_any, ph, pl, pw,
    evalF_var_any, evalF_lit_any, hv]
  simp only [stepSize, Nat.cast_sub (step_size_subtraction v), Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (Nat.le_of_lt (Nat.lt_two_pow_self (n := v "w4"))), Nat.cast_ofNat]

def LoopGuard (v : String → Nat) : Prop :=
  2 ≤ v "w4" ∧ 1 ≤ v "f" ∧ v "ell" + 1 ≤ v "W4" * v "w4" ∧
    v "trunc" ≤ 2 ^ v "f" ∧ v "tOff" = v "i" * v "primeStride" + v "offL4" ∧
    v "modN" / 2 ^ v "shT" ≤ v "trunc" ∧
    v "accBase" + 3 * (v "f" + 2) ≤ v "resBase" ∧
    v "resBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + v "w4" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w4" ≤ v "dim" ∧
    v "cb" + v "W4" * stepSize v ≤ v "recTop" ∧
    v "ppBase" + 2 ^ v "w4" ≤ v "top" ∧ v "top" ≤ v "cb" ∧ v "recTop" ≤ v "dim" ∧
    v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase"

/-- Equivalence with the complete parsed arithmetic guard, not a selected list of clauses. -/
theorem loop_arith_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SProp'.holds gDefs (F + 1) c loopArith ↔ LoopGuard v := by
  have vp (n : String) := evalF_pow_two_var gDefs (F + 1) c n (v n) (hv n)
  have vs := size_value (F + 1) c v hv
  have vm := HoareMaskAdmission.truncated_modulus_value F c (v "modN") (v "shT") (hv "modN")
    (hv "shT")
  change SExpr.evalF gDefs (F + 1) c (.app "Mtrunc" [.var "modN", .var "shT"]) =
    ((v "modN" / 2 ^ v "shT" : Nat) : ℂ) at vm
  unfold loopArith gL4Req
  dsimp only
  change _ ↔ LoopGuard v
  simp only [sizeExpr] at vs
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any]
  rw [vs]
  simp only [vm, vp, evalF_var_any, evalF_lit_any, hv]
  norm_cast
  simp only [toI_natCast, Int.ofNat_le, Int.ofNat_lt, Int.ofNat_inj]
  norm_num [LoopGuard, toI]

/-- the complete parsed loop guard: the table law and the arithmetic guard -/
theorem loop_guard_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SProp'.holds gDefs (F + 1) c gL4Req.requires ↔
      SProp'.holds gDefs (F + 1) c loopLaw ∧ LoopGuard v := by
  rw [loop_requires_split]
  show SProp'.holds gDefs (F + 1) c loopLaw ∧ SProp'.holds gDefs (F + 1) c loopArith ↔ _
  exact and_congr Iff.rfl (loop_arith_iff F c v hv)

def stepValues (v : String → Nat) (j a : Nat) : String → Nat
  | "j" => j
  | "acc" => a
  | "cb" => v "cb" + j * stepSize v
  | "tOff" => v "tOff" + j * 2 * 2 ^ v "w4"
  | n => v n

def stepCtx (c : Ctx) (v : String → Nat) (j a : Nat) : Ctx :=
  (((c.withVar "j" (j : ℂ)).withVar "acc" (a : ℂ)).withVar "cb"
    ((v "cb" + j * stepSize v : Nat) : ℂ)).withVar "tOff"
      ((v "tOff" + j * 2 * 2 ^ v "w4" : Nat) : ℂ)

theorem step_values (c : Ctx) (v : String → Nat) (j a : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (stepCtx c v j a).lookupVar n = (stepValues v j a n : ℂ) := by
  intro n
  by_cases hj : n = "j"
  · subst n; simp [stepCtx, stepValues, lookupVar_withVar]
  by_cases ha : n = "acc"
  · subst n; simp [stepCtx, stepValues, lookupVar_withVar]
  by_cases hb : n = "cb"
  · subst n; simp [stepCtx, stepValues, lookupVar_withVar]
  by_cases ht : n = "tOff"
  · subst n; simp [stepCtx, stepValues, lookupVar_withVar]
  simp [stepCtx, stepValues, lookupVar_withVar,
    Ne.symm hj, Ne.symm ha, Ne.symm hb, Ne.symm ht, hv]

def StepGuard (v : String → Nat) : Prop :=
  2 ≤ v "w4" ∧ 1 ≤ v "f" ∧ 0 < v "trunc" ∧ v "trunc" ≤ 2 ^ v "f" ∧
    v "ell" + 1 ≤ v "W4" * v "w4" ∧ v "j" < v "W4" ∧
    v "tOff" = v "i" * v "primeStride" + v "offL4" + v "j" * 2 * 2 ^ v "w4" ∧
    v "modN" / 2 ^ v "shT" ≤ v "trunc" ∧
    v "accBase" + 3 * (v "f" + 2) ≤ v "resBase" ∧
    v "resBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + v "w4" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w4" ≤ v "dim" ∧
    v "cb" + stepSize v ≤ v "recTop" ∧
    v "resBase" + 3 * (v "ell" + 1) + 1 ≤ v "top" ∧
    v "ppBase" + 2 ^ v "w4" ≤ v "top" ∧ v "top" ≤ v "cb" ∧ v "recTop" ≤ v "dim" ∧
    v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase"

private def recordExpr : SExpr := .sub
  (.add (.add (.add (.add (.var "cb")
    (.mul (.lit 2) (.sub (.pow (.lit 2) (.var "w4")) (.var "w4"))))
    (.mul (.lit 5) (.var "f"))) (.pow (.lit 2) (.fdiv (.var "w4") (.lit 2))))
    (.pow (.lit 2) (.sub (.var "w4") (.fdiv (.var "w4") (.lit 2))))) (.var "w4")

private theorem record_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SExpr.evalF gDefs F c recordExpr = ((v "cb" + stepSize v : Nat) : ℂ) := by
  have hs := size_value F c v hv
  simp only [recordExpr, sizeExpr, evalF_sub_any, evalF_add_any,
    evalF_var_any, hv, Nat.cast_add] at hs ⊢
  linear_combination hs

theorem step_arith_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SProp'.holds gDefs (F + 1) c stepArith ↔ StepGuard v := by
  have vp (n : String) := evalF_pow_two_var gDefs (F + 1) c n (v n) (hv n)
  have vr := record_value (F + 1) c v hv
  have vm := HoareMaskAdmission.truncated_modulus_value F c (v "modN") (v "shT") (hv "modN")
    (hv "shT")
  change SExpr.evalF gDefs (F + 1) c (.app "Mtrunc" [.var "modN", .var "shT"]) =
    ((v "modN" / 2 ^ v "shT" : Nat) : ℂ) at vm
  unfold stepArith gL4StepReq
  dsimp only
  simp only [recordExpr] at vr
  simp only [SProp'.holds, CmpOp.rel]
  rw [vr]
  simp only [evalF_add_any, evalF_mul_any, vm, vp,
    evalF_var_any, evalF_lit_any, hv]
  norm_cast
  simp only [toI_natCast, Int.ofNat_le, Int.ofNat_lt, Int.ofNat_inj]
  norm_num [StepGuard, toI]

/-- the complete parsed step guard: the table law and the arithmetic guard -/
theorem step_guard_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SProp'.holds gDefs (F + 1) c gL4StepReq.requires ↔
      SProp'.holds gDefs (F + 1) c stepLaw ∧ StepGuard v := by
  rw [step_requires_split]
  show SProp'.holds gDefs (F + 1) c stepLaw ∧ SProp'.holds gDefs (F + 1) c stepArith ↔ _
  exact and_congr Iff.rfl (step_arith_iff F c v hv)

theorem step_guard_of_loop (v : String → Nat) (j a : Nat)
    (hr : LoopGuard v) (hj : j < v "W4") (ha : a < v "trunc") :
    StepGuard (stepValues v j a) := by
  rcases hr with ⟨hw, hf, he, ht, ho, hb, har, hra, hap, hpd, hrec, hpt, htc, hrd, hpad⟩
  have hstep := Nat.mul_le_mul_right (stepSize v) hj
  simp only [Nat.succ_mul] at hstep
  have hpp : v "ppBase" ≤ v "top" := (Nat.le_add_right _ _).trans hpt
  have hout : v "resBase" + 3 * (v "ell" + 1) + 1 ≤ v "top" := by omega
  change 2 ≤ v "w4" ∧ 1 ≤ v "f" ∧ 0 < v "trunc" ∧ v "trunc" ≤ 2 ^ v "f" ∧
    v "ell" + 1 ≤ v "W4" * v "w4" ∧ j < v "W4" ∧
    v "tOff" + j * 2 * 2 ^ v "w4" =
      v "i" * v "primeStride" + v "offL4" + j * 2 * 2 ^ v "w4" ∧
    v "modN" / 2 ^ v "shT" ≤ v "trunc" ∧
    v "accBase" + 3 * (v "f" + 2) ≤ v "resBase" ∧
    v "resBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + v "w4" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w4" ≤ v "dim" ∧
    v "cb" + j * stepSize v + stepSize v ≤ v "recTop" ∧
    v "resBase" + 3 * (v "ell" + 1) + 1 ≤ v "top" ∧
    v "ppBase" + 2 ^ v "w4" ≤ v "top" ∧
    v "top" ≤ v "cb" + j * stepSize v ∧ v "recTop" ≤ v "dim" ∧
    v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase"
  exact ⟨hw, hf, by omega, ht, he, hj, by rw [ho], hb, har, hra, hap, hpd,
    by omega, hout, hpt, by omega, hrd, hpad⟩

/-- The callee's arithmetic guard is supplied for every executed loop iteration. -/
theorem step_arith_of_loop (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hl : LoopGuard v) (hj : j < v "W4")
    (a : Nat) (ha : a < v "trunc") :
    SProp'.holds gDefs (F + 1) (stepCtx c v j a) stepArith :=
  (step_arith_iff F (stepCtx c v j a) (stepValues v j a) (step_values c v j a hv)).mpr
    (step_guard_of_loop v j a hl hj ha)

/-- The complete callee requires is supplied for every executed loop iteration, once the trip's
table law is (the loop row reads it from its own law, numerically, at its own fuel). -/
theorem step_requires_of_loop (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4Req.requires) (hj : j < v "W4")
    (a : Nat) (ha : a < v "trunc")
    (hlaw : SProp'.holds gDefs (F + 1) (stepCtx c v j a) stepLaw) :
    SProp'.holds gDefs (F + 1) (stepCtx c v j a) gL4StepReq.requires := by
  rw [step_requires_split]
  exact ⟨hlaw, step_arith_of_loop F c v j hv ((loop_guard_iff F c v hv).mp hr).2 hj a ha⟩

/-- Read the lookup summand from the accumulator in the actual source ensures. -/
def lookupBody : SExpr := match gL4Req.ensures with
  | some a => match (HoareSourceFields.writerTemplate a.ket).bind
      HoareSourceFields.accumulatorLeaf with
    | some (.mod (.add (.var "acc0") (.sum "j" (.var "W4") body)) (.var "trunc")) => body
    | _ => .lit 0
  | _ => .lit 0

theorem source_lookup_body : lookupBody = .app "lookup4Val"
    [.var "w4", .var "i", .var "j", .mod
      (.shr (.var "res") (.mul (.var "j") (.var "w4"))) (.pow (.lit 2) (.var "w4"))] := rfl

/-- Every lookup summand is a natural number at most `Mtrunc(modN, shT) - 1` (at the context's
`modN`, `shT`). -/
theorem lookup_body_bounded (F : Nat) (c : Ctx) (n t : Nat)
    (hn : c.lookupVar "modN" = (n : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ)) :
    ∃ k : Nat, k ≤ n / 2 ^ t - 1 ∧ SExpr.evalF gDefs F c lookupBody = (k : ℂ) := by
  rw [source_lookup_body]
  exact HoareContributionBounds.lookup_value_bounded F c _ _ _ _ n t hn ht

/-- The context's `modN`, `shT` survive binding the window index. -/
theorem withVar_j_lookup (c : Ctx) (k : Nat) (s : String) (hs : s ≠ "j") :
    (c.withVar "j" (k : ℂ)).lookupVar s = c.lookupVar s := by
  rw [lookupVar_withVar, ite_eq_right (Ne.symm hs)]

noncomputable def partialSum (F : Nat) (c : Ctx) (j : Nat) : Nat :=
  ∑ k ∈ Finset.range j, toN (SExpr.evalF gDefs F (c.withVar "j" (k : ℂ)) lookupBody)

theorem prefix_bounded (F : Nat) (c : Ctx) (n t : Nat)
    (hn : c.lookupVar "modN" = (n : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ)) (j : Nat) :
    partialSum F c j ≤ j * (n / 2 ^ t - 1) := by
  calc
    _ ≤ ∑ _k ∈ Finset.range j, (n / 2 ^ t - 1) := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨m, hm, he⟩ := lookup_body_bounded F (c.withVar "j" (k : ℂ)) n t
        (by rw [withVar_j_lookup _ _ _ (by decide), hn])
        (by rw [withVar_j_lookup _ _ _ (by decide), ht])
      simpa only [he, toN_natCast] using! hm
    _ = _ := by simp

theorem prefix_value (F : Nat) (c : Ctx) (n t : Nat)
    (hn : c.lookupVar "modN" = (n : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ)) (j : Nat) :
    SExpr.evalF gDefs F c (.sum "j" (.lit j) lookupBody) = (partialSum F c j : ℂ) := by
  have hc (k : Nat) : SExpr.evalF gDefs F (c.withVar "j" (k : ℂ)) lookupBody =
      (toN (SExpr.evalF gDefs F (c.withVar "j" (k : ℂ)) lookupBody) : ℂ) := by
    obtain ⟨m, _, he⟩ := lookup_body_bounded F (c.withVar "j" (k : ℂ)) n t
      (by rw [withVar_j_lookup _ _ _ (by decide), hn])
      (by rw [withVar_j_lookup _ _ _ (by decide), ht])
    rw [he, toN_natCast]
  simpa only [partialSum, foldl_range_add_eq_sum] using!
    valN_sum gDefs F c "j" (.lit j) lookupBody j _ (evalF_lit_any _ _ _ _) (fun k _ ↦ hc k)

theorem prefix_succ (F : Nat) (c : Ctx) (j : Nat) :
    partialSum F c (j + 1) = partialSum F c j +
      toN (SExpr.evalF gDefs F (c.withVar "j" (j : ℂ)) lookupBody) :=
  Finset.sum_range_succ _ _

/-- No prefix inequality is assumed: it follows from the parsed lookup expression.  The member's
accumulator `acc0 < trunc` (the row's amplitude binder `Σ acc0 < trunc`) supplies `0 < trunc`, which
the arithmetic guard `Mtrunc(modN, shT) ≤ trunc` alone does not imply. -/
theorem step_requires_of_source_prefix (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gL4Req.requires) (hj : j < v "W4")
    (ha0 : v "acc0" < v "trunc") :
    SProp'.holds gDefs (F + 1)
      (stepCtx c v j ((v "acc0" + toN
        (SExpr.evalF gDefs (F + 1) c (.sum "j" (.lit j) lookupBody))) % v "trunc"))
      stepArith := by
  have hg := ((loop_guard_iff F c v hv).mp hr).2
  have hp : 0 < v "trunc" := by omega
  rw [prefix_value _ _ (v "modN") (v "shT") (hv "modN") (hv "shT"), toN_natCast]
  exact step_arith_of_loop F c v j hv hg hj _ (Nat.mod_lt _ hp)

def loopValues (v : String → Nat) (a : Nat) : String → Nat
  | "acc0" => a
  | "cb" => forwardBase v + loopWidth v
  | "tOff" => v "i" * v "primeStride" + v "offL4"
  | n => v n

def loopCtx (c : Ctx) (v : String → Nat) (a : Nat) : Ctx :=
  ((c.withVar "acc0" (a : ℂ)).withVar "cb"
    ((forwardBase v + loopWidth v : Nat) : ℂ)).withVar "tOff"
      ((v "i" * v "primeStride" + v "offL4" : Nat) : ℂ)

theorem loop_values (c : Ctx) (v : String → Nat) (a : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (loopCtx c v a).lookupVar n = (loopValues v a n : ℂ) := by
  intro n
  by_cases ha : n = "acc0"
  · subst n; simp [loopCtx, loopValues, lookupVar_withVar]
  by_cases hb : n = "cb"
  · subst n; simp [loopCtx, loopValues, lookupVar_withVar]
  by_cases ht : n = "tOff"
  · subst n; simp [loopCtx, loopValues, lookupVar_withVar]
  simp [loopCtx, loopValues, lookupVar_withVar,
    Ne.symm ha, Ne.symm hb, Ne.symm ht, hv]

theorem loop_guard_of_one_prime (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gOnePrimeReq.requires) (a : Nat) :
    LoopGuard (loopValues v a) := by
  have hb : 2 ≤ v "D" ∧ v "cl" ≤ v "D" ∧ 2 ≤ v "W3a" := by
    unfold gOnePrimeReq at hr
    simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, hv,
      toI_natCast] at hr
    exact_mod_cast (show (2 : Int) ≤ v "D" ∧ (v "cl" : Int) ≤ v "D" ∧
      (2 : Int) ≤ v "W3a" from by tauto)
  obtain ⟨hD, hcl, hW3⟩ := hb
  have vw : SExpr.evalF gDefs (F + 1) c (.app "cWidthPrimes" [.lit 1]) =
      (recordWidth v : ℂ) := by
    have hw : (recordWidth v : Int) = HoarePrimeRecordWidth.widthInt v :=
      Int.toNat_of_nonneg (HoarePrimeRecordWidth.widthInt_nonneg v hD hcl hW3)
    rw [HoarePrimeRecordWidth.width_app_value F c v (.lit 1) 1 hv
      (evalF_lit_any _ _ _ _), ← hw]
    simp
  have vp (n : String) := evalF_pow_two_var gDefs (F + 1) c n (v n) (hv n)
  have hs :
      2 ≤ v "w4" ∧ 1 ≤ v "f" ∧ v "ell" + 1 ≤ v "W4" * v "w4" ∧
      v "trunc" ≤ 2 ^ v "f" ∧ v "accBase" + 3 * (v "f" + 2) ≤ v "resBase" ∧
      v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase" ∧
      v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
      v "addrBase" + v "w4" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w4" ≤ v "top" ∧
      v "top" ≤ v "cb" ∧ v "cb" + recordWidth v ≤ v "recBase" ∧
      v "recBase" + (v "i" + 1) * scratchWidth v ≤ v "recTop" ∧
      v "recTop" ≤ v "dim" ∧
      v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase" := by
    unfold gOnePrimeReq at hr
    simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
      vp, vw, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_mul, ← Nat.cast_add,
      ← Nat.cast_sub hW3, toI_natCast] at hr
    have hi :
        (2 : Int) ≤ v "w4" ∧ (1 : Int) ≤ v "f" ∧
        ((v "ell" + 1 : Nat) : Int) ≤ (v "W4" * v "w4" : Nat) ∧
        (v "trunc" : Int) ≤ (2 ^ v "f" : Nat) ∧
        ((v "accBase" + 3 * (v "f" + 2) : Nat) : Int) ≤ v "resBase" ∧
        ((v "resBase" + 3 * (v "ell" + 2) : Nat) : Int) ≤ v "helpBase" ∧
        ((v "helpBase" + 3 * (v "ell" + 2) : Nat) : Int) ≤ v "addrBase" ∧
        ((v "addrBase" + v "w4" : Nat) : Int) ≤ v "ppBase" ∧
        ((v "ppBase" + 2 ^ v "w4" : Nat) : Int) ≤ v "top" ∧
        (v "top" : Int) ≤ v "cb" ∧
        ((v "cb" + recordWidth v : Nat) : Int) ≤ v "recBase" ∧
        ((v "recBase" + (v "i" + 1) * scratchWidth v : Nat) : Int) ≤ v "recTop" ∧
        (v "recTop" : Int) ≤ v "dim" ∧
        ((v "resBase" + 3 * (v "W4" * v "w4") : Nat) : Int) ≤ v "addrBase" := by
      unfold scratchWidth
      tauto
    exact_mod_cast hi
  obtain ⟨hw, hf, he, ht, har, hrh, hha, hap, hpt, htc, hrec, hrr, hrd, hpad⟩ := hs
  have hprefix := HoarePrimeRecordPrefix.fourth_prefix_le_width v hD hcl hW3
  have hbase : v "cb" ≤ forwardBase v + loopWidth v := by unfold forwardBase; omega
  have hM := HoareMaskAdmission.mtrunc_le_of_one_prime F c v hv hr
  change 2 ≤ v "w4" ∧ 1 ≤ v "f" ∧ v "ell" + 1 ≤ v "W4" * v "w4" ∧
    v "trunc" ≤ 2 ^ v "f" ∧ _ = _ ∧ v "modN" / 2 ^ v "shT" ≤ v "trunc" ∧
    v "accBase" + 3 * (v "f" + 2) ≤ v "resBase" ∧
    v "resBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "addrBase" + v "w4" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w4" ≤ v "dim" ∧
    forwardBase v + loopWidth v + fourthWidth v ≤ v "recTop" ∧
    v "ppBase" + 2 ^ v "w4" ≤ v "top" ∧
    v "top" ≤ forwardBase v + loopWidth v ∧ v "recTop" ≤ v "dim" ∧
    v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase"
  generalize v "modN" / 2 ^ v "shT" = M at hM ⊢
  exact ⟨hw, hf, he, ht, rfl, hM, har, by omega, hap, by omega,
    by omega, hpt, by omega, hrd, hpad⟩

/-- Every arithmetic clause of the loop follows from the parent's own parsed guard and actual
record allocation, at every accumulator word. -/
theorem loop_arith_of_one_prime (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gOnePrimeReq.requires) (a : Nat) :
    SProp'.holds gDefs (F + 1) (loopCtx c v a) loopArith :=
  (loop_arith_iff F (loopCtx c v a) (loopValues v a) (loop_values c v a hv)).mpr
    (loop_guard_of_one_prime F c v hv hr a)

/-- The complete loop requires needs the loop's table law, which `gOnePrime`'s own `requires`
does not carry (nor `gLoop3`'s): it is stated here as the caller's open obligation. -/
theorem loop_requires_of_one_prime (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gOnePrimeReq.requires) (a : Nat)
    (hlaw : SProp'.holds gDefs (F + 1) (loopCtx c v a) loopLaw) :
    SProp'.holds gDefs (F + 1) (loopCtx c v a) gL4Req.requires := by
  rw [loop_requires_split]
  exact ⟨hlaw, loop_arith_of_one_prime F c v hv hr a⟩

/-- Every executed prime supplies the fourth-loop step guard for the exact
source running sum, through the existing parent admission theorem. -/
theorem step_requires_of_primes (F : Nat) (c : Ctx) (v : String → Nat) (i a j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hi : i < v "P")
    (hr : SProp'.holds gDefs (F + 1) c ResourceProof.gPrimesReq.requires) (hj : j < v "W4") :
    let cp := HoarePrimeStepAdmission.stepCtx c v i
    let vp := HoarePrimeStepAdmission.stepValues v i
    let cl := loopCtx cp vp a
    let vl := loopValues vp a
    SProp'.holds gDefs (F + 1)
      (stepCtx cl vl j ((a + toN
        (SExpr.evalF gDefs (F + 1) cl (.sum "j" (.lit j) lookupBody))) % v "trunc"))
      stepArith := by
  dsimp only
  let cp := HoarePrimeStepAdmission.stepCtx c v i
  let vp := HoarePrimeStepAdmission.stepValues v i
  have hp := HoarePrimeStepAdmission.one_prime_requires_of_primes F c v i hv hi hr
  have hcp := HoarePrimeStepAdmission.step_values c v i hv
  have hl := loop_arith_of_one_prime F cp vp hcp hp a
  have hg := (loop_arith_iff F (loopCtx cp vp a) (loopValues vp a) (loop_values cp vp a hcp)).mp hl
  have hpos : 0 < vp "trunc" := by
    have h0 : 0 < v "trunc" :=
      lt_of_lt_of_le (HoareMaskAdmission.mtrunc_pos_of_primes F c v hv hr)
        (HoareMaskAdmission.mtrunc_le_of_primes F c v hv hr)
    exact h0
  rw [prefix_value _ _ _ _ (loop_values cp vp a hcp "modN") (loop_values cp vp a hcp "shT"),
    toN_natCast]
  exact step_arith_of_loop F (loopCtx cp vp a) (loopValues vp a) j (loop_values cp vp a hcp) hg hj
    _ (Nat.mod_lt _ hpos)

def loopCall : Circ := match GadgetEnv.find gGadgets "gOnePrime" with
  | some d => match d.body with
    | .seq _ (.seq _ (.seq _ (.seq call _))) => call
    | _ => .skip
  | none => .skip

def stepCall : Circ := match GadgetEnv.find gGadgets "gLoop4" with
  | some d => match d.body with
    | .forRange _ _ _ call => call
    | _ => .skip
  | none => .skip

def loopArguments : List GExpr := match loopCall with
  | .call _ args _ => args
  | _ => []

def stepArguments : List GExpr := match stepCall with
  | .call _ args _ => args
  | _ => []

def loopParameters : List String :=
  ["w4", "W4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase", "tOff", "cb"]

def stepParameters : List String :=
  ["w4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase", "j", "tOff", "cb"]

theorem source_calls : loopCall = .call "gLoop4" loopArguments .idM ∧
    stepCall = .call "gLoop4Step" stepArguments .idM := ⟨rfl, rfl⟩

theorem source_parameters :
    (∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4" = some d ∧
      d.params = loopParameters ∧ gL4Req.unit = d.name) ∧
    (∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4Step" = some d ∧
      d.params = stepParameters ∧ gL4StepReq.unit = d.name) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem loop_argument_values (v : String → Nat) (a : Nat) (aenv : ArrEnv) :
    loopArguments.map (fun e ↦ e.eval (parentEnv v) aenv) =
      loopParameters.map (loopValues v a) := rfl

def loopEntryEnv (v : String → Nat) : VarEnv :=
  loopParameters.map (fun n ↦ (n, v n)) ++ parentEnv v

theorem step_argument_values (v : String → Nat) (j a : Nat) (aenv : ArrEnv) :
    stepArguments.map (fun e ↦ e.eval (("j", j) :: loopEntryEnv v) aenv) =
      stepParameters.map (stepValues v j a) := rfl

/-- Both complete guards are supplied along the two actual parsed calls, at every initial
accumulator word `a0` and every running word `a < trunc`. -/
theorem called_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefs (F + 1) c gOnePrimeReq.requires)
    (a0 j a : Nat) (hj : j < v "W4") (ha : a < v "trunc") (aenv : ArrEnv) :
    ∃ d e : GadgetDef,
      GadgetEnv.find gGadgets "gLoop4" = some d ∧ d.params = loopParameters ∧
      gL4Req.unit = d.name ∧ loopCall = .call d.name loopArguments .idM ∧
      loopArguments.map (fun x ↦ x.eval (parentEnv v) aenv) =
        d.params.map (loopValues v a0) ∧
      SProp'.holds gDefs (F + 1) (loopCtx c v a0) loopArith ∧
      GadgetEnv.find gGadgets "gLoop4Step" = some e ∧ e.params = stepParameters ∧
      gL4StepReq.unit = e.name ∧ stepCall = .call e.name stepArguments .idM ∧
      stepArguments.map (fun x ↦ x.eval
        (("j", j) :: loopEntryEnv (loopValues v a0)) aenv) =
        e.params.map (stepValues (loopValues v a0) j a) ∧
      SProp'.holds gDefs (F + 1)
        (stepCtx (loopCtx c v a0) (loopValues v a0) j a) stepArith := by
  obtain ⟨⟨d, hd, hp, hn⟩, ⟨e, he, hq, hm⟩⟩ := source_parameters
  have hl := loop_arith_of_one_prime F c v hv hr a0
  refine ⟨d, e, hd, hp, hn, ?_, ?_, hl, he, hq, hm, ?_, ?_, ?_⟩
  · rw [← hn]; exact source_calls.1
  · rw [hp]; exact loop_argument_values v a0 aenv
  · rw [← hm]; exact source_calls.2
  · rw [hq]; exact step_argument_values (loopValues v a0) j a aenv
  · exact step_arith_of_loop F (loopCtx c v a0) (loopValues v a0) j
      (loop_values c v a0 hv) ((loop_arith_iff F _ _ (loop_values c v a0 hv)).mp hl) hj a ha

/-- The old reversed order contradicted the positive-width accumulator band. -/
theorem former_layout_impossible (acc res f : Nat)
    (hp : acc + 3 * (f + 2) ≤ res) : ¬res ≤ acc := by omega

/-- An admitted two-step budget need not satisfy the old full-budget demand
again after the first maximum-sized addition. -/
theorem former_step_reserve_not_inductive :
    0 + 2 * 730294 < (1460589 : Nat) ∧
    730294 ≤ 0 + 1 * 730294 ∧ ¬730294 + 2 * 730294 < (1460589 : Nat) := by norm_num

def witnessValues : String → Nat
  | "w4" => 2
  | "W4" => 9
  | "f" => 24
  | "ell" => 16
  | "trunc" => 730295
  | "accBase" => 85
  | "resBase" => 163
  | "addrBase" => 271
  | "ppBase" => 279
  | "top" => 295
  | "cb" => 1000
  | "recTop" => 2500
  | "dim" => 4096
  | "P" => 2
  | "modN" => 765770679491
  | "shT" => 20
  | _ => 0

noncomputable def witnessCtx : Ctx :=
  { vars := [("w4", 2), ("W4", 9), ("f", 24), ("ell", 16), ("trunc", 730295),
      ("accBase", 85), ("resBase", 163), ("addrBase", 271), ("ppBase", 279),
      ("top", 295), ("cb", 1000), ("recTop", 2500), ("dim", 4096), ("P", 2),
      ("modN", 765770679491), ("shT", 20)] }

theorem witness_values : ∀ n, witnessCtx.lookupVar n = (witnessValues n : ℂ) := by
  intro n
  unfold witnessValues
  split
  all_goals first
    | (subst_vars; rfl)
    | (simp only [Nat.cast_zero]; apply lookupVar_off_keys; simp_all [witnessCtx])

/-- Nonemptiness of the complete repaired arithmetic guards, including every step offset.
This establishes scalar admission only, without claiming valid semantic tables (the table laws
are not witnessed here). -/
theorem guards_have_witness :
    SProp'.holds gDefs 1 witnessCtx loopArith ∧
      ∀ j < 9, SProp'.holds gDefs 1
        (stepCtx witnessCtx witnessValues j ((j * 730294) % 730295)) stepArith := by
  have hg : LoopGuard witnessValues := by unfold LoopGuard; decide
  refine ⟨(loop_arith_iff 0 witnessCtx witnessValues witness_values).mpr hg, ?_⟩
  intro j hj
  exact step_arith_of_loop 0 witnessCtx witnessValues j witness_values hg hj _
    (Nat.mod_lt _ (by decide : 0 < 730295))

#verify_clean size_value
#verify_clean loop_arith_iff
#verify_clean loop_guard_iff
#verify_clean step_arith_iff
#verify_clean step_guard_iff
#verify_clean step_law_shape
#verify_clean loop_law_shape
#verify_clean loop_arith_of_one_prime
#verify_clean loop_requires_of_one_prime
#verify_clean step_arith_of_loop
#verify_clean step_requires_of_loop
#verify_clean source_lookup_body
#verify_clean prefix_bounded
#verify_clean prefix_value
#verify_clean withVar_j_lookup
#verify_clean prefix_succ
#verify_clean step_requires_of_source_prefix
#verify_clean step_requires_of_primes
#verify_clean source_calls
#verify_clean source_parameters
#verify_clean loop_argument_values
#verify_clean step_argument_values
#verify_clean called_requires
#verify_clean former_layout_impossible
#verify_clean former_step_reserve_not_inductive
#verify_clean guards_have_witness



/-- The scalar invariant is a modular prefix of the parsed loop's own lookup sum. -/
noncomputable def prefixAccumulator (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat) : Nat :=
  (v "acc0" + partialSum F c j) % v "trunc"

theorem prefix_accumulator_zero (F : Nat) (c : Ctx) (v : String → Nat)
    (ha : v "acc0" < v "trunc") : prefixAccumulator F c v 0 = v "acc0" := by
  simp [prefixAccumulator, partialSum, Nat.mod_eq_of_lt ha]

theorem prefix_accumulator_lt (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    (hp : 0 < v "trunc") : prefixAccumulator F c v j < v "trunc" := Nat.mod_lt _ hp

theorem prefix_accumulator_succ (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat) :
    (prefixAccumulator F c v j +
      toN (SExpr.evalF gDefs F (c.withVar "j" (j : ℂ)) lookupBody)) % v "trunc" =
      prefixAccumulator F c v (j + 1) := by
  simp only [prefixAccumulator, prefix_succ, Nat.mod_add_mod, Nat.add_assoc]

def loopAccumulatorExpr : SExpr := match gL4Req.ensures with
  | some a => ((HoareSourceFields.writerTemplate a.ket).bind
      HoareSourceFields.accumulatorLeaf).getD (.lit 0)
  | _ => .lit 0

def stepAccumulatorExpr : SExpr := match gL4StepReq.ensures with
  | some a => ((HoareSourceFields.writerTemplate a.ket).bind
      HoareSourceFields.accumulatorLeaf).getD (.lit 0)
  | _ => .lit 0

theorem loop_accumulator_shape : loopAccumulatorExpr =
    .mod (.add (.var "acc0") (.sum "j" (.var "W4") lookupBody)) (.var "trunc") := rfl

theorem step_accumulator_shape : stepAccumulatorExpr =
    .mod (.add (.var "acc") lookupBody) (.var "trunc") := rfl

/-- The final scalar invariant is exactly the accumulator in the parsed ensures. -/
theorem loop_accumulator_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hp : 0 < v "trunc") :
    SExpr.evalF gDefs F c loopAccumulatorExpr =
      (prefixAccumulator F c v (v "W4") : ℂ) := by
  have hs : SExpr.evalF gDefs F c (.sum "j" (.var "W4") lookupBody) =
      (partialSum F c (v "W4") : ℂ) := by
    have hc (k : Nat) : SExpr.evalF gDefs F (c.withVar "j" (k : ℂ)) lookupBody =
        (toN (SExpr.evalF gDefs F (c.withVar "j" (k : ℂ)) lookupBody) : ℂ) := by
      obtain ⟨n, _, he⟩ := lookup_body_bounded F (c.withVar "j" (k : ℂ)) (v "modN") (v "shT")
        (by rw [withVar_j_lookup _ _ _ (by decide), hv]) (by rw [withVar_j_lookup _ _ _ (by decide), hv])
      rw [he, toN_natCast]
    simpa only [partialSum, foldl_range_add_eq_sum] using!
      valN_sum gDefs F c "j" (.var "W4") lookupBody (v "W4") _
        (valN_var _ _ _ _ _ (hv "W4")) (fun k _ ↦ hc k)
  rw [loop_accumulator_shape]
  exact valN_mod _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "acc0")) hs)
    (valN_var _ _ _ _ _ (hv "trunc")) hp

/-- Evaluate the actual step output without assuming a circuit or table implementation. -/
theorem step_accumulator_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hp : 0 < v "trunc") :
    SExpr.evalF gDefs F c stepAccumulatorExpr =
      (((v "acc" + toN (SExpr.evalF gDefs F c lookupBody)) % v "trunc" : Nat) : ℂ) := by
  obtain ⟨x, _, hx⟩ := lookup_body_bounded F c (v "modN") (v "shT") (hv "modN") (hv "shT")
  rw [hx, toN_natCast, step_accumulator_shape]
  exact valN_mod _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "acc")) hx)
    (valN_var _ _ _ _ _ (hv "trunc")) hp

open FormalRV.QParamSpec.QParamSpec.DefCongr

private def lookupDefinitionNames : List String :=
  ["lookup4Val", "contribOf", "resProd", "pAt", "modInv", "powMod", "Mtrunc"]

private def lookupDefinitions : DefEnv :=
  gDefs.filter (fun p ↦ lookupDefinitionNames.contains p.1)

private theorem lookup_definitions_agree :
    DefAgreeOn gDefs lookupDefinitions lookupDefinitionNames := by
  intro nm hn
  simp [lookupDefinitionNames] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem lookup_definitions_closed : DefClosedOn gDefs lookupDefinitionNames := by
  intro nm hn
  simp [lookupDefinitionNames] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro d hd
    change some _ = some d at hd
    cases Option.some.inj hd
    simp [lookupDefinitionNames, SExpr.appsOf]

private theorem defs_fresh_step_state :
    DefEnvFresh lookupDefinitions ["acc", "cb", "tOff"] := by
  unfold DefEnvFresh lookupDefinitions lookupDefinitionNames gDefs
  simp [FreshOff, SExpr.varsOf]

/-- Rebinding the accumulator and allocated records cannot change the lookup summand. -/
theorem lookup_step_context (F : Nat) (c : Ctx) (v : String → Nat) (j a : Nat) :
    SExpr.evalF gDefs F (stepCtx c v j a) lookupBody =
      SExpr.evalF gDefs F (c.withVar "j" (j : ℂ)) lookupBody := by
  have hc : CallsWithin lookupDefinitionNames lookupBody := by
    simp [CallsWithin, source_lookup_body, lookupDefinitionNames, SExpr.appsOf]
  simp only [evalF_defEnv_congr gDefs lookupDefinitions lookupDefinitionNames
    lookup_definitions_agree lookup_definitions_closed F lookupBody hc]
  apply evalF_congr_off lookupDefinitions ["acc", "cb", "tOff"] defs_fresh_step_state F
    lookupBody (by simp [source_lookup_body, FreshOff, SExpr.varsOf])
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro name hn
  have hne : name ≠ "acc" ∧ name ≠ "cb" ∧ name ≠ "tOff" := by simpa using! hn
  simp [stepCtx, lookupVar_withVar, Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2]

/-- The actual child output expression advances the modular invariant, at one fuel. -/
theorem step_accumulator_at_prefix (F : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hp : 0 < v "trunc") :
    SExpr.evalF gDefs F (stepCtx c v j (prefixAccumulator F c v j)) stepAccumulatorExpr =
      (prefixAccumulator F c v (j + 1) : ℂ) := by
  let a := prefixAccumulator F c v j
  obtain ⟨x, _, hx⟩ := lookup_body_bounded F (c.withVar "j" (j : ℂ)) (v "modN") (v "shT")
    (by rw [withVar_j_lookup _ _ _ (by decide), hv]) (by rw [withVar_j_lookup _ _ _ (by decide), hv])
  have hv' := step_values c v j a hv
  have ha : SExpr.evalF gDefs F (stepCtx c v j a) (.var "acc") = (a : ℂ) :=
    valN_var _ _ _ _ _ (hv' "acc")
  have ht : SExpr.evalF gDefs F (stepCtx c v j a) (.var "trunc") = (v "trunc" : ℂ) :=
    valN_var _ _ _ _ _ (hv' "trunc")
  have hx' : SExpr.evalF gDefs F (stepCtx c v j a) lookupBody = (x : ℂ) := by
    rw [lookup_step_context, hx]
  rw [step_accumulator_shape]
  have he := valN_mod gDefs F (stepCtx c v j a) _ _ (a + x) (v "trunc")
    (evalF_add_nat _ _ _ _ _ _ _ ha hx') ht hp
  have hs := prefix_accumulator_succ F c v j
  rw [hx, toN_natCast] at hs
  simpa only [a, hs] using! he

/-- Scalar admission at the actual modulus includes nonzero accumulators and all nine windows. -/
theorem authored_modulus_admits_wraparound :
    witnessValues "trunc" = 730295 ∧ witnessValues "W4" = 9 ∧
      ∀ j < 9, ∀ a < 730295, SProp'.holds gDefs 1
        (stepCtx witnessCtx witnessValues j a) stepArith := by
  refine ⟨rfl, rfl, ?_⟩
  intro j hj a ha
  exact step_arith_of_loop 0 witnessCtx witnessValues j witness_values
    ((loop_arith_iff 0 witnessCtx witnessValues witness_values).mp guards_have_witness.1) hj a ha

#verify_clean prefix_accumulator_zero
#verify_clean prefix_accumulator_lt
#verify_clean prefix_accumulator_succ
#verify_clean loop_accumulator_shape
#verify_clean step_accumulator_shape
#verify_clean step_accumulator_value
#verify_clean loop_accumulator_value
#verify_clean lookup_step_context
#verify_clean step_accumulator_at_prefix
#verify_clean authored_modulus_admits_wraparound

end FormalRV.Audit.Gidney2025.HoareLoop4Admission
