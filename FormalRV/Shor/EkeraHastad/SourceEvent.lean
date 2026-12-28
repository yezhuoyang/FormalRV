import FormalRV.Shor.EkeraHastad.EkeraHastad
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.Verifier.ProofGate
import Mathlib.Tactic.NormNum

/-!
# The audit sources' balanced-residue test as `EHGoodPair`

This module shows that the balanced-residue test written in the audit sources denotes the analytic
`EHGoodPair` predicate: `bmodAbs_nat_eq_abs_cresid`, `evalF_bmodAbs`, `bmodAbs_goodPair_iff`,
`holds_bmodAbs_goodPair_iff`, `holds_bmodAbs_nonzero_goodPair_iff` and, for `nonzeroGoodPairTest`,
`holds_nonzeroGoodPairTest_iff`. These are evaluator lemmas for the specification syntax; no
probability model or expression evaluator is introduced here.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.SourceEvent

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid EHGoodPair)

/-- The source's natural-valued conditional computes the absolute balanced residue. -/
theorem bmodAbs_nat_eq_abs_cresid (u n : Nat) (hn : 0 < n) :
    ((if u % n < (n + 1) / 2 then u % n else n - u % n : Nat) : Int)
      = |cresid u n| := by
  have hmod := Nat.mod_lt u hn
  have hem : (u : Int) % n = ((u % n : Nat) : Int) :=
    (Int.natCast_emod u n).symm
  have hhalf : ((n : Int) + 1) / 2 = (((n + 1) / 2 : Nat) : Int) := by
    norm_cast
  simp only [cresid, Int.bmod_def, hem, hhalf, Nat.cast_lt]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_of_nonpos (by omega), Nat.cast_sub (Nat.le_of_lt hmod)]
    omega

/-- The expression body shared by the three parsed `bmodAbs` definitions.
The argument names remain parameters so the source's spelling is preserved. -/
def bmodAbsBody (uName nName : String) : SExpr :=
  .iteCmp .lt (.mod (.var uName) (.var nName))
    (.fdiv (.add (.var nName) (.lit 1)) (.lit 2))
    (.mod (.var uName) (.var nName))
    (.sub (.var nName) (.mod (.var uName) (.var nName)))

/-- Evaluation of the source expression, under arbitrary surrounding context. -/
theorem evalF_bmodAbsBody (de : DefEnv) (fuel : Nat) (c : Ctx)
    (uName nName : String) (u n : Nat) (hn : 0 < n)
    (hu : c.lookupVar uName = (u : ℂ)) (hnv : c.lookupVar nName = (n : ℂ)) :
    SExpr.evalF de fuel c (bmodAbsBody uName nName) = (|cresid u n| : Int) := by
  have hm := evalF_mod_nat de fuel c (.var uName) (.var nName) u n hn
    (evalF_var_any de fuel c uName |>.trans hu)
    (evalF_var_any de fuel c nName |>.trans hnv)
  have hh := evalF_fdiv_nat de fuel c
    (.add (.var nName) (.lit 1)) (.lit 2) (n + 1) 2
    (evalF_add_nat de fuel c (.var nName) (.lit 1) n 1
      (evalF_var_any de fuel c nName |>.trans hnv) (evalF_lit_any de fuel c 1))
    (evalF_lit_any de fuel c 2)
  have hi : SExpr.evalF de fuel c (bmodAbsBody uName nName) =
    (if cmpHolds .lt
      (SExpr.evalF de fuel c (.mod (.var uName) (.var nName)))
      (SExpr.evalF de fuel c (.fdiv (.add (.var nName) (.lit 1)) (.lit 2)))
    then SExpr.evalF de fuel c (.mod (.var uName) (.var nName))
    else SExpr.evalF de fuel c (.sub (.var nName)
      (.mod (.var uName) (.var nName)))) := by
    simp [bmodAbsBody, SExpr.evalF]
  rw [hi, hm, hh, evalF_sub_any, evalF_var_any, hnv, hm]
  have habs := congrArg (fun z : Int => (z : ℂ)) (bmodAbs_nat_eq_abs_cresid u n hn)
  simpa [cmpHolds, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt u hn))] using! habs

/-- A call to a definition with this exact parsed body computes `abs(cresid)`.
The caller's variables, arrays, amplitudes, and registers are arbitrary. -/
theorem evalF_bmodAbs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (uName nName : String) (hne : nName ≠ uName) (U N : SExpr) (u n : Nat)
    (hn : 0 < n)
    (hfind : de.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := [uName, nName]
          second := []
          body := bmodAbsBody uName nName }))
    (hu : SExpr.evalF de fuel c U = (u : ℂ))
    (hnv : SExpr.evalF de fuel c N = (n : ℂ)) :
    SExpr.evalF de (fuel + 1) c (.app "bmodAbs" [U, N]) = (|cresid u n| : Int) := by
  rw [evalF_app_any de fuel c "bmodAbs" "bmodAbs" [U, N] _ hfind]
  apply evalF_bmodAbsBody de fuel _ uName nName u n hn
  · simp [Ctx.lookupVar, hu, hnv]
  · simp [Ctx.lookupVar, hu, hnv, Ne.symm hne]

/-- The integer arithmetic inequality is the existing analytic good-pair event. -/
theorem bmodAbs_goodPair_iff (m ℓ d j k : Nat) :
    (if (d * j + 2 ^ m * k) % 2 ^ (ℓ + m) < (2 ^ (ℓ + m) + 1) / 2
      then (d * j + 2 ^ m * k) % 2 ^ (ℓ + m)
      else 2 ^ (ℓ + m) - (d * j + 2 ^ m * k) % 2 ^ (ℓ + m)) ≤ 2 ^ (m - 2)
      ↔ EHGoodPair m ℓ d j k := by
  have hc := bmodAbs_nat_eq_abs_cresid (d * j + 2 ^ m * k) (2 ^ (ℓ + m))
    (by positivity)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
  unfold EHGoodPair
  rw [← hc]
  norm_cast

/-- The expanded source comparison denotes `EHGoodPair`, with each argument
evaluated at the fuel actually used by the existing function-call rule. -/
theorem holds_bmodAbs_goodPair_iff (de : DefEnv) (fuel : Nat) (c : Ctx)
    (uName nName : String) (hne : nName ≠ uName) (U N B : SExpr)
    (m ℓ d j k : Nat)
    (hfind : de.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := [uName, nName]
          second := []
          body := bmodAbsBody uName nName }))
    (hu : SExpr.evalF de fuel c U = ((d * j + 2 ^ m * k : Nat) : ℂ))
    (hn : SExpr.evalF de fuel c N = ((2 ^ (ℓ + m) : Nat) : ℂ))
    (hb : SExpr.evalF de (fuel + 1) c B = ((2 ^ (m - 2) : Nat) : ℂ)) :
    SProp'.holds de (fuel + 1) c (.cmp .le (.app "bmodAbs" [U, N]) B)
      ↔ EHGoodPair m ℓ d j k := by
  simp only [SProp'.holds, CmpOp.rel]
  rw [evalF_bmodAbs de fuel c uName nName hne U N _ _ (by positivity) hfind hu hn,
    hb, toI_intCast, toI_natCast]
  simp only [EHGoodPair, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Adding the source's nonzero first-word condition yields the analytic event
used by `NonzeroSuccess.eh_nonzero_good_event_ge_eighth`. -/
theorem holds_bmodAbs_nonzero_goodPair_iff (de : DefEnv) (fuel : Nat) (c : Ctx)
    (uName nName : String) (hne : nName ≠ uName) (U N B J : SExpr)
    (m ℓ d j k : Nat)
    (hfind : de.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := [uName, nName]
          second := []
          body := bmodAbsBody uName nName }))
    (hu : SExpr.evalF de fuel c U = ((d * j + 2 ^ m * k : Nat) : ℂ))
    (hn : SExpr.evalF de fuel c N = ((2 ^ (ℓ + m) : Nat) : ℂ))
    (hb : SExpr.evalF de (fuel + 1) c B = ((2 ^ (m - 2) : Nat) : ℂ))
    (hj : SExpr.evalF de (fuel + 1) c J = (j : ℂ)) :
    SProp'.holds de (fuel + 1) c
      (.and (.cmp .le (.app "bmodAbs" [U, N]) B) (.cmp .ne J (.lit 0)))
      ↔ EHGoodPair m ℓ d j k ∧ j ≠ 0 := by
  change (SProp'.holds de (fuel + 1) c (.cmp .le (.app "bmodAbs" [U, N]) B) ∧ _) ↔ _
  rw [holds_bmodAbs_goodPair_iff de fuel c uName nName hne U N B m ℓ d j k
    hfind hu hn hb]
  simp [SProp'.holds, CmpOp.rel, hj, evalF_lit_any, toI]

/-- The parser-expanded event shape. Only syntax is shared here; its meaning is
the existing `SProp'.holds` interpretation proved below. -/
def nonzeroGoodPairTest (M L D J K : SExpr) : SProp' :=
  .and
    (.cmp .le
      (.app "bmodAbs" [.add (.mul D J) (.mul (.pow (.lit 2) M) K),
        .pow (.lit 2) (.add L M)])
      (.pow (.lit 2) (.sub M (.lit 2))))
    (.cmp .ne J (.lit 0))

/-- The full expanded test is the analytic nonzero good-pair event. The only
fuel distinction is the shipped `.app` rule: its arguments consume one level. -/
theorem holds_nonzeroGoodPairTest_iff (de : DefEnv) (fuel : Nat) (c : Ctx)
    (uName nName : String) (hne : nName ≠ uName) (M L D J K : SExpr)
    (m ℓ d j k : Nat) (hm : 2 ≤ m)
    (hfind : de.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := [uName, nName]
          second := []
          body := bmodAbsBody uName nName }))
    (hM : SExpr.evalF de fuel c M = (m : ℂ))
    (hL : SExpr.evalF de fuel c L = (ℓ : ℂ))
    (hD : SExpr.evalF de fuel c D = (d : ℂ))
    (hJ : SExpr.evalF de fuel c J = (j : ℂ))
    (hK : SExpr.evalF de fuel c K = (k : ℂ))
    (hM' : SExpr.evalF de (fuel + 1) c M = (m : ℂ))
    (hJ' : SExpr.evalF de (fuel + 1) c J = (j : ℂ)) :
    SProp'.holds de (fuel + 1) c (nonzeroGoodPairTest M L D J K)
      ↔ EHGoodPair m ℓ d j k ∧ j ≠ 0 := by
  have evalTwo (fl : Nat) (E : SExpr) (e : Nat)
      (he : SExpr.evalF de fl c E = (e : ℂ)) :
      SExpr.evalF de fl c (.pow (.lit 2) E) = ((2 ^ e : Nat) : ℂ) := by
    rw [evalF_pow_any, evalF_lit_any, he, toI_natCast, zpow_natCast]
    norm_cast
  apply holds_bmodAbs_nonzero_goodPair_iff de fuel c uName nName hne _ _ _ J
    m ℓ d j k hfind
  · exact evalF_add_nat de fuel c _ _ _ _
      (evalF_mul_nat de fuel c D J d j hD hJ)
      (evalF_mul_nat de fuel c _ K (2 ^ m) k (evalTwo fuel M m hM) hK)
  · exact evalTwo fuel (.add L M) (ℓ + m)
      (evalF_add_nat de fuel c L M ℓ m hL hM)
  · exact evalTwo (fuel + 1) (.sub M (.lit 2)) (m - 2)
      (evalF_sub_nat de (fuel + 1) c M (.lit 2) m 2 hm hM'
        (evalF_lit_any de (fuel + 1) c 2))
  · exact hJ'

#verify_clean bmodAbs_nat_eq_abs_cresid
#verify_clean evalF_bmodAbsBody
#verify_clean evalF_bmodAbs
#verify_clean bmodAbs_goodPair_iff
#verify_clean holds_bmodAbs_goodPair_iff
#verify_clean holds_bmodAbs_nonzero_goodPair_iff
#verify_clean holds_nonzeroGoodPairTest_iff

end FormalRV.Shor.EkeraHastad.SourceEvent
