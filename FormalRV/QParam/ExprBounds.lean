import FormalRV.QParam.EmbedIsAMap
import FormalRV.Verifier.ProofGate

/-!
# Conservative loop-binder bounds for parameter expressions

This module gives conservative bounds for the existing natural-valued parameter expressions.
`upperBound` eliminates one loop binder by a ceiling over the iterations `k < hi`, preserving every
independent expression verbatim (`upperBound_of_not_free`); a successful bound does not mention the
binder (`upperBound_not_free`) and bounds every iteration (`upperBound_spec`, `upperBound_eval_le`).
The evaluation theorem uses the existing `GExpr.eval`. The module does not define circuit semantics
or certify a resource allocator.
-/

set_option autoImplicit false

namespace FormalRV.QParam.ExprBounds

open FormalRV.QParam.GateLang

/-- Ensure a positive power base without increasing an already positive base. -/
private def positive (e : GExpr) : GExpr := .ifLt e (.lit 1) (.lit 1) e

/-- Eliminate `v` by a conservative ceiling on iterations `k < hi`.
Independent expressions are unchanged. A dependent expression is refused if
embedding `hi` would capture `v`, or if it requires bounding an indexed read.
Natural subtraction, division, and remainder are all bounded by their left
operand, including the existing total division-by-zero convention. -/
def upperBound (v : String) (hi e : GExpr) : Option GExpr :=
  if v ∉ e.freeVars [] then some e
  else if v ∈ hi.freeVars [] then none
  else
    match e with
    | .var _ => some hi
    | .lit _ => some e
    | .add a b => do
        let ua ← upperBound v hi a
        let ub ← upperBound v hi b
        pure (.add ua ub)
    | .mul a b => do
        let ua ← upperBound v hi a
        let ub ← upperBound v hi b
        pure (.mul ua ub)
    | .sub a _ | .div a _ | .mod a _ => upperBound v hi a
    | .pow a b => do
        let ua ← upperBound v hi a
        let ub ← upperBound v hi b
        pure (.pow (positive ua) ub)
    | .ifLt _ _ a b => do
        let ua ← upperBound v hi a
        let ub ← upperBound v hi b
        pure (.add ua ub)
    | .idx _ _ | .tableMax _ _ | .recBand _ _ _ => none

private theorem positive_eval (e : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    e.eval env aenv ≤ (positive e).eval env aenv ∧
      0 < (positive e).eval env aenv := by
  simp only [positive, nexpr_eval]
  by_cases h : Core.Symbolic.NExpr.eval env aenv e < 1
  · simp only [h, ite_true]
    omega
  · simp only [h, ite_false]
    omega

/-- A successful ceiling is independent of the loop binder and bounds every
iteration in the original environment, with all other parameters left symbolic. -/
theorem upperBound_spec {v : String} {hi e ub : GExpr}
    (h : upperBound v hi e = some ub) :
    v ∉ ub.freeVars [] ∧
      ∀ (env : VarEnv) (aenv : ArrEnv) (k : Nat), k < hi.eval env aenv →
        e.eval ((v, k) :: env) aenv ≤ ub.eval env aenv := by
  rw [upperBound.eq_def] at h
  split at h
  · rename_i hfree
    cases Option.some.inj h
    refine ⟨hfree, ?_⟩
    intro env aenv k _
    exact (EmbedMap.eval_cons_notFree e v k env aenv hfree).le
  · rename_i hdep
    split at h
    · cases h
    · rename_i hhi
      cases e with
      | var w =>
        have hw : v = w := by simpa [FormalRV.Core.Symbolic.NExpr.freeVars] using hdep
        subst w
        cases Option.some.inj h
        refine ⟨hhi, ?_⟩
        intro env aenv k hk
        simpa [nexpr_eval] using hk.le
      | lit n => simp [FormalRV.Core.Symbolic.NExpr.freeVars] at hdep
      | add a b =>
        rcases ha : upperBound v hi a with _ | ua
        · simp [ha] at h
        rcases hb : upperBound v hi b with _ | ub'
        · simp [ha, hb] at h
        simp [ha, hb] at h
        cases h
        obtain ⟨hfa, hea⟩ := upperBound_spec ha
        obtain ⟨hfb, heb⟩ := upperBound_spec hb
        refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, hfa, hfb], ?_⟩
        intro env aenv k hk
        exact Nat.add_le_add (hea env aenv k hk) (heb env aenv k hk)
      | mul a b =>
        rcases ha : upperBound v hi a with _ | ua
        · simp [ha] at h
        rcases hb : upperBound v hi b with _ | ub'
        · simp [ha, hb] at h
        simp [ha, hb] at h
        cases h
        obtain ⟨hfa, hea⟩ := upperBound_spec ha
        obtain ⟨hfb, heb⟩ := upperBound_spec hb
        refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, hfa, hfb], ?_⟩
        intro env aenv k hk
        exact Nat.mul_le_mul (hea env aenv k hk) (heb env aenv k hk)
      | sub a b =>
        obtain ⟨hf, he⟩ := upperBound_spec h
        refine ⟨hf, ?_⟩
        intro env aenv k hk
        exact (Nat.sub_le _ _).trans (he env aenv k hk)
      | div a b =>
        obtain ⟨hf, he⟩ := upperBound_spec h
        refine ⟨hf, ?_⟩
        intro env aenv k hk
        exact (Nat.div_le_self _ _).trans (he env aenv k hk)
      | mod a b =>
        obtain ⟨hf, he⟩ := upperBound_spec h
        refine ⟨hf, ?_⟩
        intro env aenv k hk
        exact (Nat.mod_le _ _).trans (he env aenv k hk)
      | pow a b =>
        rcases ha : upperBound v hi a with _ | ua
        · simp [ha] at h
        rcases hb : upperBound v hi b with _ | ub'
        · simp [ha, hb] at h
        simp [ha, hb] at h
        cases h
        obtain ⟨hfa, hea⟩ := upperBound_spec ha
        obtain ⟨hfb, heb⟩ := upperBound_spec hb
        refine ⟨by simp [positive, FormalRV.Core.Symbolic.NExpr.freeVars, hfa, hfb], ?_⟩
        intro env aenv k hk
        have hp := positive_eval ua env aenv
        exact (Nat.pow_le_pow_left ((hea env aenv k hk).trans hp.1) _).trans
          (Nat.pow_le_pow_right hp.2 (heb env aenv k hk))
      | ifLt x y a b =>
        rcases ha : upperBound v hi a with _ | ua
        · simp [ha] at h
        rcases hb : upperBound v hi b with _ | ub'
        · simp [ha, hb] at h
        simp [ha, hb] at h
        cases h
        obtain ⟨hfa, hea⟩ := upperBound_spec ha
        obtain ⟨hfb, heb⟩ := upperBound_spec hb
        refine ⟨by simp [FormalRV.Core.Symbolic.NExpr.freeVars, hfa, hfb], ?_⟩
        intro env aenv k hk
        simp only [nexpr_eval]
        split
        · exact (hea env aenv k hk).trans (Nat.le_add_right _ _)
        · exact (heb env aenv k hk).trans (Nat.le_add_left _ _)
      | idx name i => cases h
      | tableMax name i => cases h
      | recBand lo high stride => cases h
termination_by e

/-- No occurrence of the eliminated binder survives successful bound construction. -/
theorem upperBound_not_free {v : String} {hi e ub : GExpr}
    (h : upperBound v hi e = some ub) : v ∉ ub.freeVars [] :=
  (upperBound_spec h).1

/-- The source expression at a loop iteration is bounded by the returned expression
evaluated outside the loop binding. -/
theorem upperBound_eval_le {v : String} {hi e ub : GExpr}
    (h : upperBound v hi e = some ub) (env : VarEnv) (aenv : ArrEnv) (k : Nat)
    (hk : k < hi.eval env aenv) :
    e.eval ((v, k) :: env) aenv ≤ ub.eval env aenv :=
  (upperBound_spec h).2 env aenv k hk

/-- Existing uniform layouts retain their exact symbolic expression. -/
theorem upperBound_of_not_free (v : String) (hi e : GExpr) (h : v ∉ e.freeVars []) :
    upperBound v hi e = some e := by rw [upperBound.eq_def, ite_eq_left h]

example : upperBound "i" (.lit 2) (.div (.lit 1) (.var "i")) = some (.lit 1) := by
  decide

example : upperBound "i" (.var "i") (.var "i") = none := by decide

example : upperBound "i" (.lit 2) (.idx "T" (.var "i")) = none := by decide

#verify_clean upperBound_spec
#verify_clean upperBound_not_free
#verify_clean upperBound_eval_le
#verify_clean upperBound_of_not_free

end FormalRV.QParam.ExprBounds
