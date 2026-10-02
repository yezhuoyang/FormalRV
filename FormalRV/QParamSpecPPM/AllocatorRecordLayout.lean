import FormalRV.QParamSpecPPM.FreshRecordConsumption

/-! Capture checks for the fresh record allocator. These are expression equalities at loop
boundaries, not assumptions of record uniqueness. Sequential starts use the allocator's
proved consumption equation, so clients never inspect its expanded circuit. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatorRecordLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc

def Invariant (e : GExpr) (v : String) : Prop :=
  ∀ env ae k, e.eval ((v,k)::env) ae = e.eval env ae

def Layout (start : GExpr) : QParamPPMAST → Prop
  | .app a b | .ite _ a b => Layout start a ∧ Layout (.add start (mWidth a)) b
  | .cond _ b | .embed _ b => Layout start b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      Invariant start v ∧ Invariant lo v ∧
        Layout (.add start (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth b)))) b
  | .forRangeDown v hi b => Invariant start v ∧
      Layout (.add start (.mul (.var v) (recordPitch v hi (mWidth b)))) b
  | _ => True

theorem invariant_of_not_free (e : GExpr) (v : String) (h : v ∉ e.freeVars []) :
    Invariant e v := fun env ae k ↦ FormalRV.QParam.EmbedMap.eval_cons_notFree e v k env ae h

theorem Layout.congr {a b : GExpr} (p : QParamPPMAST)
    (he : ∀ env ae, a.eval env ae = b.eval env ae) (h : Layout a p) : Layout b p := by
  induction p generalizing a b with
  | app x y ihx ihy | ite guard x y ihx ihy =>
      exact ⟨ihx he h.1, ihy (fun env ae ↦ by simp only [nexpr_eval, he]) h.2⟩
  | cond guard p ih | embed off p ih => exact ih he h
  | forRange v lo hi p ih | forRangeH v lo hi p ih =>
      refine ⟨?_, h.2.1, ih (fun env ae ↦ by simp only [nexpr_eval, he]) h.2.2⟩
      intro env ae k
      rw [← he, ← he]
      exact h.1 env ae k
  | forRangeDown v hi p ih =>
      refine ⟨?_, ih (fun env ae ↦ by simp only [nexpr_eval, he]) h.2⟩
      intro env ae k
      rw [← he, ← he]
      exact h.1 env ae k
  | _ => trivial

def check (start : GExpr) : QParamPPMAST → Bool
  | .app a b | .ite _ a b => check start a && check (.add start (mWidth a)) b
  | .cond _ b | .embed _ b => check start b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      decide (v ∉ start.freeVars []) && decide (v ∉ lo.freeVars []) &&
        check (.add start (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth b)))) b
  | .forRangeDown v hi b => decide (v ∉ start.freeVars []) &&
      check (.add start (.mul (.var v) (recordPitch v hi (mWidth b)))) b
  | _ => true

theorem check_sound (start : GExpr) (p : QParamPPMAST) (h : check start p = true) :
    Layout start p := by
  induction p generalizing start with
  | app a b iha ihb | ite guard a b iha ihb =>
      simp only [check, Bool.and_eq_true] at h
      exact ⟨iha _ h.1, ihb _ h.2⟩
  | cond guard p ih | embed off p ih => exact ih _ h
  | forRange v lo hi p ih | forRangeH v lo hi p ih =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨invariant_of_not_free _ _ h.1.1, invariant_of_not_free _ _ h.1.2, ih _ h.2⟩
  | forRangeDown v hi p ih =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨invariant_of_not_free _ _ h.1, ih _ h.2⟩
  | _ => trivial

#verify_clean invariant_of_not_free
#verify_clean Layout.congr
#verify_clean check_sound

end FormalRV.QParamSpecPPM.AllocatorRecordLayout
