import FormalRV.QParamSpecPPM.AllocatorStructure

/-! A capacity equation for the actual fresh allocator, including its private reset records.
It applies after any successful call scoping, independently of local measurement names.
This is a reservation theorem; definite assignment and namespace separation are separate. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.FreshRecordConsumption

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc

theorem consumed (ab mb ma off base : GExpr) (cm : CMap) (p : QParamPPMAST)
    (c : Circ) (next : GExpr) (cm' : CMap)
    (h : allocCircAt ab mb ma off base cm p = some (c, next, cm'))
    (env : VarEnv) (ae : ArrEnv) :
    next.eval env ae = base.eval env ae + (mWidth p).eval env ae := by
  induction p generalizing off base cm c next cm' with
  | app a b iha ihb =>
    obtain ⟨ca, mid, middle, cb, ha, hb, rfl⟩ :=
      (AllocatorStructure.alloc_app_some_iff ab mb ma off base cm a b c next cm').mp h
    rw [ihb off mid middle cb next cm' hb, iha off base cm ca mid middle ha]
    simp [mWidth, nexpr_eval, Nat.add_assoc]
  | embed off' p ih => exact ih (.add off off') base cm c next cm' h
  | cond cs p ih =>
    simp only [allocCircAt] at h
    split at h
    · contradiction
    · obtain ⟨⟨body, last, map⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ih off base cm body last map hb
  | ite guard a b iha ihb =>
    simp only [allocCircAt] at h
    split at h
    · contradiction
    · rename_i ca mid middle ha
      obtain ⟨⟨cb, last, map⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rw [ihb off mid cm cb last map hb, iha off base cm ca mid middle ha]
      simp [mWidth, nexpr_eval, Nat.add_assoc]
  | forRange v lo hi p ih | forRangeH v lo hi p ih | forRangeDown v hi p ih =>
    simp only [allocCircAt] at h
    split at h
    · contradiction
    · obtain ⟨⟨body, last, map⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rfl
  | prepMagic sp a =>
    obtain ⟨body, hb, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    rfl
  | measP fs dst =>
    cases dst with
    | mk idx reg =>
      cases reg <;>
        simp_all [allocCircAt, mWidth, nexpr_eval]
      rw [← h.2.1]
      rfl
  | nop | gate _ | meas _ _ | frameP _ =>
    simp_all [allocCircAt, mWidth, nexpr_eval]
  | parityC v n s q dst =>
    obtain ⟨sidx, sreg⟩ := s
    obtain ⟨didx, dreg⟩ := dst
    cases sreg <;> cases dreg <;> simp only [allocCircAt, reduceCtorEq] at h
    split at h
    · cases h; simp [mWidth, nexpr_eval]
    · simp at h
  | rot _ | ppmRot _ _ _ _ _ _ _ _ | frameC _ | call _ _ _ => simp [allocCircAt] at h

theorem from_zero (ab mb ma : GExpr) (p : QParamPPMAST) (c : Circ)
    (next : GExpr) (cm : CMap)
    (h : allocCircAt ab mb ma (.lit 0) (.lit 0) [] p = some (c, next, cm))
    (env : VarEnv) (ae : ArrEnv) : next.eval env ae = (mWidth p).eval env ae := by
  simpa [nexpr_eval] using consumed ab mb ma (.lit 0) (.lit 0) [] p c next cm h env ae

theorem capacity_iff (ab mb ma : GExpr) (p : QParamPPMAST) (c : Circ)
    (next : GExpr) (cm : CMap)
    (h : allocCircAt ab mb ma (.lit 0) (.lit 0) [] p = some (c, next, cm))
    (env : VarEnv) (ae : ArrEnv) (capacity : Nat) :
    mb.eval env ae + next.eval env ae ≤ capacity ↔
      mb.eval env ae + (mWidth p).eval env ae ≤ capacity := by
  rw [from_zero ab mb ma p c next cm h env ae]

#verify_clean consumed
#verify_clean from_zero
#verify_clean capacity_iff

end FormalRV.QParamSpecPPM.FreshRecordConsumption
