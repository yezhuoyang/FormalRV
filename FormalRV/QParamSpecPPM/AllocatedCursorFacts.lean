import FormalRV.QParamSpecPPM.RecordAllocationCapsule
import FormalRV.QParamSpecPPM.ContextualAllocation

/-! Cursor facts extracted from successful allocation. These let a recursive quantum
certificate pass the real returned cursor to its next child, without expanding its circuit.
Closedness is syntactic; the width equation includes private preparation/reset records. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatedCursorFacts

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc

theorem closed (ab mb ma off base : GExpr) (cm : CMap) (p : QParamPPMAST)
    (c : Circ) (next : GExpr) (cm' : CMap)
    (h : allocCircAt ab mb ma off base cm p = some (c,next,cm')) :
    closedE next = (closedE base && closedE (mWidth p)) := by
  induction p generalizing off base cm c next cm' with
  | app a b iha ihb =>
      obtain ⟨ca,mid,middle,cb,ha,hb,rfl⟩ :=
        (AllocatorStructure.alloc_app_some_iff ab mb ma off base cm a b c next cm').mp h
      rw [ihb off mid middle cb next cm' hb, iha off base cm ca mid middle ha]
      simp [mWidth, closedE, Bool.and_assoc]
  | embed off' p ih => exact ih (.add off off') base cm c next cm' h
  | cond cs p ih =>
      simp only [allocCircAt] at h
      split at h
      · contradiction
      · obtain ⟨⟨body,last,map⟩,hb,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact ih off base cm body last map hb
  | ite guard a b iha ihb =>
      simp only [allocCircAt] at h
      split at h
      · contradiction
      · rename_i ca mid middle ha
        obtain ⟨⟨cb,last,map⟩,hb,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rw [ihb off mid cm cb last map hb, iha off base cm ca mid middle ha]
        simp [mWidth, closedE, Bool.and_assoc]
  | forRange v lo hi p ih | forRangeH v lo hi p ih | forRangeDown v hi p ih =>
      simp only [allocCircAt] at h
      split at h
      · contradiction
      · obtain ⟨⟨body,last,map⟩,hb,he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rfl
  | prepMagic sp a =>
      obtain ⟨body,hb,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rfl
  | measP fs dst =>
      cases dst with
      | mk idx reg =>
          cases reg <;> simp_all [allocCircAt, mWidth, closedE]
          rw [← h.2.1]
          simp [closedE]
  | nop | gate _ | meas _ _ | frameP _ =>
      simp_all [allocCircAt, mWidth, closedE]
  | rot _ | ppmRot _ _ _ _ _ _ _ _ | frameC _ | call _ _ _ => simp [allocCircAt] at h
  | parityC v n s q dst =>
      obtain ⟨sidx, sreg⟩ := s
      obtain ⟨didx, dreg⟩ := dst
      cases sreg <;> cases dreg <;> simp only [allocCircAt, reduceCtorEq] at h
      split at h
      · cases h; simp [mWidth, closedE]
      · simp at h

#verify_clean closed

end FormalRV.QParamSpecPPM.AllocatedCursorFacts

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

theorem AllocatedAs.cursor {cfg : Placement} {before after : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim} {n : Nat}
    (h : AllocatedAs cfg before after ae dim env p C)
    (hc : RecordAllocationCapsule.Capsule p n) (hb : closedE before.base = true) :
    closedE after.base = true ∧
      ∀ e a, after.base.eval e a = before.base.eval e a + n := by
  obtain ⟨c,actual,ha,hd,he⟩ := h
  refine ⟨?_, ?_⟩
  · rw [AllocatedCursorFacts.closed _ _ _ _ _ _ _ _ _ _ ha, hb, hc.closed]
    rfl
  · intro e a
    rw [FreshRecordConsumption.consumed _ _ _ _ _ _ _ _ _ _ ha e a, hc.width]

#verify_clean AllocatedAs.cursor

end FormalRV.QParamSpecPPM.ContextualAllocation
