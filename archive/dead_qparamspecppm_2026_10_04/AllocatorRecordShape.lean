import FormalRV.QParamSpecPPM.AllocatorRecordLayout
import FormalRV.QParamSpecPPM.CircuitRecordSSA
import Mathlib.Data.List.Perm.Basic

/-! Actual fresh-allocation record shape. Public destinations are retained verbatim, while
all compiler-private measurements, including preparation resets, occupy a duplicate-free
reserved interval. The theorem follows the existing allocator, not a second interpreter. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatorRecordShape

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open AllocatorRecordLayout SSAReservation

private theorem writes_foldl {α : Type} (env : VarEnv) (ae : ArrEnv) (xs : List α)
    (f : α → Circ) (hn : ∀ x ∈ xs, CircuitRecordSSA.writes env ae (f x) = []) (c : Circ) :
    CircuitRecordSSA.writes env ae (xs.foldl (fun c x ↦ .seq c (f x)) c) =
      CircuitRecordSSA.writes env ae c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, ih (fun y hy ↦ hn y (List.mem_cons_of_mem x hy))]
      simp [CircuitRecordSSA.writes, hn x (List.mem_cons_self ..)]

theorem writes_frame (env : VarEnv) (ae : ArrEnv) (ab off : GExpr) (fs : List PFactorS) :
    CircuitRecordSSA.writes env ae (frameCirc ab off fs) = [] := by
  apply writes_foldl
  intro f _
  cases f.kind <;> rfl

theorem writes_measure (env : VarEnv) (ae : ArrEnv) (ab off ma r : GExpr)
    (fs : List PFactorS) :
    CircuitRecordSSA.writes env ae (measPCircAtWire ab off ma fs r) = [r.eval env ae] := by
  unfold measPCircAtWire
  simp only [CircuitRecordSSA.writes]
  rw [writes_foldl, writes_foldl, writes_foldl, writes_foldl]
  · rfl
  all_goals intro f _
  all_goals first | rfl | cases f.2 <;> rfl

/-- Split actual records into unchanged public writes and fresh private writes. Permutation
is used only to collect the namespaces; traversal order in each loop is retained. -/
def Shape (env : VarEnv) (ae : ArrEnv) (p : QParamPPMAST) (c : Circ)
    (start : Nat) : Prop :=
  ∃ privateRecords : List Nat,
    (CircuitRecordSSA.writes env ae c).Perm
      (SSAReservation.writes .c env ae p ++ privateRecords) ∧
    Within start ((mWidth p).eval env ae) privateRecords

private theorem append_perm (a b c d : List Nat) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a

theorem shape_app (env : VarEnv) (ae : ArrEnv) (a b : QParamPPMAST) (ca cb : Circ)
    (start : Nat) (ha : Shape env ae a ca start)
    (hb : Shape env ae b cb (start+(mWidth a).eval env ae)) :
    Shape env ae (.app a b) (.seq ca cb) start := by
  obtain ⟨xs, hx, hxb⟩ := ha
  obtain ⟨ys, hy, hyb⟩ := hb
  refine ⟨xs++ys, (hx.append hy).trans (append_perm _ _ _ _), within_append hxb hyb⟩

theorem shape_ite (env : VarEnv) (ae : ArrEnv) (g : GPred) (a b : QParamPPMAST)
    (ca cb : Circ) (start : Nat) (ha : Shape env ae a ca start)
    (hb : Shape env ae b cb (start+(mWidth a).eval env ae)) :
    Shape env ae (.ite g a b) (.ite g ca cb) start := shape_app env ae a b ca cb start ha hb

theorem gather (order : List Nat) (n pitch start : Nat) (unique : order.Nodup)
    (bound : ∀ k ∈ order, k < n) (actual publicRecords : Nat → List Nat)
    (h : ∀ k ∈ order, ∃ xs, (actual k).Perm (publicRecords k ++ xs) ∧
      Within (start+k*pitch) pitch xs) :
    ∃ xs, (order.flatMap actual).Perm (order.flatMap publicRecords ++ xs) ∧
      Within start (n*pitch) xs := by
  classical
  let privateAt k := if hk : k ∈ order then Classical.choose (h k hk) else []
  have hp k (hk : k ∈ order) :
      (actual k).Perm (publicRecords k ++ privateAt k) ∧
        Within (start+k*pitch) pitch (privateAt k) := by
    simpa only [privateAt, dif_pos hk] using Classical.choose_spec (h k hk)
  refine ⟨order.flatMap privateAt, ?_, within_iterations start pitch n order unique bound
    privateAt (fun k hk ↦ (hp k hk).2)⟩
  exact (List.Perm.flatMap_left order (fun k hk ↦ (hp k hk).1)).trans
    (List.flatMap_append_perm order publicRecords privateAt).symm

theorem allocated (ab mb ma : GExpr) (p : QParamPPMAST)
    (off base : GExpr) (cm : CMap) (c : Circ) (next : GExpr) (cm' : CMap)
    (h : allocCircAt ab mb ma off base cm p = some (c,next,cm'))
    (hl : Layout (.add mb base) p) (env : VarEnv) (ae : ArrEnv) :
    Shape env ae p c (mb.eval env ae + base.eval env ae) := by
  induction p generalizing off base cm c next cm' env with
  | app a b iha ihb =>
      obtain ⟨ca, mid, middle, cb, ha, hb, rfl⟩ :=
        (AllocatorStructure.alloc_app_some_iff ab mb ma off base cm a b c next cm').mp h
      have he env ae := FreshRecordConsumption.consumed ab mb ma off base cm a ca mid middle
        ha env ae
      have hbl : Layout (.add mb mid) b :=
        hl.2.congr b (fun e a ↦ by simp only [nexpr_eval, he, Nat.add_assoc])
      have hs := ihb off mid middle cb next cm' hb hbl env
      rw [he, ← Nat.add_assoc] at hs
      exact shape_app env ae a b ca cb _ (iha off base cm ca mid middle ha hl.1 env) hs
  | embed offset p ih => exact ih (.add off offset) base cm c next cm' h hl env
  | cond guard p ih =>
      simp only [allocCircAt] at h
      split at h
      · contradiction
      · obtain ⟨⟨body, last, map⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact ih off base cm body last map hb hl env
  | ite guard a b iha ihb =>
      simp only [allocCircAt] at h
      split at h
      · contradiction
      · rename_i ca mid middle ha
        obtain ⟨⟨cb, last, map⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        have he env ae := FreshRecordConsumption.consumed ab mb ma off base cm a ca mid middle
          ha env ae
        have hbl : Layout (.add mb mid) b :=
          hl.2.congr b (fun e a ↦ by simp only [nexpr_eval, he, Nat.add_assoc])
        have hs := ihb off mid cm cb last map hb hbl env
        rw [he, ← Nat.add_assoc] at hs
        exact shape_ite env ae guard a b ca cb _
          (iha off base cm ca mid middle ha hl.1 env) hs
  | forRange v lo hi p ih | forRangeH v lo hi p ih =>
      simp only [allocCircAt] at h
      split at h
      · contradiction
      · rename_i hcheck
        have hc : recordLayoutOK v hi p = true := by simpa using hcheck
        obtain ⟨⟨body, last, map⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        have hp := invariant_of_not_free _ _ (recordPitch_not_free hc)
        have hbl : Layout (.add mb
            (.add base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p))))) p :=
          hl.2.2.congr p (fun e a ↦ by simp only [nexpr_eval, Nat.add_assoc])
        apply gather (List.range (hi.eval env ae-lo.eval env ae)) _ _ _ List.nodup_range
          (fun k hk ↦ List.mem_range.mp hk)
        intro k hk
        have hk' := List.mem_range.mp hk
        obtain ⟨xs, hx, hxb⟩ := ih _ _ cm body last map hb hbl ((v,lo.eval env ae+k)::env)
        refine ⟨xs, hx, ?_⟩
        have hwidth := recordPitch_bound hc env ae (lo.eval env ae+k) (by omega)
        have hstart := hl.1 env ae (lo.eval env ae+k)
        have hlo := hl.2.1 env ae (lo.eval env ae+k)
        have hpi := hp env ae (lo.eval env ae+k)
        simp only [nexpr_eval] at hstart
        simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, ↓reduceIte,
          Option.map_some, Option.getD_some] at hxb
        rw [hlo, hpi] at hxb
        rw [Nat.add_sub_cancel_left, ← Nat.add_assoc, hstart] at hxb
        exact within_weaken hxb hwidth
  | forRangeDown v hi p ih =>
      simp only [allocCircAt] at h
      split at h
      · contradiction
      · rename_i hcheck
        have hc : recordLayoutOK v hi p = true := by simpa using hcheck
        obtain ⟨⟨body, last, map⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        have hp := invariant_of_not_free _ _ (recordPitch_not_free hc)
        have hbl : Layout (.add mb
            (.add base (.mul (.var v) (recordPitch v hi (mWidth p))))) p :=
          hl.2.congr p (fun e a ↦ by simp only [nexpr_eval, Nat.add_assoc])
        apply gather (List.range (hi.eval env ae)).reverse _ _ _
          (List.nodup_reverse.mpr List.nodup_range)
          (fun k hk ↦ List.mem_range.mp (List.mem_reverse.mp hk))
        intro k hk
        have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
        obtain ⟨xs, hx, hxb⟩ := ih _ _ cm body last map hb hbl ((v,k)::env)
        refine ⟨xs, hx, ?_⟩
        have hwidth := recordPitch_bound hc env ae k hk'
        have hstart := hl.1 env ae k
        have hpi := hp env ae k
        simp only [nexpr_eval] at hstart
        simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, ↓reduceIte,
          Option.map_some, Option.getD_some] at hxb
        rw [hpi, ← Nat.add_assoc, hstart] at hxb
        exact within_weaken hxb hwidth
  | nop =>
      cases Option.some.inj h
      exact ⟨[], .refl _, by simp [Within]⟩
  | gate g =>
      cases Option.some.inj h
      cases g <;> exact ⟨[], .refl _, by simp [Within]⟩
  | meas q r =>
      cases Option.some.inj h
      exact ⟨[], .refl _, by simp [Within]⟩
  | frameP fs =>
      cases Option.some.inj h
      refine ⟨[], ?_, by simp [Within]⟩
      simpa [Shape, SSAReservation.writes, SSAReservation.destination, writes_frame]
        using List.Perm.refl ([] : List Nat)
  | measP fs dst =>
      cases dst with
      | mk idx reg =>
        cases reg <;> cases Option.some.inj h
        · refine ⟨[], ?_, by simp [Within]⟩
          simpa [SSAReservation.writes, SSAReservation.destination, measPCirc, recOf,
            writes_measure] using List.Perm.refl [idx.eval env ae]
        · refine ⟨[mb.eval env ae+base.eval env ae], ?_, ?_⟩
          · simp [SSAReservation.writes, SSAReservation.destination, writes_measure, nexpr_eval]
          · simp [Within, mWidth, nexpr_eval]
  | prepMagic sp a =>
      cases sp <;> simp only [allocCircAt, prepCirc, Option.map_some, Option.map_none] at h
      all_goals try contradiction
      all_goals cases Option.some.inj h
      all_goals refine ⟨[mb.eval env ae+base.eval env ae], ?_, ?_⟩
      all_goals simp [CircuitRecordSSA.writes, Circ.mzInto, tGate, sGate, tdgGate, zGate,
        sdgGate, SSAReservation.writes, SSAReservation.destination, Within, mWidth, nexpr_eval]
  | rot _ | ppmRot _ _ _ _ _ _ _ _ | frameC _ | call _ _ _ => simp [allocCircAt] at h

#verify_clean writes_frame
#verify_clean writes_measure
#verify_clean shape_app
#verify_clean shape_ite
#verify_clean gather
#verify_clean allocated

end FormalRV.QParamSpecPPM.AllocatorRecordShape
