import FormalRV.QParamSpecPPM.AllocatorRecordShape

/-! Record admission for any successful fresh allocation. Clients prove public-output SSA,
capture-safe layout and capacity on the PPM syntax. Private-record SSA is a theorem of the
allocator and requires no per-program proof about the expanded circuit. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatorRecordAdmission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open AllocatorRecordLayout AllocatorRecordShape SSAReservation

theorem distinct (ab mb ma off base : GExpr) (cm : CMap) (p : QParamPPMAST)
    (c : Circ) (next : GExpr) (cm' : CMap) (env : VarEnv) (ae : ArrEnv)
    (h : allocCircAt ab mb ma off base cm p = some (c,next,cm'))
    (layout : Layout (.add mb base) p)
    (publicSSA : (SSAReservation.writes .c env ae p).Nodup)
    (publicBound : ∀ r ∈ SSAReservation.writes .c env ae p, r < mb.eval env ae) :
    (CircuitRecordSSA.writes env ae c).Nodup := by
  obtain ⟨xs, hp, hb⟩ := allocated ab mb ma p off base cm c next cm' h layout env ae
  apply hp.nodup_iff.mpr
  apply List.nodup_append'.mpr
  refine ⟨publicSSA, hb.1, ?_⟩
  intro r hr hs
  have hx := (hb.2 r hs).1
  have hy := publicBound r hr
  omega

theorem bounded (ab mb ma off base : GExpr) (cm : CMap) (p : QParamPPMAST)
    (c : Circ) (next : GExpr) (cm' : CMap) (env : VarEnv) (ae : ArrEnv) (capacity : Nat)
    (h : allocCircAt ab mb ma off base cm p = some (c,next,cm'))
    (layout : Layout (.add mb base) p)
    (publicBound : ∀ r ∈ SSAReservation.writes .c env ae p, r < mb.eval env ae)
    (privateBound : mb.eval env ae + next.eval env ae ≤ capacity) :
    ∀ r ∈ CircuitRecordSSA.writes env ae c, r < capacity := by
  obtain ⟨xs, hp, hb⟩ := allocated ab mb ma p off base cm c next cm' h layout env ae
  have hw := FreshRecordConsumption.consumed ab mb ma off base cm p c next cm' h env ae
  intro r hr
  rcases List.mem_append.mp (hp.mem_iff.mp hr) with hr | hr
  · have hn := publicBound r hr
    omega
  · have hn := (hb.2 r hr).2
    omega

/-- The reusable zero-origin endpoint uses only the target's public resource row and the
actual allocator pin. Reset records are included in `mWidth`, hence in the capacity check. -/
theorem admitted (ab mb ma : GExpr) (p : QParamPPMAST) (c : Circ) (next : GExpr)
    (cm : CMap) (env : VarEnv) (ae : ArrEnv) (cb capacity : Nat)
    (h : allocCircAt ab mb ma (.lit 0) (.lit 0) [] p = some (c,next,cm))
    (layout : check (.add mb (.lit 0)) p = true)
    (publicSSA : SSAReservation.conditions .c env ae cb p)
    (publicBound : cb + (SSAReservation.width .c p).eval env ae ≤ mb.eval env ae)
    (privateBound : mb.eval env ae + (mWidth p).eval env ae ≤ capacity) :
    (CircuitRecordSSA.writes env ae c).Nodup ∧
      ∀ r ∈ CircuitRecordSSA.writes env ae c, r < capacity := by
  have hl := check_sound _ _ layout
  have hp := conditions_sound .c p env ae cb publicSSA
  have hpub : ∀ r ∈ SSAReservation.writes .c env ae p, r < mb.eval env ae :=
    fun r hr ↦ (hp.2 r hr).2.trans_le publicBound
  refine ⟨distinct ab mb ma (.lit 0) (.lit 0) [] p c next cm env ae h hl hp.1 hpub,
    bounded ab mb ma (.lit 0) (.lit 0) [] p c next cm env ae capacity h hl hpub ?_⟩
  rwa [FreshRecordConsumption.from_zero ab mb ma p c next cm h env ae]

#verify_clean distinct
#verify_clean bounded
#verify_clean admitted

end FormalRV.QParamSpecPPM.AllocatorRecordAdmission
