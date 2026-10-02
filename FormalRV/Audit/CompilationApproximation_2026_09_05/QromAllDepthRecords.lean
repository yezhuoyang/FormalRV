import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAllocation
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromPublicSupport
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthStage
import FormalRV.QParamSpecPPM.ClosedStageRealization
import FormalRV.QParamSpecPPM.AllocatorRecordAdmission

/-! Actual production target stages and fresh circuits with all-depth record certificates.
Public SSA and private freshness are derived; admission requires only explicit separation
and capacity arithmetic. Quantum equivalence and wire admission remain separate. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthRecords

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ToCirc ClosedQromData QromTargetParameters
open QromAllDepthScoping QromAllDepthAllocation
open ProductionDraft (Context)

structure Certificate (ctx : Context) (d : Nat) (p : Parameters) where
  target : ClosedProductionCompile.Stage ctx [lookup_target]
    (.call lookup_target.name p.args MapExpr.idM)
  stage_pin : ClosedProductionCompile.stage ctx [lookup_target]
    (.call lookup_target.name p.args MapExpr.idM) = some target
  circuit : Circ
  next : GExpr
  cmap : CMap
  allocation : allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) (.lit 0) [] target.out =
    some (circuit,next,cmap)
  ancilla_width : ∀ env ae, target.width.eval env ae = sites d (p.width.1.eval [] [])
  private_width : ∀ env ae, next.eval env ae = slots d (p.width.1.eval [] [])
  layout : ∀ start, closedE start = true → AllocatorRecordLayout.check start target.out = true
  public_records : ∀ env ae, SSAReservation.Within (p.cb.1.eval env ae) (2^d-1)
    (SSAReservation.writes .c env ae target.out)

theorem constructed (ctx : Context) (d : Nat) (p : Parameters)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf) :
    Nonempty (Certificate ctx d p) := by
  obtain ⟨out,width,h,hc,hw⟩ := scoping [lookup_target] (by simp) d ctx.tf p hn
    (.lit 0) [] rfl hf
  have cap := QromAllDepthAllocation.certificate [lookup_target] (by simp) d ctx.tf p hn
    (.lit 0) [] rfl hf out width h
  have pub := QromPublicSupport.certificate [lookup_target] (by simp) d ctx.tf p hn
    (.lit 0) [] rfl hf out width h
  have hs : ClosedBranchScoping.inlineCallsScoped [lookup_target] ctx.tf
      (.call lookup_target.name p.args MapExpr.idM) = some (out,width) := by
    simp [ClosedBranchScoping.inlineCallsScoped, h]
  let s : ClosedProductionCompile.Stage ctx [lookup_target]
      (.call lookup_target.name p.args MapExpr.idM) :=
    ⟨[lookup_target], .call lookup_target.name p.args MapExpr.idM, out, width,
      QromAllDepthStage.library ctx.policy, rfl, hs⟩
  obtain ⟨⟨c,next,map⟩, ha⟩ := Option.isSome_iff_exists.mp
    (cap.alloc ctx.ab ctx.mb ctx.ma (.lit 0) (.lit 0) [])
  refine ⟨⟨s,s.realized,c,next,map,ha,?_,?_,cap.layout,pub⟩⟩
  · intro env ae
    rw [closedE_eval width hc env ae]
    simpa [nexpr_eval] using hw
  · intro env ae
    rw [FreshRecordConsumption.from_zero _ _ _ _ _ _ _ ha, cap.width, slots_eq]

theorem Certificate.fresh {ctx : Context} {d : Nat} {p : Parameters}
    (cert : Certificate ctx d p) :
    toCircFresh ctx.ab ctx.mb ctx.ma cert.target.out = some cert.circuit := by
  simp [toCircFresh, cert.allocation]

theorem Certificate.private_shape {ctx : Context} {d : Nat} {p : Parameters}
    (cert : Certificate ctx d p) (hm : closedE ctx.mb = true) (env : VarEnv) (ae : ArrEnv) :
    ∃ privateRecords : List Nat,
      (CircuitRecordSSA.writes env ae cert.circuit).Perm
        (SSAReservation.writes .c env ae cert.target.out ++ privateRecords) ∧
      SSAReservation.Within (ctx.mb.eval env ae) (slots d (p.width.1.eval [] []))
        privateRecords := by
  have hl := AllocatorRecordLayout.check_sound _ _
    (cert.layout (.add ctx.mb (.lit 0)) (by simp [closedE, hm]))
  obtain ⟨xs,hp,hb⟩ := AllocatorRecordShape.allocated ctx.ab ctx.mb ctx.ma cert.target.out
    (.lit 0) (.lit 0) [] cert.circuit cert.next cert.cmap cert.allocation hl env ae
  have hw := FreshRecordConsumption.from_zero _ _ _ _ _ _ _ cert.allocation env ae
  rw [cert.private_width] at hw
  refine ⟨xs,hp,?_⟩
  simpa only [nexpr_eval, Nat.add_zero, ← hw] using hb

theorem Certificate.admitted {ctx : Context} {d : Nat} {p : Parameters}
    (cert : Certificate ctx d p) (hm : closedE ctx.mb = true)
    (env : VarEnv) (ae : ArrEnv) (capacity : Nat)
    (publicFit : p.cb.1.eval env ae + (2^d-1) ≤ ctx.mb.eval env ae)
    (privateFit : ctx.mb.eval env ae + slots d (p.width.1.eval [] []) ≤ capacity) :
    (CircuitRecordSSA.writes env ae cert.circuit).Nodup ∧
      ∀ r ∈ CircuitRecordSSA.writes env ae cert.circuit, r < capacity := by
  have hl := AllocatorRecordLayout.check_sound _ _
    (cert.layout (.add ctx.mb (.lit 0)) (by simp [closedE, hm]))
  have hp := cert.public_records env ae
  have pub : ∀ r ∈ SSAReservation.writes .c env ae cert.target.out, r < ctx.mb.eval env ae :=
    fun r hr ↦ (hp.2 r hr).2.trans_le publicFit
  refine ⟨AllocatorRecordAdmission.distinct ctx.ab ctx.mb ctx.ma (.lit 0) (.lit 0) []
      cert.target.out cert.circuit cert.next cert.cmap env ae cert.allocation hl hp.1 pub,
    AllocatorRecordAdmission.bounded ctx.ab ctx.mb ctx.ma (.lit 0) (.lit 0) []
      cert.target.out cert.circuit cert.next cert.cmap env ae capacity cert.allocation hl pub ?_⟩
  rwa [cert.private_width]

#verify_clean constructed
#verify_clean Certificate.fresh
#verify_clean Certificate.private_shape
#verify_clean Certificate.admitted

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthRecords
