import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerData
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAccess
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAncillas
import FormalRV.QParamSpecPPM.ScopedExecutionAdmission

/-! All-depth resource and definite-assignment certificates through the actual saved
coherent wrapper and root. Neither successful allocation nor a resource premise is assumed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerResources

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedExecutionAdmission QromTargetParameters QromSourceCallFacts
open QromAllDepthScoping QromAllDepthAllocation ClosedQromData LookupCallerData

theorem coherent (tf d : Nat) (p : Parameters) (hd : value p.depth = d)
    (hf : 95*d+512 ≤ tf) :
    ∃ out width, ClosedBranchScoping.inlineAt targets (tf+1) (.lit 0) []
      (.call coherent_target.name (args p) MapExpr.idM) = some (out,width,[]) ∧
      (∀ env ae, Resources out env ae (value p.cb) (2^d-1)
        (sites d (value p.width)) (slots d (value p.width))) ∧
      ∀ env ae, width.eval env ae = sites d (value p.width) := by
  obtain ⟨out,width,ho,hc,hw⟩ := QromAllDepthScoping.scoping targets target_lookup d tf
    (segment p) hd (.lit 0) [] rfl hf
  have alloc := QromAllDepthAllocation.certificate targets target_lookup d tf
    (segment p) hd (.lit 0) [] rfl hf out width ho
  have pub := QromPublicSupport.certificate targets target_lookup d tf
    (segment p) hd (.lit 0) [] rfl hf out width ho
  have anc := QromAllDepthAncillas.certificate targets target_lookup d tf
    (segment p) hd (.lit 0) [] rfl hf out width ho
  have access := QromAllDepthAccess.certificate targets target_lookup d tf
    (segment p) hd (.lit 0) [] rfl hf out width ho
  refine ⟨out,width,?_,?_,?_⟩
  · apply ClosedBranchScoping.call_id targets tf (.lit 0) width [] []
      coherent_target.name (args p) coherent_target out target_coherent rfl
    change ClosedBranchScoping.inlineAt targets tf (.lit 0) []
      (coherent_target.body.substEWithAvoid [] (coherent_target.params.zip (args p))) = _
    rw [target_body]
    exact ho
  · intro env ae
    refine ⟨?_,?_,anc env ae,access env ae⟩
    · simpa only [slots_eq] using alloc
    · simpa only [eval_index] using pub env ae
  · intro env ae
    rw [closedE_eval width hc env ae]
    simpa only [nexpr_eval,Nat.zero_add] using hw

theorem constructed (tf d : Nat) (p : Parameters) (hd : value p.depth = d)
    (hf : 95*d+512 ≤ tf) :
    ∃ out width, ClosedBranchScoping.inlineCallsScoped targets (tf+2)
      (rootTarget.substEWithAvoid [] p.sigma) = some (out,width) ∧
      (∀ env ae, Resources out env ae (value (rootParameters p).cb) (2^d-1)
        (sites d (value p.width)) (slots d (value p.width))) ∧
      ∀ env ae, width.eval env ae = sites d (value p.width) := by
  obtain ⟨out,width,ho,hr,hw⟩ := coherent tf d (rootParameters p) hd hf
  refine ⟨.app (.frameP [⟨p.ctl.1,.x,.q⟩]) out,width,?_,?_,hw⟩
  · rw [root_target]
    unfold ClosedBranchScoping.inlineCallsScoped
    have hx : ClosedBranchScoping.inlineAt targets (tf+1) (.lit 0) []
        (.frameP [⟨p.ctl.1,.x,.q⟩]) = some (.frameP [⟨p.ctl.1,.x,.q⟩],.lit 0,[]) := rfl
    rw [ClosedBranchScoping.app targets (tf+1) (.lit 0) (.lit 0) width [] [] []
      _ _ _ _ hx ho]
    rfl
  · intro env ae
    exact (hr env ae).data_frame p.ctl.1 .x (ClosedIndexArrays.closed _ p.ctl.2)

theorem program (tf d : Nat) (p : Parameters) (hd : value p.depth = d)
    (hf : 95*d+512 ≤ tf) (out : QParamPPMAST) (width : GExpr)
    (ho : ClosedBranchScoping.inlineCallsScoped targets (tf+2)
      (rootTarget.substEWithAvoid [] p.sigma) = some (out,width)) :
    (∀ env ae, Resources out env ae (value (rootParameters p).cb) (2^d-1)
      (sites d (value p.width)) (slots d (value p.width))) ∧
    ∀ env ae, width.eval env ae = sites d (value p.width) := by
  obtain ⟨out',width',ho',hr,hw⟩ := constructed tf d p hd hf
  have he := Option.some.inj (ho.symm.trans ho')
  cases he
  exact ⟨hr,hw⟩

#verify_clean coherent
#verify_clean constructed
#verify_clean program

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerResources
