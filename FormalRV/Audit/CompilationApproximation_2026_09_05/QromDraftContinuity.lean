import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumDraft
import FormalRV.QParamSpecPPM.DraftContinuity

/-! Explicit continuity ceilings for the existing Lookup local producers. The proof follows
their constructor structure and reuses ordinary generated resource admission conditions. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromDraftContinuity

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ContextualAllocation QromTargetParameters QromLocalQuantumDrafts
open QromLocalQuantumConditions DraftContinuity

theorem cx (ctx : ProductionDraft.Context) (sf : Nat) (st : Cursor) (base c t : GExpr)
    (env : VarEnv) : Plain (ProductionDraft.run ctx sf st (.lit 0) base (.CX c t)) env 3 := by
  have h := DraftContinuity.run ctx sf st base (.CX c t) env
  rw [LocalGateMergeForms.merged_cx] at h
  exact h

theorem hgate (ctx : ProductionDraft.Context) (sf : Nat) (st : Cursor) (base q : GExpr)
    (env : VarEnv) : Plain (ProductionDraft.run ctx sf st (.lit 0) base (.H q)) env 3 := by
  have h := DraftContinuity.run ctx sf st base (.H q) env
  rw [LocalGateMergeForms.merged_h] at h
  exact h

theorem xgate (ctx : ProductionDraft.Context) (sf : Nat) (st : Cursor) (base q : GExpr)
    (env : VarEnv) : Plain (ProductionDraft.run ctx sf st (.lit 0) base (.X q)) env 1 := by
  have h := DraftContinuity.run ctx sf st base (.X q) env
  rw [LocalGateMergeForms.merged_x] at h
  exact h

theorem front (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    Guarded (QromLocalQuantumDrafts.front gs fuel dim D M ab mb ae p base st) env 12 := by
  unfold QromLocalQuantumDrafts.front
  apply adapt_get
  apply of_plain
  unfold terminated
  apply associate
  apply DraftContinuity.normalize
  have h := DraftContinuity.run (context gs dim D M ab mb ae) (fuel+32) st base
    (QromSourceSpine.front p) env
  rw [merged_front] at h
  exact h

theorem middle (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    Guarded (QromLocalQuantumDrafts.middle gs fuel dim D M ab mb ae p base st) env 3 := by
  unfold QromLocalQuantumDrafts.middle
  apply adapt_get
  apply of_plain
  unfold terminated
  apply associate
  apply DraftContinuity.normalize
  have h := DraftContinuity.run (context gs dim D M ab mb ae) (fuel+32) st base
    (QromSourceSpine.middle p) env
  rw [merged_middle] at h
  exact h

theorem correction (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    Plain (correctionBody gs fuel dim D M ab mb ae p base st) env 10 := by
  unfold correctionBody
  apply DraftContinuity.normalize
  refine plain_seq (m := 3) (n := 7) (by apply hgate) ?_
  refine plain_seq (m := 3) (n := 4) (by apply cx) ?_
  refine plain_seq (m := 3) (n := 1) ?_ ?_
  · apply hgate
  · apply xgate

theorem suffix (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    Guarded (QromLocalQuantumDrafts.suffix gs fuel dim D M ab mb ae p base st) env 17 := by
  change Guarded ((GuardedProductionDraft.adapt (QromTargetSpine.suffixResult p.sigma base).1
    (ClosedScopeSpine.advance base 15)
    (suffixBody gs fuel dim D M ab mb ae p base st)).get (by qppm_kernel_rfl)) env 17
  apply adapt_get
  unfold suffixBody associated
  apply guarded_normalize
  refine guarded_seq (m := 3) (n := 14)
    (of_plain (DraftContinuity.normalize (by apply cx))) ?_
  refine guarded_seq (m := 3) (n := 11)
    (of_plain (DraftContinuity.normalize (by apply hgate))) ?_
  refine guarded_seq (m := 0) (n := 11) ?_ (cif _ (of_plain (by apply correction)))
  intro _
  change 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 576^0
  norm_num

theorem branch (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    Guarded (QromLeafQuantumDraft.branch gs fuel dim D M ab mb ae p base st) env 3 := by
  unfold QromLeafQuantumDraft.branch
  apply adapt_get
  unfold QromLeafQuantumDraft.branchBody
  apply DraftContinuity.ite
  · exact of_plain (DraftContinuity.normalize (by apply cx))
  · intro _
    exact ProductionContinuity.exact.mono (by omega)

theorem loop (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    Guarded (QromLeafQuantumDraft.loop gs fuel dim D M ab mb ae p base st) env
      (3*p.width.1.eval env ae) := by
  change Guarded (GuardedProductionDraft.forRange "j" (.lit 0) p.width.1 _ _ _ _) env _
  apply DraftContinuity.forRange
  intro k hk
  apply branch

#verify_clean cx
#verify_clean hgate
#verify_clean xgate
#verify_clean front
#verify_clean middle
#verify_clean correction
#verify_clean suffix
#verify_clean branch
#verify_clean loop

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromDraftContinuity
