import FormalRV.Examples.DJ.OracleLayout
import FormalRV.Examples.DJ.OracleLoopCertificate
import FormalRV.QParamSpecPPM.AllocatorTransport.RotationPlacement
import FormalRV.QParamSpecPPM.Allocator.AllocatedBranches
import FormalRV.QParamSpecPPM.Allocator.AllocatedLoops

/-! The actual scoped oracle read from DJ.qppm denotes the locally certified oracle loop.
Its printed record handles are resolved by the production allocator, including the branch and
loop rules that discard local name bindings and reserve fresh physical record slots. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.OracleAllocated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.Examples.DJ.OracleLoopCertificate

def branchAfter (cfg : Placement) (st : Cursor) : Cursor :=
  NamedCXAllocation.after cfg st OracleLayout.m0 OracleLayout.m1 OracleLayout.m2
    OracleLayout.m3 OracleLayout.m4 OracleLayout.m5

def cellAfter (cfg : Placement) (st : Cursor) : Cursor := ⟨(branchAfter cfg st).base, st.cmap⟩

theorem branch_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st (branchAfter cfg st) ae dim env
      ScopedArtifact.oracleBranch
      (CXCompilerCertificate.command cfg st env ae dim OracleLayout.site0 (.var "i") (.var "n")) := by
  rw [OracleLayout.branch_pin]
  exact NamedCXAllocation.allocated cfg st ae dim env _ _ _ _ _ _ _ _ _ _ _
    OracleLayout.records01 OracleLayout.records23 OracleLayout.records45
    (OracleLayout.site1_eval env ae) (OracleLayout.site2_eval env ae)

theorem guard_pin : ScopedArtifact.oracleGuard = OracleCompilerCertificate.guard := by decide

theorem cell_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st (cellAfter cfg st) ae dim env
      ScopedArtifact.oracleCell
      (if OracleCompilerCertificate.guard.eval env ae then
        CXCompilerCertificate.command cfg st env ae dim OracleLayout.site0 (.var "i") (.var "n")
      else Com.cskip) := by
  rw [ScopedArtifact.oracle_cell_shape]
  simpa only [guard_pin] using (branch_allocated cfg st ae dim env).ite ScopedArtifact.oracleGuard
    (AllocatedAs.nop cfg ⟨(branchAfter cfg st).base, st.cmap⟩ ae dim env)

theorem cell_width (env : VarEnv) (ae : ArrEnv) :
    (mWidth ScopedArtifact.oracleCell).eval env ae = 9 := by
  rw [ScopedArtifact.oracle_cell_shape]
  change (mWidth ScopedArtifact.oracleBranch).eval env ae + 0 = 9
  rw [OracleLayout.record_width]

def bodyBefore (st : Cursor) : Cursor :=
  ⟨.add st.base (.mul (.sub (.var "i") (.lit 0)) (mWidth ScopedArtifact.oracleCell)), st.cmap⟩

def after (st : Cursor) : Cursor :=
  ⟨.add st.base (.mul (.sub (.var "n") (.lit 0)) (mWidth ScopedArtifact.oracleCell)), st.cmap⟩

theorem body_base (st : Cursor) (env : VarEnv) (ae : ArrEnv) (k : Nat)
    (hst : st.base.eval (envAt env k) ae = 9*nval env ae+9) :
    (bodyBefore st).base.eval (envAt env k) ae = 9*nval env ae+9+9*k := by
  change st.base.eval (envAt env k) ae +
    (((GExpr.var "i").eval (envAt env k) ae - 0) *
      (mWidth ScopedArtifact.oracleCell).eval (envAt env k) ae) = _
  rw [hst, cell_width]
  simp only [envAt, eval_i, Nat.sub_zero]
  omega

theorem cell_model (st : Cursor) (env : VarEnv) (ae : ArrEnv) (dim AB MB M k : Nat)
    (hst : st.base.eval (envAt env k) ae = 9*nval env ae+9) :
    (if OracleCompilerCertificate.guard.eval (envAt env k) ae then
      CXCompilerCertificate.command (placement AB MB M) (bodyBefore st) (envAt env k) ae dim
        OracleLayout.site0 (.var "i") (.var "n") else Com.cskip) =
      F env ae dim (AB+3*nval env ae+3) (MB+9*nval env ae+9) M k := by
  unfold F
  congr 1
  apply RotationPlacement.cx_model
  · rfl
  · simp only [placement, envAt, OracleLayout.site0_eval, eval_i, eval_n, eval_lit,
      OracleCompilerCertificate.site_eval]
    omega
  · simp only [placement, cursor, eval_lit, body_base st env ae k hst]
    omega
  · rfl

theorem allocated (st : Cursor) (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (hst : ∀ k, st.base.eval (envAt env k) ae = 9*nval env ae+9) :
    AllocatedAs (placement AB MB M) st (after st) ae dim env ScopedArtifact.oracleBody
      ((List.range (nval env ae)).foldl (fun C k => Com.useq C
        (F env ae dim (AB+3*nval env ae+3) (MB+9*nval env ae+9) M k)) Com.cskip) := by
  rw [ScopedArtifact.oracle_shape]
  apply AllocatedAs.forRange_uniform (bodyAfter := cellAfter (placement AB MB M) (bodyBefore st))
  · decide
  intro k
  have hc := cell_allocated (placement AB MB M) (bodyBefore st) ae dim (envAt env k)
  have he := cell_model st env ae dim AB MB M k (hst k)
  simpa only [eval_lit, Nat.zero_add, envAt] using
    hc.congr (fun ρ => congrArg (fun C => c_eval C ρ) he.symm)

/-- One statement joins the actual-file allocator pin to the local-rule proof of the full
oracle loop. Its source specification can be reused through this exact zero-error lowering. -/
theorem compiled (st : Cursor) (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (hst : ∀ k, st.base.eval (envAt env k) ae = 9*nval env ae+9)
    (h : Regions dim (nval env ae) (AB+3*nval env ae+3) (MB+9*nval env ae+9) M) :
    AllocatedAs (placement AB MB M) st (after st) ae dim env ScopedArtifact.oracleBody
      ((List.range (nval env ae)).foldl (fun C k => Com.useq C
        (F env ae dim (AB+3*nval env ae+3) (MB+9*nval env ae+9) M k)) Com.cskip) ∧
    LowersUpToJunkOn (clean env ae (AB+3*nval env ae+3) (MB+9*nval env ae+9) M)
      ((List.range (nval env ae)).foldl (fun C k => Com.useq C
        (F env ae dim (AB+3*nval env ae+3) (MB+9*nval env ae+9) M k)) Com.cskip)
      ((List.range (nval env ae)).foldl (fun C k => Com.useq C (S env ae dim k)) Com.cskip)
      (junkFoldL (J env ae dim (AB+3*nval env ae+3) (MB+9*nval env ae+9) M)
        (List.range (nval env ae)) id) :=
  ⟨allocated st env ae dim AB MB M hst,
    OracleLoopCertificate.lowering env ae dim _ _ M h⟩

#verify_clean FormalRV.Examples.DJ.OracleAllocated.branch_allocated
#verify_clean FormalRV.Examples.DJ.OracleAllocated.cell_allocated
#verify_clean FormalRV.Examples.DJ.OracleAllocated.cell_model
#verify_clean FormalRV.Examples.DJ.OracleAllocated.allocated
#verify_clean FormalRV.Examples.DJ.OracleAllocated.compiled

end FormalRV.Examples.DJ.OracleAllocated
