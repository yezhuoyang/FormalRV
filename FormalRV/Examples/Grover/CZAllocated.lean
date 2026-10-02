import FormalRV.Examples.Grover.CZCompiled
import FormalRV.Examples.Grover.CZLayout

/-! Actual printed CZ quarters are allocated with their original record names and locally
applied frames, then joined to the fully discharged source CZ compiler certificate. -/

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CZAllocated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.Examples.Grover.CZLocal FormalRV.Examples.Grover.CZCompiled

theorem named_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (a0 a1 a2 m0 m1 m2 m3 m4 m5 a b : GExpr)
    (hm01 : m0 ≠ m1) (hm23 : m2 ≠ m3) (hm45 : m4 ≠ m5)
    (ha1 : a1.eval env ae = a0.eval env ae+1) (ha2 : a2.eval env ae = a0.eval env ae+2) :
    AllocatedAs cfg st (NamedCXAllocation.after cfg st m0 m1 m2 m3 m4 m5) ae dim env
      (.seqAll (NamedQuarterAllocation.instructions a0 m0 m1 (r0 a) ++
        NamedQuarterAllocation.instructions a1 m2 m3 (r1 b) ++
        NamedQuarterAllocation.instructions a2 m4 m5 (r2 a b)))
      (threeCommand cfg st env ae dim a0 a b) := by
  have h0 := NamedQuarterAllocation.allocated cfg st ae dim env a0 m0 m1 hm01 (r0 a)
  have h1 := NamedQuarterAllocation.allocated cfg (NamedQuarterAllocation.after cfg st m0 m1)
    ae dim env a1 m2 m3 hm23 (r1 b)
  have h2 := NamedQuarterAllocation.allocated cfg
    (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg st m0 m1) m2 m3)
    ae dim env a2 m4 m5 hm45 (r2 a b)
  have e0 := NamedCXAllocation.quarter_model cfg (CXCompilerCertificate.stage cfg st 0) st ae dim env
    (.add a0 (.lit 0)) a0 (r0 a) rfl (by simp [nexpr_eval])
  have e1 := NamedCXAllocation.quarter_model cfg (CXCompilerCertificate.stage cfg st 1)
    (NamedQuarterAllocation.after cfg st m0 m1) ae dim env (.add a0 (.lit 1)) a1 (r1 b)
    (by rw [CXCompilerCertificate.stage_base, NamedCXAllocation.named_base])
    (by simp [nexpr_eval, ha1])
  have e2 := NamedCXAllocation.quarter_model cfg (CXCompilerCertificate.stage cfg st 2)
    (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg st m0 m1) m2 m3)
    ae dim env (.add a0 (.lit 2)) a2 (r2 a b)
    (by rw [CXCompilerCertificate.stage_base, NamedCXAllocation.named_base, NamedCXAllocation.named_base])
    (by simp [nexpr_eval, ha2])
  have h0 := h0.congr (fun ρ => congrArg (fun C => c_eval C ρ) e0)
  have h1 := h1.congr (fun ρ => congrArg (fun C => c_eval C ρ) e1)
  have h2 := h2.congr (fun ρ => congrArg (fun C => c_eval C ρ) e2)
  exact AllocatedAs.seqAll_append _ _ (AllocatedAs.seqAll_append _ _ h0 h1) h2

theorem artifact_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) :
    AllocatedAs cfg st (NamedCXAllocation.after cfg st (.lit 0) (.lit 1) (.lit 2) (.lit 3) (.lit 4) (.lit 5))
      ae dim env CZLayout.smallCZ
      (threeCommand cfg st env ae dim CZLayout.site0 (.lit 0) (.lit 1)) := by
  rw [CZLayout.branch_pin]
  exact named_allocated cfg st ae dim env _ _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide) (CZLayout.site1_eval env ae) (CZLayout.site2_eval env ae)

theorem artifact_compiled (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv)
    (h : CXCompilerCertificate.Valid cfg st env ae dim CZLayout.site0 (.lit 0) (.lit 1)) :
    AllocatedAs cfg st (NamedCXAllocation.after cfg st (.lit 0) (.lit 1) (.lit 2) (.lit 3) (.lit 4) (.lit 5))
      ae dim env CZLayout.smallCZ
      (threeCommand cfg st env ae dim CZLayout.site0 (.lit 0) (.lit 1)) ∧
    LowersUpToJunkOn (CXCompilerCertificate.clean cfg st env ae)
      (threeCommand cfg st env ae dim CZLayout.site0 (.lit 0) (.lit 1))
      (CZCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) (.lit 0) (.lit 1))
      (CXCompilerCertificate.junk cfg st env ae dim CZLayout.site0) :=
  ⟨artifact_allocated cfg st ae dim env, lowering cfg st env ae dim _ _ _ h⟩

#verify_clean FormalRV.Examples.Grover.CZAllocated.named_allocated
#verify_clean FormalRV.Examples.Grover.CZAllocated.artifact_compiled

end FormalRV.Examples.Grover.CZAllocated
