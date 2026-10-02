import FormalRV.QParamSpecPPM.GuardedProgramBranches

/-! A proved parameter choice needs only its reachable child's packet. The target keeps
the branch boundary, so the allocator restores the incoming classical map. The source may
contain an unreachable recursive call; no execution or approximation premise is demanded
for that arm. Retained measurement conditions are not selected by these rules. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceExecution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam

theorem At.ite_true {gs : GadgetEnv} {fuel : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {off : Nat} {a b : Circ} {C : BaseCom dim} (guard : GPred)
    (selected : guard.eval env ae = true) (h : At gs fuel ae dim env off a C) :
    At gs (fuel + 1) ae dim env off (.ite guard a b) C := by
  intro reader
  simpa only [elabAt, Circ.instantiate, selected, if_true] using h reader

theorem At.ite_false {gs : GadgetEnv} {fuel : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {off : Nat} {a b : Circ} {C : BaseCom dim} (guard : GPred)
    (selected : guard.eval env ae = false) (h : At gs fuel ae dim env off b C) :
    At gs (fuel + 1) ae dim env off (.ite guard a b) C := by
  intro reader
  simpa only [elabAt, Circ.instantiate, selected, Bool.false_eq_true, if_false] using h reader

#verify_clean At.ite_true
#verify_clean At.ite_false

end FormalRV.QParamSpecPPM.SourceExecution

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

theorem AllocatedAs.selected_true {cfg : Placement} {before after : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (guard : GPred) (selected : guard.eval env ae = true)
    (h : AllocatedAs cfg before after ae dim env p C) :
    AllocatedAs cfg before ⟨after.base, before.cmap⟩ ae dim env (.ite guard p .nop) C := by
  simpa only [selected, if_true] using
    h.ite guard (AllocatedAs.nop cfg ⟨after.base, before.cmap⟩ ae dim env)

theorem AllocatedAs.selected_false {cfg : Placement} {before after : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (guard : GPred) (selected : guard.eval env ae = false)
    (h : AllocatedAs cfg before after ae dim env p C) :
    AllocatedAs cfg before ⟨after.base, before.cmap⟩ ae dim env (.ite guard .nop p) C := by
  simpa only [selected, Bool.false_eq_true, if_false] using
    (AllocatedAs.nop cfg before ae dim env).ite guard h

#verify_clean AllocatedAs.selected_true
#verify_clean AllocatedAs.selected_false

end FormalRV.QParamSpecPPM.ContextualAllocation

namespace FormalRV.QParamSpecPPM.ScopedProgramComposition

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation

variable {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {before after : Cursor}
variable {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat}
variable {a b : Circ} {out : QParamPPMAST} {P S : BaseCom dim}
variable {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}

theorem Packet.selected_true (guard : GPred) (selected : guard.eval env ae = true)
    (h : Packet gs sf cfg before after ae dim env off D M lo hi a out P S J e K L B) :
    Packet gs (sf+1) cfg before ⟨after.base, before.cmap⟩ ae dim env off D M lo hi
      (.ite guard a b) (.ite guard out .nop) P S J e K L B :=
  ⟨h.source.ite_true guard selected, h.allocated.selected_true guard selected, h.region⟩

theorem Packet.selected_false (guard : GPred) (selected : guard.eval env ae = false)
    (h : Packet gs sf cfg before after ae dim env off D M lo hi b out P S J e K L B) :
    Packet gs (sf+1) cfg before ⟨after.base, before.cmap⟩ ae dim env off D M lo hi
      (.ite guard a b) (.ite guard .nop out) P S J e K L B :=
  ⟨h.source.ite_false guard selected, h.allocated.selected_false guard selected, h.region⟩

#verify_clean Packet.selected_true
#verify_clean Packet.selected_false

end FormalRV.QParamSpecPPM.ScopedProgramComposition

namespace FormalRV.QParamSpecPPM.ScopedGuardedPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation

variable {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {before after : Cursor}
variable {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat} {guards : List Nat}
variable {a b : Circ} {out : QParamPPMAST} {P S : BaseCom dim}
variable {J : DensityMat dim → DensityMat dim} {e K L B : ℝ}

theorem Packet.selected_true (guard : GPred) (selected : guard.eval env ae = true)
    (h : Packet gs sf cfg before after ae dim env off D M lo hi guards a out P S J e K L B) :
    Packet gs (sf+1) cfg before ⟨after.base, before.cmap⟩ ae dim env off D M lo hi guards
      (.ite guard a b) (.ite guard out .nop) P S J e K L B :=
  ⟨h.source.ite_true guard selected, h.allocated.selected_true guard selected, h.region⟩

theorem Packet.selected_false (guard : GPred) (selected : guard.eval env ae = false)
    (h : Packet gs sf cfg before after ae dim env off D M lo hi guards b out P S J e K L B) :
    Packet gs (sf+1) cfg before ⟨after.base, before.cmap⟩ ae dim env off D M lo hi guards
      (.ite guard a b) (.ite guard .nop out) P S J e K L B :=
  ⟨h.source.ite_false guard selected, h.allocated.selected_false guard selected, h.region⟩

#verify_clean Packet.selected_true
#verify_clean Packet.selected_false

end FormalRV.QParamSpecPPM.ScopedGuardedPacket
