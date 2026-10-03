import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceLeaf
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumDrafts

/-! Reuse the existing branch and loop producers for the actual table-selected Lookup leaf. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts ClosedScopeSpine

noncomputable def branchBody (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    GuardedProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+32) st
      (QromSourceLeaf.body p) :=
  let ctx := context gs dim D M ab mb ae
  let x := ProductionDraft.normalize
    (ProductionDraft.run ctx (fuel+31) st (.lit 0) base (.CX p.ctl.1 (QromSourceLeaf.wire p)))
  let y := ProductionDraft.skip ctx (fuel+30) ⟨x.after.base,st.cmap⟩ (.lit 0) (advance base 3)
  GuardedProductionDraft.ite (QromSourceLeaf.guard p)
    (GuardedProductionDraft.of_plain x) (GuardedProductionDraft.of_plain y)

noncomputable def branch (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    GuardedProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+32) st
      (QromSourceLeaf.body p) :=
  (GuardedProductionDraft.adapt (leafResult p base).1 (advance base 3)
    (branchBody gs fuel dim D M ab mb ae p base st)).get (by qppm_kernel_rfl)

def inside (p : Parameters) (base : GExpr) (st : Cursor) : Cursor :=
  ScopedPacketProducer.loopInside st "j" (.lit 0) p.width.1
    (leafResult p (QromTargetOutput.leafInside base)).1

def bodyCirc (_dim _D M ab mb : Nat) (p : Parameters) (base : GExpr) (st : Cursor) : Circ :=
  (ToCirc.allocCircAt (.lit ab) (.lit mb) (.lit M) (.lit 0) (inside p base st).base st.cmap
    (leafResult p (QromTargetOutput.leafInside base)).1).get (by qppm_kernel_rfl) |>.1

noncomputable def loop (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    GuardedProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+33) st
      (QromSourceSpine.leaf p) := by
  rw [QromSourceLeaf.leaf_pin]
  exact GuardedProductionDraft.forRange "j" (.lit 0) p.width.1
    (leafResult p (QromTargetOutput.leafInside base)).1 (leafEnd p base)
    (bodyCirc dim D M ab mb p base st)
    (branch gs fuel dim D M ab mb ae p (QromTargetOutput.leafInside base) (inside p base st))

#verify_clean branch
#verify_clean loop

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumDraft
