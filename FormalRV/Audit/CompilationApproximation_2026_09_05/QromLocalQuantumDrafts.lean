import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSpine
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput
import FormalRV.QParamSpecPPM.ClosedProductionConditions
import FormalRV.QParamSpecPPM.GuardedProductionNormalization

/-! Produce local quantum certificates for the actual saved blocks around Lookup recursion.
The local producer receives arbitrary parameters, placement, and incoming private counter. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumDrafts

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation ClosedScopeSpine

def context (gs : GadgetEnv) (dim D M ab mb : Nat) (ae : ArrEnv) : ProductionDraft.Context :=
  ⟨gs, [], [], Synthesis.truncate, 512, ae, dim, D, M, .lit ab, .lit mb, .lit M⟩

def terminal : QParamPPMAST → QParamPPMAST
  | .app a b => .app a (terminal b)
  | a => .app a .nop

noncomputable def terminal_shape (p : QParamPPMAST) :
    AllocatedAssociation.Shape p (terminal p) := by
  induction p with
  | app a b _ ih => exact .app (.refl a) ih
  | _ => exact .addRight _

noncomputable def terminated {ctx : ProductionDraft.Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : ProductionDraft.Draft ctx sf st (.lit 0) src) :
    ProductionDraft.Draft ctx sf st (.lit 0) src :=
  ProductionDraft.targetAssociation d (terminal d.out) d.next (terminal_shape d.out)

noncomputable def front (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    GuardedProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+32) st
      (QromSourceSpine.front p) :=
  (GuardedProductionDraft.adapt (QromTargetSpine.prefixResult p.sigma base).1 (advance base 21)
    (GuardedProductionDraft.of_plain (terminated (ProductionDraft.normalize
      (ProductionDraft.run (context gs dim D M ab mb ae) (fuel+32) st (.lit 0) base
        (QromSourceSpine.front p)))))).get
      (by qppm_kernel_rfl)

noncomputable def middle (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    GuardedProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+32) st
      (QromSourceSpine.middle p) :=
  (GuardedProductionDraft.adapt (QromTargetSpine.middleResult p.sigma base).1 (advance base 3)
    (GuardedProductionDraft.of_plain (terminated (ProductionDraft.normalize
      (ProductionDraft.run (context gs dim D M ab mb ae) (fuel+32) st (.lit 0) base
        (QromSourceSpine.middle p)))))).get
      (by qppm_kernel_rfl)

noncomputable def correctionBody (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    ProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+28) st (.lit 0)
      (QromSourceSpine.correction p) :=
  let ctx := context gs dim D M ab mb ae
  let a := ProductionDraft.run ctx (fuel+27) st (.lit 0) base (.H (QromSourceSpine.address p))
  let b := ProductionDraft.run ctx (fuel+26) a.after (.lit 0) (advance base 3)
    (.CX p.ctl.1 (QromSourceSpine.address p))
  let c := ProductionDraft.run ctx (fuel+25) b.after (.lit 0) (advance base 6)
    (.H (QromSourceSpine.address p))
  let d := ProductionDraft.run ctx (fuel+25) c.after (.lit 0) (advance base 9)
    (.X (QromSourceSpine.scratch p))
  ProductionDraft.normalize
    (ProductionDraft.seq a (ProductionDraft.seq b (ProductionDraft.seq c d)))

def associated {ctx : ProductionDraft.Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : GuardedProductionDraft.Draft ctx sf st src) : GuardedProductionDraft.Draft ctx sf st src :=
  GuardedProductionDraft.normalize d

noncomputable def suffixBody (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    GuardedProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+32) st
      (.seq (.CX p.ctl.1 (QromSourceSpine.scratch p))
        (.seq (.H (QromSourceSpine.scratch p))
          (.seq (.measure (QromSourceSpine.scratch p) (QromSourceSpine.outcome p))
            (.cif (QromSourceSpine.outcome p) (QromSourceSpine.correction p))))) :=
  let ctx := context gs dim D M ab mb ae
  let a := GuardedProductionDraft.of_plain
    (ProductionDraft.normalize
      (ProductionDraft.run ctx (fuel+31) st (.lit 0) base
        (.CX p.ctl.1 (QromSourceSpine.scratch p))))
  let b := GuardedProductionDraft.of_plain (ProductionDraft.normalize
    (ProductionDraft.run ctx (fuel+30) a.after (.lit 0) (advance base 3)
      (.H (QromSourceSpine.scratch p))))
  let m := GuardedProductionDraft.of_plain (ProductionDraft.printedMeasure ctx (fuel+28)
    b.after (.lit 0) (advance base 6) (QromSourceSpine.scratch p) (QromSourceSpine.outcome p))
  let c := GuardedProductionDraft.cif (QromSourceSpine.outcome p)
    (GuardedProductionDraft.of_plain (correctionBody gs fuel dim D M ab mb ae p
      (advance base 6) m.after))
  associated
    (GuardedProductionDraft.seq a (GuardedProductionDraft.seq b (GuardedProductionDraft.seq m c)))

noncomputable def suffix (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) :
    GuardedProductionDraft.Draft (context gs dim D M ab mb ae) (fuel+32) st
      (QromSourceSpine.suffix p) := by
  rw [QromSourceSpine.suffix_pin]
  exact (GuardedProductionDraft.adapt (QromTargetSpine.suffixResult p.sigma base).1
    (advance base 15) (suffixBody gs fuel dim D M ab mb ae p base st)).get
      (by qppm_kernel_rfl)

#verify_clean terminal_shape
#verify_clean terminated
#verify_clean front
#verify_clean middle
#verify_clean correctionBody
#verify_clean associated
#verify_clean suffix

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumDrafts
