import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4AdderReadout
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareModularArithmeticFrame

/-! Actual arithmetic-prefix lowering and scratch-cell definitions.

Reviewed proofs using callee-body locality, and their dependent claims,
were removed on 2026-09-25. Whole-parent composition remains open.
See the semantic gap map for the remaining assertion-based proof work. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ArithmeticFrame

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open HoareLoop4Admission (StepGuard step_guard_iff)
open HoareLoop4Window (callEnv)
open HoareLoop4AdderReadout (recordBase nextBase inputCells future)
open ResourceProof (gDefs gGadgets gL4StepReq)

noncomputable def command (v : String → Nat) : BaseCom (v "dim") :=
  .useq (HoareLoop4AdderReadout.command v)
    (HoareModAddBackPlacement.command (v "dim") (v "accBase") (v "f")
      (v "trunc") (nextBase v) (v "f"))

def scratch (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (recordBase v) (v "f") ++ zeroBandCells (nextBase v) (v "f")

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 28) (callEnv v)
      (.seq HoareLoop4AdderReadout.statement HoareLoop4AdderReadout.fixupStatement)).toBaseCom
        aenv (v "dim") (callEnv v) 0 = some (command v) := by
  rw [elab_seq]
  exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq _ _ _ _ _ _ _ _
    (HoareLoop4AdderReadout.lower (G + 4) v aenv)
    (HoareLoop4AdderReadout.fixup_lower G v aenv)


#verify_clean lower

end FormalRV.Audit.Gidney2025.HoareLoop4ArithmeticFrame
