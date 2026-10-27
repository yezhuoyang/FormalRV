import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3InitState

/-!
# Lowering of the first three parsed gLoop3 calls

This module chains the first three parsed `gLoop3` calls syntactically. `statement` takes the first three
statements of the parsed body, `source_shape` identifies them with `copyStatement`, `lookupStatement` and
`uncopyStatement`, and `lower` shows that they lower to `command`: the copy cascade, the lookup and the uncopy
cascade in sequence. The module proves the lowering only; the state handoffs and the initial modular power are
not stated here.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Init

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3StepUse (parentEnv)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3InitCalls (copyValues lookupValues copyStatement lookupStatement uncopyStatement)
open HoareLoop3InitState
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def statement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => match d.body with
    | .seq s1 (.seq s2 (.seq s3 _)) => .seq s1 (.seq s2 s3)
    | _ => .skip
  | none => .skip

theorem source_shape : statement = .seq copyStatement (.seq lookupStatement uncopyStatement) := rfl

noncomputable def command (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (HoareCascadeContract.command (copyValues v))
    (.useq (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf"))
      (HoareCascadeContract.command (copyValues v)))

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 16) (parentEnv v) statement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (command v aenv) := by
  rw [source_shape, elab_seq]
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · exact HoareLoop3InitCalls.copy_lower (G + 12) v aenv
  · rw [elab_seq]
    apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
    · exact HoareLoop3InitCalls.lookup_lower (G + 1) v aenv
    · rw [HoareLoop3InitCalls.source_shape.2.1]
      exact HoareLoop3InitCalls.copy_lower (G + 11) v aenv


#verify_clean source_shape
#verify_clean lower

end FormalRV.Audit.Gidney2025.HoareLoop3Init
