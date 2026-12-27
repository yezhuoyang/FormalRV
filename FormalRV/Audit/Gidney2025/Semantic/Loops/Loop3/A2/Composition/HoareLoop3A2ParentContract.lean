import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2OuterInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Output

/-!
# Parsed `gLoop3` parent: shape, lowering and inputs

This module pins the candidate's parsed `gLoop3` parent (`parent_row`, `source_shape`: the copy, the
lookup, the uncopy, the outer range and the final readout) and lowers it piece by piece (`copy_lower`,
`lookup_lower`, `final_lower`) and as a whole (`lower`, to the command `command`); `withInputs` and
`input_values` bind the prime index and the input. The complete parsed `gLoop3` pre/post contract,
composing initialization, both nested ranges, swaps and readouts through the canonical Hoare rules, is
not proved here; as a basis-support contract it would not claim coherence across different exponent
binders.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ParentContract

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop3StepUse (parentEnv copyValues)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3A2InnerInvariant (ready_entry)
open HoareLoop3InnerState (inner)
open HoareLoop3InitCalls (lookupValues copyStatement lookupStatement uncopyStatement)
open ResourceProof (gDefs)
open HoareLoop3A2Calls (candidate)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

qparmspec_def parentRow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop3"

theorem parent_row : parentRow = HoareLoop3RecordGuard.loopRow := rfl

def statement : Circ := match GadgetEnv.find candidate "gLoop3" with
  | some d => d.body
  | none => .skip

theorem source_shape : statement = .seq copyStatement (.seq lookupStatement
    (.seq uncopyStatement (.seq HoareLoop3A2OuterInvariant.statement
      HoareLoop3FinalReadout.statement))) := rfl

noncomputable def command (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (HoareCascadeContract.command (copyValues v))
    (.useq (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf"))
      (.useq (HoareCascadeContract.command (copyValues v))
        (.useq (HoareLoop3A2OuterInvariant.command v aenv) (HoareLoop3FinalReadout.command v))))

theorem copy_elab (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    elabAt candidate aenv (G + 3) (parentEnv v) copyStatement =
      elabAt ResourceProof.gGadgets aenv (G + 3) (parentEnv v) copyStatement := by rfl

theorem copy_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 3) (parentEnv v) copyStatement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (HoareCascadeContract.command (copyValues v)) := by
  rw [copy_elab]
  exact HoareLoop3InitCalls.copy_lower G v aenv

theorem lookup_elab (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    elabAt candidate aenv (G + 13) (parentEnv v) lookupStatement =
      elabAt ResourceProof.gGadgets aenv (G + 13) (parentEnv v) lookupStatement := by rfl

theorem lookup_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 13) (parentEnv v) lookupStatement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 =
        some (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf")) := by
  rw [lookup_elab]
  exact HoareLoop3InitCalls.lookup_lower G v aenv

theorem final_elab (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    elabAt candidate aenv (G + 6) (parentEnv v) HoareLoop3FinalReadout.statement =
      elabAt ResourceProof.gGadgets aenv (G + 6) (parentEnv v)
        HoareLoop3FinalReadout.statement := by rfl

theorem final_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 6) (parentEnv v)
      HoareLoop3FinalReadout.statement).toBaseCom aenv (v "dim") (parentEnv v) 0 =
        some (HoareLoop3FinalReadout.command v) := by
  rw [final_elab]
  exact HoareLoop3FinalReadout.lower G v aenv

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 52) (parentEnv v) statement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (command v aenv) := by
  rw [source_shape, elab_seq]
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · exact copy_lower (G + 48) v aenv
  · rw [elab_seq]
    apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
    · exact lookup_lower (G + 37) v aenv
    · rw [elab_seq]
      apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
      · rw [HoareLoop3InitCalls.source_shape.2.1]
        exact copy_lower (G + 46) v aenv
      · rw [elab_seq]
        exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq _ _ _ _ _ _ _ _
          (HoareLoop3A2OuterInvariant.lower G v aenv)
          (final_lower (G + 42) v aenv)


def withInputs (v : String → Nat) (i x : Nat) : String → Nat
  | "i" => i
  | "dlog" => x
  | s => v s

theorem input_values (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (i x : Nat) :
    ∀ s, ((c.withVar "i" (i : ℂ)).withVar "dlog" (x : ℂ)).lookupVar s =
      (withInputs v i x s : ℂ) := by
  intro s
  by_cases hi : s = "i"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withInputs]
  by_cases hx : s = "dlog"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withInputs]
  simpa [Ctx.withVar, Ctx.lookupVar, withInputs, hi, hx, Ne.symm hi, Ne.symm hx] using! hv s


#verify_clean parent_row
#verify_clean copy_elab
#verify_clean copy_lower
#verify_clean lookup_elab
#verify_clean lookup_lower
#verify_clean final_elab
#verify_clean final_lower
#verify_clean lower

end FormalRV.Audit.Gidney2025.HoareLoop3A2ParentContract
