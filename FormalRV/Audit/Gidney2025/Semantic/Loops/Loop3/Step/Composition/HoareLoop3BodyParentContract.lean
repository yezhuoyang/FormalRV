import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyOuterInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Output

/-!
# Parsed `gLoop3` parent: shape, lowering and inputs

This module pins the parsed `gLoop3` parent (`parent_row`, `source_shape`: the copy, the lookup, the
uncopy, the outer range and the final readout) and lowers it (`lower`, to the command `command`);
`withInputs` and `input_values` bind the prime index and the input. The complete parsed `gLoop3`
pre/post contract, composing initialization, both nested ranges, swaps and readouts through the
canonical Hoare rules, is not proved here; as a basis-support contract it would not claim coherence
across different exponent binders.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyParentContract

open FormalRV.Core FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop3StepUse (parentEnv copyValues)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3BodyInnerInvariant (ready_entry)
open HoareLoop3InnerState (inner)
open HoareLoop3InitCalls (lookupValues copyStatement lookupStatement uncopyStatement)
open ResourceProof (gDefs gGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

qparmspec_def parentRow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop3"

theorem parent_row : parentRow = HoareLoop3RecordGuard.loopRow := rfl

def statement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => d.body
  | none => .skip

theorem source_shape : statement = .seq copyStatement (.seq lookupStatement
    (.seq uncopyStatement (.seq HoareLoop3BodyOuterInvariant.statement
      HoareLoop3FinalReadout.statement))) := rfl

noncomputable def command (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (HoareCascadeContract.command (copyValues v))
    (.useq (HoareLookupContract.command (lookupValues v) (arrAt aenv "Tanf"))
      (.useq (HoareCascadeContract.command (copyValues v))
        (.useq (HoareLoop3BodyOuterInvariant.command v aenv) (HoareLoop3FinalReadout.command v))))

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G + 52) (parentEnv v) statement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (command v aenv) := by
  rw [source_shape, elab_seq]
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · exact HoareLoop3InitCalls.copy_lower (G + 48) v aenv
  · rw [elab_seq]
    apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
    · exact HoareLoop3InitCalls.lookup_lower (G + 37) v aenv
    · rw [elab_seq]
      apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
      · rw [HoareLoop3InitCalls.source_shape.2.1]
        exact HoareLoop3InitCalls.copy_lower (G + 46) v aenv
      · rw [elab_seq]
        exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq _ _ _ _ _ _ _ _
          (HoareLoop3BodyOuterInvariant.lower G v aenv)
          (HoareLoop3FinalReadout.lower (G + 42) v aenv)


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
  simpa [Ctx.withVar, Ctx.lookupVar, withInputs, hi, hx, Ne.symm hi, Ne.symm hx] using hv s


#verify_clean parent_row
#verify_clean lower

end FormalRV.Audit.Gidney2025.HoareLoop3BodyParentContract
