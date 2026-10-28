import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2FiberUse
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentCall

/-!
# A2 inner call on its caller family

This module shows that the actual parsed inner call consumes the coherent conditional row on its caller
family. `from_source` gives, from the source row, the Hoare triple from the caller family's state
`initial` to `post`: the one-bit readout record is classical, and each of its branches is, on the row's
target wires, half the family with the parsed phase and output.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2CoherentParentCall

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3A2Family (row Index indices input)
open HoareLoop3A2PostFamily (target output phase)
open HoareLoop3A2FiberUse (fiberAmp)
open HoareLoop3A2ParentCall (context values statement)
open HoareLoop3StepValue (fuel)
open ResourceProof (gDefs)

noncomputable def initial (F : Nat) (c : Ctx) (v : String → Nat)
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index) : DensityMat (v "dim") :=
  superOf (v "dim") S a (fun i ↦ basisOf gDefs F
    (HoareLoop3A2Family.context (HoareModAddBackDelta.reading c (fiberAmp v S a canon) 0)
      (canon i)) input (fun _ ↦ false))

noncomputable def post (F : Nat) (c : Ctx) (v : String → Nat)
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index) : Predicate (v "dim") :=
  let ca := fun m ↦ HoareModAddBackDelta.reading c (fiberAmp v S a canon) m
  fun rho ↦ RecordPartition.ClassicalOn (v "dim") (v "rslot") 1 rho ∧
    ∀ m : Fin (2 ^ 1),
      forgetRest (v "dim") (restWires (v "dim") (Ket.wires gDefs F (ca m.val) target))
        (RecordPartition.branch (v "dim") (v "rslot") 1 m rho) =
      forgetRest (v "dim") (restWires (v "dim") (Ket.wires gDefs F (ca m.val) target))
        ((1 / 2 : ℂ) • superOf (v "dim") S
          (fun i ↦ a i * SExpr.evalF gDefs F
            (HoareLoop3A2Family.context (ca m.val) (canon i)) phase)
          (fun i ↦ basisOf gDefs F (HoareLoop3A2Family.context (ca m.val) (canon i)) output
            (fun _ ↦ false)))

theorem from_source (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires) (hr : c.recBase = v "top")
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v) (C : BaseCom (v "dim"))
    (rows : SourceRow row gDefs F c (v "dim") C) :
    Triple (fun rho ↦ rho = initial F c v S a canon) C (post F c v S a canon) :=
  HoareLoop3A2FiberUse.row_on_family F c v hv hreq hr S a canon hcan C rows


#verify_clean from_source

end FormalRV.Audit.Gidney2025.HoareLoop3A2CoherentParentCall
