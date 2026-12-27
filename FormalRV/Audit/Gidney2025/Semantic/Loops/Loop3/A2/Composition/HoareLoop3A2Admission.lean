import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2Input
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Contexts
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentCopies

/-!
# Third-step channel inputs from the A2 source family

This module shows that the source family supplies the actual third-step channel's pointwise inputs;
every cell fact comes from the parsed writer, including the copied address. The member label `label` is
the parsed input writer's basis assignment, and `meets`, `address`, `control` and `copied_address` read
the channel's input cells, address, control and copied address off it.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Admission

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Family (Index indices context)
open HoareLoop3State
open HoareLoop1CopyCells (wordCells)
open HoareAddNoCarry
open ResourceProof (gDefs)

noncomputable def label (F : Nat) (c : Ctx) (p : Index) : Nat → Bool :=
  basisOf gDefs F (context c p) HoareLoop3A2Family.input (fun _ ↦ false)

theorem meets (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    ∀ q ∈ state v true p.2.2.1 p.2.2.2.1 p.2.1 p.2.2.2.2,
      label F c p q.1 = q.2 :=
  HoareLoop3A2Input.input_meets F (context c p) (HoareLoop3A2Contexts.values v p)
    (HoareLoop3A2Contexts.context_values c v p hv) (HoareLoop3A2Contexts.layout v p h) _

theorem address (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) :
    ∀ i < 2 * v "w3", label F c p (v "addrBase" + i) = p.2.1.testBit i := by
  intro i hi
  apply meets F c v hv h p (_, _)
  simp only [state, rider, registers, HoareLoop3State.address, wordCells,
    ite_true, List.mem_append, List.mem_map, List.mem_range, Nat.one_mul]
  exact Or.inr (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))

theorem control (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v) (p : Index) (high : Bool) :
    ∀ i < v "w3", label F c p (HoareLoop3CopyContract.values v high "cBase" + 3 * i) =
      (if high then p.2.2.1 else p.2.2.2.1).testBit i := by
  intro i hi
  apply meets F c v hv h p (_, _)
  simp only [state, rider, registers, controls, wordCells, ite_true,
    List.mem_append, List.mem_map, List.mem_range]
  cases high with
  | false => exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
  | true => exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))))

theorem copied_address (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : StepLayout v)
    (p : Index) (hp : p ∈ indices v) :
    ∀ i < 2 * v "w3", HoareLoop3CoherentCopies.copied v (label F c p)
      (v "addrBase" + i) =
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1).testBit i :=
  HoareLoop3CoherentCopies.copied_address v h _ _ _ _
    ((HoareLoop3A2Contexts.mem_indices v p).mp hp).2.2.2.1
    (address F c v hv h p) (control F c v hv h p true) (control F c v hv h p false)

#verify_clean meets
#verify_clean address
#verify_clean control
#verify_clean copied_address

end FormalRV.Audit.Gidney2025.HoareLoop3A2Admission
