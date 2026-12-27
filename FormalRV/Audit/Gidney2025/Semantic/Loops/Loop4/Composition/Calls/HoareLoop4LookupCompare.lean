import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4Compare
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupInput

/-!
# Lookup output, comparator input and call lowering of the fourth step

This module gives the lookup's output labels, the comparator's input and the actual call lowering.
`comparator_input` shows that the lookup's coherent post-state establishes every comparator rail and freshness
premise, `lookup_released_bounds` that the lookup marginal omits only its own fresh record interval, and
`lower` that both extracted calls lower at a common fuel in their execution order. It contains no proof that
uses callee-body locality, and none of the claims that depended on such proofs; it does not prove the
whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4LookupCompare

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisForget
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4Admission (StepGuard step_guard_iff stepSize)
open HoareLoop4ComparisonLookup (values frame nextBase)
open HoareLoop4Window (callEnv)
open ResourceProof (gDefs gGadgets gL4StepReq)

noncomputable def afterLookup (v : String → Nat) (tanf : Nat → Nat)
    (addr : Nat) (f : BasisFn) : BasisFn :=
  HoareLookupInput.restore (values v) f addr
    (HoareLookupCoherentUse.output (values v) tanf addr 0)

theorem frame_preserved (v : String → Nat) (h : StepGuard v) (tanf : Nat → Nat)
    (addr r b : Nat) (f : BasisFn) (hs : ∀ p ∈ frame v r b, f p.1 = p.2) :
    ∀ p ∈ frame v r b, afterLookup v tanf addr f p.1 = p.2 := by
  intro p hp
  rw [afterLookup, HoareLookupInput.restore_spectator _ _ _ _ _
    (HoareLoop4ComparisonLookup.frame_disjoint v h r b p hp)]
  exact hs p hp

/-- The lookup's coherent post-state establishes every comparator rail and freshness premise.
The target register and other spectator correlations remain in the same basis label. -/
theorem comparator_input (v : String → Nat) (h : StepGuard v) (tanf : Nat → Nat)
    (addr r b : Nat) (hb : b < 2 ^ (v "f" + 1)) (f : BasisFn)
    (hs : ∀ p ∈ frame v r b, f p.1 = p.2) :
    HoareLookupCoherentUse.output (values v) tanf addr 0 < 2 ^ (v "f" + 1) ∧
      b < 2 ^ (v "f" + 1) ∧
      (∀ i < v "f" + 1,
        afterLookup v tanf addr f (v "accBase" + 3 * i) =
          (HoareLookupCoherentUse.output (values v) tanf addr 0).testBit i ∧
        afterLookup v tanf addr f (v "accBase" + (3 * i + 1)) = b.testBit i ∧
        afterLookup v tanf addr f (v "accBase" + (3 * i + 2)) = false) ∧
      (∀ k < v "f" + 1, afterLookup v tanf addr f (nextBase v + k) = false) ∧
      afterLookup v tanf addr f (v "accBase" + (3 * (v "f" + 1) + 2)) = false := by
  have hl := HoareLoop4ComparisonLookup.lookup_layout v h
  have hf := frame_preserved v h tanf addr r b f hs
  have hfr (p : Nat × Bool) (hp : p ∈ HoareLoop4Compare.fresh v) :
      afterLookup v tanf addr f p.1 = p.2 :=
    hf p (HoareLoop4Compare.fresh_subset v h r b p hp)
  refine ⟨xorNN_lt _ _ _, hb, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [afterLookup, HoareLookupInput.restore_owned]
      · exact HoareLookupWriters.state_position (values v) hl addr _ i hi
      · simp only [HoareLookupContract.owned, ite_true, List.mem_append, strideWires,
          List.mem_map, List.mem_range, values]
        exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
    · apply hf (v "accBase" + (3 * i + 1), b.testBit i)
      apply List.mem_append_left
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨(3 * i + 1, b.testBit i), List.mem_append_left _ ?_, rfl⟩
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    · apply hfr (v "accBase" + (3 * i + 2), false)
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  · intro k hk
    apply hfr (nextBase v + k, false)
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  · exact hfr _ List.mem_cons_self

/-- The lookup marginal omits only its own fresh record interval. -/
theorem lookup_released_bounds (v : String → Nat) (q : Nat)
    (hq : q ∈ HoareLookupCoherentUse.released (values v)) :
    HoareLoop4LookupPrefix.tailBase v ≤ q ∧ q < nextBase v ∧ q < v "dim" := by
  obtain ⟨hq, ho⟩ := List.mem_filter.mp hq
  have hr := mem_restWires _ _ _ hq
  have ho := of_decide_eq_true ho
  have hs : HoareLookupContract.owned (values v) true =
      HoareLookupContract.owned (values v) false ++
        strideWires (HoareLoop4LookupPrefix.tailBase v) 1
          (HoareLookupWriters.records (values v)) := by
    simp only [HoareLookupContract.owned, ite_true, Bool.false_eq_true, ite_false,
      List.append_nil, values]
  rw [hs, List.mem_append] at ho
  have hm := ho.resolve_left hr.2
  obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
  have hk := List.mem_range.mp hk
  simp only [Nat.one_mul] at he
  exact ⟨by omega, by unfold nextBase; omega, hr.1⟩


noncomputable def discarded (v : String → Nat) : List Nat :=
  HoareCompareCoherentUse.released (v "accBase") (v "f" + 1) (nextBase v) (v "dim") ++
    HoareLookupCoherentUse.released (values v)


def statement : Circ := match HoareLoop4Window.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _
      (.seq (.cif _ (.seq lookup (.seq cmp _))) _))))))))) => .seq lookup cmp
  | _ => .skip

theorem source_shape :
    statement = .seq HoareLoop4LookupPrefix.comparisonLookup HoareLoop4Compare.statement := rfl

/-- Both extracted calls lower at a common fuel, in their actual execution order. -/
theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (hf : 1 ≤ v "f") :
    (elabAt gGadgets aenv (G + 18) (callEnv v) statement).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some
        (.useq (HoareLookupContract.command (values v) (arrAt aenv "Tanf"))
          (HoareCompareSource.sourceCommand (v "dim") (v "accBase") (v "f" + 1)
            (nextBase v))) := by
  rw [source_shape, elab_seq]
  apply FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
  · exact HoareLoop4ComparisonLookup.lower (G + 4) v aenv
  · exact HoareLoop4Compare.lower G v aenv hf


#verify_clean frame_preserved
#verify_clean comparator_input
#verify_clean lookup_released_bounds
#verify_clean source_shape
#verify_clean lower

end FormalRV.Audit.Gidney2025.HoareLoop4LookupCompare
