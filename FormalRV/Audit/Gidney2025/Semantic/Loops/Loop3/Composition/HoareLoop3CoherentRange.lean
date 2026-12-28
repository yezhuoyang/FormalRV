import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InnerFamilyStep
import FormalRV.QParamSpec.Hoare.Record.RecordPackedSequence

/-!
# Third-loop inner range from conditional coherent child rows

This module states the actual third-loop inner range, composed from its conditional coherent child rows.
`familyState` and `invariant` define the range invariant on finite coherent families, `singleton_classical`
and `singleton_branch` treat a single family member, and `exact_input` shows that the invariant holds before
the first iteration.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3CoherentRange

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (values slot)
open HoareLoop3InnerState (inner)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3A2InnerInvariant (accumulator)
open HoareLoop3InnerFamily (evolve)
open HoareLoop3InnerFamilyStep (weight records records_length records_succ)
open HoareLoop3InnerMarginal (scratch usedScratch selectedTarget)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

noncomputable def familyState (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    {I : Type} (S : Finset I) (x r : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (k m : Nat) : DensityMat (v "dim") :=
  weight k • superOf (v "dim") S (evolve T Q c v j S x r a f k m).1
    (evolve T Q c v j S x r a f k m).2

noncomputable def invariant (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    {I : Type} (S : Finset I) (x r : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (k : Nat) : Predicate (v "dim") := fun rho ↦
  ClassicalOnWires (v "dim") (records v j k) rho ∧
    ∀ m, m < 2 ^ k → forgetRest (v "dim") (usedScratch v j k)
        (RecordPackedSequence.branch (v "dim") (records v j k) m rho) =
      forgetRest (v "dim") (usedScratch v j k) (familyState T Q c v j S x r a f k m)

theorem singleton_classical (dim q : Nat) (rho : DensityMat dim) :
    ClassicalOnWires dim [q] rho ↔ RecordPartition.ClassicalOn dim q 1 rho := by
  simpa [strideWires] using! classicalOnWires_stride dim q 1 rho

theorem singleton_branch (dim q : Nat) (n : Fin (2 ^ 1)) (rho : DensityMat dim) :
    RecordPackedSequence.branch dim [q] n.val rho =
      RecordPartition.branch dim q 1 n rho := by
  simp only [RecordPackedSequence.branch, RecordPartition.branch, RecordPartition.projector,
    strideWires, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero]


theorem exact_input (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    {I : Type} (S : Finset I) (x r : I → Nat) (a : I → ℂ) (f : I → Nat → Bool) :
    invariant T Q c v j S x r a f 0 (superOf (v "dim") S a f) := by
  constructor
  · change superOf (v "dim") S a f = ∑ m : Fin 1, bandProj (v "dim") [] (Nat.testBit m.val) *
      superOf (v "dim") S a f * (bandProj (v "dim") [] (Nat.testBit m.val))ᴴ
    simp [bandProj]
  · intro m hm
    simp [records, usedScratch, familyState, weight, evolve, RecordPackedSequence.branch,
      bandProj]


#verify_clean singleton_classical
#verify_clean singleton_branch
#verify_clean exact_input

end FormalRV.Audit.Gidney2025.HoareLoop3CoherentRange
