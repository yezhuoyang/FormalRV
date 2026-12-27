import FormalRV.QParamSpec.Hoare.Record.RecordOrderSelection
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3OuterCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InitCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Readout.HoareLoop3FinalReadout
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2ParentContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Parsed third-loop body on coherent families of exponent inputs

This module concerns the actual parsed third-loop body on coherent families of exponent inputs. `post` is the
coherent postcondition and `packedPost` the same postcondition with the saved readings packed by physical
record band, related by `post_to_packed`. It also proves `HoareLoop3FinalReadout.fold_zero` and
`initial_scratch_before`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3FinalReadout

open FormalRV.Framework FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf update_false_of_false)
open HoareLoop3Layout (Layout)
open HoareLoop3InnerState (inner)
open HoareLoop3RoundState (boundary helperValue)
open HoareReadoutContracts (Geometry)
open HoareAdderReadoutChain (readoutValues)
open MzOutcomes (mzFold mzFold_succ mzAct)

theorem fold_zero (base stride cb W : Nat) (f : Nat → Bool)
    (hd : ∀ k < W, f (base + stride * k) = false)
    (hr : ∀ k < W, f (cb + k) = false) : mzFold base stride cb W f = f := by
  induction W with
  | zero => rfl
  | succ W ih =>
    rw [mzFold_succ, ih (fun k hk ↦ hd k (by omega)) (fun k hk ↦ hr k (by omega))]
    unfold mzAct
    rw [hd W (by omega), update_false_of_false f _ (hr W (by omega)),
      update_false_of_false f _ (hd W (by omega))]


#verify_clean fold_zero

end FormalRV.Audit.Gidney2025.HoareLoop3FinalReadout

namespace FormalRV.Audit.Gidney2025.HoareLoop3ParentCoherent

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3InnerState (inner)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3InitCoherent (scratch output)
open HoareLoop3InitFrame (inputCells)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)


theorem initial_scratch_before (v : String → Nat) :
    ∀ q ∈ scratch v, HoareLoop3OuterClassical.InitialScratch v q := by
  intro q hq
  have hq' := (HoareLoop3InitCoherent.scratch_mem v q).mp hq
  exact ⟨hq'.1, by
    simpa only [HoareLoop3Layout.stepBase, Nat.sub_self, Nat.zero_mul, Nat.mul_zero,
      Nat.add_zero] using! hq'.2⟩

noncomputable def post (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool) :
    Predicate (v "dim") :=
  fun rho ↦ ClassicalOnWires (v "dim")
          (HoareLoop3OuterFamily.records v (v "W3a" - 2)) rho ∧
        ∀ m : Fin (2 ^ (HoareLoop3OuterFamily.records v (v "W3a" - 2)).length),
          forgetRest (v "dim") (HoareLoop3OuterFamily.scratch v (v "W3a" - 2) ++ scratch v)
              (RecordPackedSequence.branch (v "dim")
                (HoareLoop3OuterFamily.records v (v "W3a" - 2)) m.val rho) =
            forgetRest (v "dim") (HoareLoop3OuterFamily.scratch v (v "W3a" - 2) ++ scratch v)
              (HoareLoop3OuterCompose.familyState T Q c v S x a
                (fun i ↦ output v (arrAt aenv "Tanf") (f i)) (v "W3a" - 2) m.val)


#verify_clean initial_scratch_before
open RecordOrderSelection (reorderReading reorderReading_lt branch_reorder classical_perm)

/-- The same coherent postcondition with the saved readings packed by physical record band. -/
noncomputable def packedPost (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool) :
    Predicate (v "dim") := fun rho ↦
  ClassicalOnWires (v "dim") (Loop3SavedRecordSource.selected v) rho ∧
    ∀ m : Fin (2 ^ (Loop3SavedRecordSource.selected v).length),
      forgetRest (v "dim") (HoareLoop3OuterFamily.scratch v (v "W3a" - 2) ++ scratch v)
          (RecordPackedSequence.branch (v "dim") (Loop3SavedRecordSource.selected v) m.val rho) =
        forgetRest (v "dim") (HoareLoop3OuterFamily.scratch v (v "W3a" - 2) ++ scratch v)
          (HoareLoop3OuterCompose.familyState T Q c v S x a
            (fun i ↦ output v (arrAt aenv "Tanf") (f i)) (v "W3a" - 2)
            (reorderReading (HoareLoop3OuterFamily.records v (v "W3a" - 2))
              (Loop3SavedRecordSource.selected v) m.val))

theorem post_to_packed (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (h : HoareLoop3Layout.Layout v)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (rho : DensityMat (v "dim")) (hp : post T Q c v aenv S x a f rho) :
    packedPost T Q c v aenv S x a f rho := by
  have perm := HoareLoop3OuterFamily.records_perm_selected v
  have nodup := (Loop3SavedRecordSource.selected_properties v h).2.1
  refine ⟨classical_perm (v "dim") _ _ perm nodup rho hp.1, ?_⟩
  intro m
  rw [← branch_reorder (v "dim") _ _ m.val perm nodup rho]
  exact hp.2 ⟨_, reorderReading_lt _ _ m.val⟩


#verify_clean post_to_packed
end FormalRV.Audit.Gidney2025.HoareLoop3ParentCoherent
