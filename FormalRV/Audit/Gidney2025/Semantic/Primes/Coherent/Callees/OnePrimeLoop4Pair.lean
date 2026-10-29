import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopRow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4FramedConsume
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeLoop2Pairs

/-!
# Fourth-loop row on pairs of members

This module reads the fourth loop's parsed row on pairs of its members, polarized over its amplitude table
(`family_pair`): with the loop's records forgotten, every pair of input labels moves to the pair of output
labels. `l4_pair` states it for the `gLoop4` row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL4Req)
open HoareLoop4StepCells (rowIdx rowEnc rowEnc_injective pLab loop_framed_assumes
  loop_framed_ensures in_vectorL out_vectorL out_restL loop_blockAt)
open HoareLoop4Admission (stepSize)
open HoareLoop4LoopLabels (accumulator)
open HoareAddNoCarryCoherent (recs)
open HoareDlogTables (Tables)

/-- the `gLoop4` row on a pair of its members -/
theorem l4_pair (F : Nat) (cc : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cc)
    (hr : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel F v) (ampC cc α) gL4Req.requires)
    (hi : v "i" < v "P") (p q : HoareLoop4Family.Index) (hp : p ∈ rowIdx v)
    (hq : q ∈ rowIdx v) :
    forgetRest (v "dim") (recs (v "cb") (v "W4" * stepSize v))
        (c_eval (HoareLoop4LoopLowering.command v aenv tb)
          (outerOf (v "dim") (pLab v p (accumulator T v p 0)) (pLab v q (accumulator T v q 0)))) =
      forgetRest (v "dim") (recs (v "cb") (v "W4" * stepSize v))
        (outerOf (v "dim") (pLab v p (accumulator T v p (v "W4")))
          (pLab v q (accumulator T v q (v "W4")))) := by
  have hva (α : ℕ → ℂ) : ∀ s, (ampC cc α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  have hg := HoareLoop4LoopAdmission.guard_of_requires F (ampC cc 0) v (hva 0) (hr 0)
  have htp := HoareLoop4LoopAdmission.trunc_pos_of_requires F (ampC cc 0) v (hva 0) (hr 0)
    (arrAt aenv "Tanf") (fun n ↦ ht n) T hT
  refine HoareOnePrimeCoherent.family_pair gL4Req gDefs (HoareLoop4StepCells.fuel F v) (v "dim")
    (ampC cc) (HoareLoop4LoopLowering.command v aenv tb) _ _ _ loop_framed_assumes
    loop_framed_ensures rfl rfl (rowIdx v) (rowEnc v)
    (fun p hp q hq e ↦ rowEnc_injective v p q hp hq e)
    (fun p ↦ pLab v p (accumulator T v p 0)) (fun p ↦ pLab v p (accumulator T v p (v "W4")))
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ out_restL _ (ampC cc α) v (hva α) hg htp)
    (fun α ↦ loop_blockAt F (ampC cc α) v aenv tb (hva α) (fun n ↦ ht n) (fun n ↦ hb n) T hT (hr α)
      hi) p q hp hq
  · rw [in_vectorL _ (ampC cc α) T v (hva α) hg htp]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    simp only [HoareLoop4StepCells.rowAmp, ampC_lookup]
  · rw [out_vectorL F (ampC cc α) T v (hva α) hg htp hT]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    simp only [HoareLoop4StepCells.rowAmp, ampC_lookup]

#verify_clean l4_pair

end FormalRV.Audit.Gidney2025.OnePrimeFramed
