import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohRow
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.HoareOnePrimeTools

/-!
# Coherent `gLoop1` row on pairs of members

This module proves `l1_pair`: the coherent `gLoop1` row read by a caller on pairs of its members.
Polarized over its amplitude table (`family_pair`), the row moves every pair of window-`0` labels to the
pair of window-`W1` labels once the loop's records are forgotten.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL1Req)
open HoareLoop1LookupContract (recordStride loop_layout_of_requires)
open HoareLoop1Contract (fuel input output indices encode amplitude context family_vector
  input_basis output_basis context_values context_z context_y context_x0 mem_indices
  encode_injective ampCtx ampCtx_values family_mem output_wires valuesC assumes_shape
  ensures_shape dl_eq_accumulator Index)

/-- The `gLoop1` row on a pair of its members. -/
theorem l1_pair (F : Nat) (cc0 : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, cc0.lookupVar s = (v s : ℂ))
    (ht : ∀ n, cc0.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hr : ∀ α, SProp'.holds gDefs (fuel F v) (ampCtx cc0 v α) gL1Req.requires)
    (T : HoareDlogTables.Tables) (hT : T.At cc0)
    (p q : Index) (hp : p ∈ indices v) (hq : q ∈ indices v) :
    forgetRest (v "dim")
        (restWires (v "dim") (Ket.wires gDefs (fuel F v) cc0 (HoareLoop1Contract.family output)))
        (c_eval (HoareLoop1Lowering.command v aenv)
          (outerOf (v "dim") (lab v (arrAt aenv "Tanf") (fun r ↦ p.1.testBit r) p.2.2 p.2.1 0)
            (lab v (arrAt aenv "Tanf") (fun r ↦ q.1.testBit r) q.2.2 q.2.1 0))) =
      forgetRest (v "dim")
        (restWires (v "dim") (Ket.wires gDefs (fuel F v) cc0 (HoareLoop1Contract.family output)))
        (outerOf (v "dim")
          (lab v (arrAt aenv "Tanf") (fun r ↦ p.1.testBit r) p.2.2 p.2.1 (v "W1"))
          (lab v (arrAt aenv "Tanf") (fun r ↦ q.1.testBit r) q.2.2 q.2.1 (v "W1"))) := by
  have hva (α : Nat → ℂ) := ampCtx_values cc0 v hv α
  have hta (α : Nat → ℂ) : ∀ n, (ampCtx cc0 v α).lookupArr "Tanf" n =
      (arrAt aenv "Tanf" n : ℂ) := fun n ↦ by
    simpa [ampCtx, Ctx.withVar, Ctx.lookupArr] using! ht n
  have G := geo_of v (loop_layout_of_requires _ (ampCtx cc0 v 0) v (hva 0) (hr 0))
  have hamp (α : Nat → ℂ) (p : Index) : amplitude (ampCtx cc0 v α) v p = α (encode v p) := by
    simp [amplitude, ampCtx, Ctx.lookupAmp]
  refine HoareOnePrimeCoherent.family_pair gL1Req gDefs (fuel F v) (v "dim") (ampCtx cc0 v)
    (HoareLoop1Lowering.command v aenv) _ _ _ assumes_shape ensures_shape rfl rfl (indices v)
    (encode v) (fun p hp q hq h ↦ encode_injective v p q hp hq h)
    (fun p ↦ lab v (arrAt aenv "Tanf") (fun r ↦ p.1.testBit r) p.2.2 p.2.1 0)
    (fun p ↦ lab v (arrAt aenv "Tanf") (fun r ↦ p.1.testBit r) p.2.2 p.2.1 (v "W1"))
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_)
    (fun α ↦ l1_blockAt F _ v aenv (hva α) (hta α) (hr α) T hT) p q hp hq
  · rw [family_vector (fuel F v) (ampCtx cc0 v α) v (hva α) input rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [hamp, input_basis (fuel F v) _ v (context_values _ v (hva α) p) G _ p.1 p.2.1 p.2.2
      (context_z _ _) (context_y _ _) (context_x0 _ _) ((mem_indices v p).mp hp).1]
  · rw [family_vector (fuel F v) (ampCtx cc0 v α) v (hva α) output rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    obtain ⟨hz, hy, hx⟩ := (mem_indices v p).mp hp
    rw [hamp, output_basis F _ v (context_values _ v (hva α) p) G T hT _ p.1 p.2.1 p.2.2
      (context_z _ _) (context_y _ _) (context_x0 _ _) hz hx
      (dl_eq_accumulator F _ v (hva α) (hr α) aenv (hta α) T hT p.2.1 p.2.2 hy hx (v "W1")
        le_rfl)]
  · unfold restWires
    apply List.filter_congr
    intro w _
    rw [decide_eq_decide]
    rw [family_mem (fuel F v) (ampCtx cc0 v α) v (hva α) output _
        (fun a b d ↦ output_wires _ _ v (valuesC _ v (hva α) a b d) G.D2),
      family_mem (fuel F v) cc0 v hv output _
        (fun a b d ↦ output_wires _ _ v (valuesC cc0 v hv a b d) G.D2)]

#verify_clean l1_pair

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
