import FormalRV.Audit.AliceBob.Semantic.Reduce.ReduceSource
import FormalRV.Audit.AliceBob.Semantic.Unreduce.UnreduceSource
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeLoop2Pairs

/-!
# The `abReduce` and `abUnreduce` rows on pairs of members

This module reads Gidney2025's parsed `gLoop2` and `gUnloop2` rows on pairs of their members, for any
command that satisfies the row: with the loop's records forgotten, the command moves every pair of input
labels to the pair of output labels (`loop2_pair_of_block`, `unloop2_pair_of_block`). The row, its family,
its labels and its amplitude table `ampC` are Gidney2025's; the command enters only through its `Block`.

`reduce_pair` and `unreduce_pair` are the two statements at the lowered bodies of `abReduce` and
`abUnreduce` (`Reduce.command`, `Unreduce.command`), whose blocks are `Reduce.loopRow_block` and
`Unreduce.loopRow_block`.

It follows Gidney2025's `OnePrimeLoop2Pairs`, which proves `l2_pair` and `u2_pair` for the lowered bodies
of `gLoop2` and `gUnloop2`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.OnePrimeFramed (ampC ampC_lookup enc2_inj)

section loop2
open HoareLoop2Coherent

/-- Gidney2025's `gLoop2` row on a pair of its members, for a command that satisfies the row -/
theorem loop2_pair_of_block (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (C : BaseCom dim) (hC : Block loopRow gDefs (fuel F D cl) c dim C)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (p q : Index) (hp : p ∈ indices dim D cl modulus) (hq : q ∈ indices dim D cl modulus) :
    forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (c_eval C (outerOf dim (labL D cl dlogBase cb p.1 p.2) (labL D cl dlogBase cb q.1 q.2))) =
      forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (outerOf dim (labL D cl dlogBase cb p.1 (valT D cl modulus p.2 (D - cl)))
          (labL D cl dlogBase cb q.1 (valT D cl modulus q.2 (D - cl)))) := by
  have hva (α : ℕ → ℂ) : Values (ampC c α) dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires _ (ampC c 0) dim D cl modulus dlogBase cb (hva 0) (hr 0)
  have h2 : 2 ≤ D + cl := by have := h.cl2; omega
  refine HoareOnePrimeCoherent.family_pair loopRow gDefs (fuel F D cl) dim (ampC c)
    C _ _ _ source_fields.1 source_fields.2 rfl rfl
    (indices dim D cl modulus) (encode dim)
    (fun p hp q hq e ↦ enc2_inj dim p q ((mem_indices _ _ _ _ p).mp hp).1
      ((mem_indices _ _ _ _ q).mp hq).1 e)
    (fun p ↦ labL D cl dlogBase cb p.1 p.2)
    (fun p ↦ labL D cl dlogBase cb p.1 (valT D cl modulus p.2 (D - cl)))
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ hC α (hr α)) p q hp hq
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) h input rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [input_basis (fuel F D cl) (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) h output rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [output_basis F (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · unfold restWires
    apply List.filter_congr
    intro w _
    rw [decide_eq_decide]
    rw [family_mem (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) h output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb (hva α) a e) h.clD h2),
      family_mem (fuel F D cl) c dim D cl modulus dlogBase cb hv h output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb hv a e) h.clD h2)]

/-- the `abReduce` row on a pair of its members -/
theorem reduce_pair (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (p q : Index) (hp : p ∈ indices dim D cl modulus) (hq : q ∈ indices dim D cl modulus) :
    forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (c_eval (Reduce.command dim D cl modulus dlogBase cb)
          (outerOf dim (labL D cl dlogBase cb p.1 p.2) (labL D cl dlogBase cb q.1 q.2))) =
      forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (outerOf dim (labL D cl dlogBase cb p.1 (valT D cl modulus p.2 (D - cl)))
          (labL D cl dlogBase cb q.1 (valT D cl modulus q.2 (D - cl)))) :=
  loop2_pair_of_block F c dim D cl modulus dlogBase cb _
    (Reduce.loopRow_block F c dim D cl modulus dlogBase cb hv) hv hr p q hp hq

end loop2

section unloop2
open HoareUnloop2Coherent
open HoareLoop2Coherent (labL)

/-- Gidney2025's `gUnloop2` row on a pair of its members, for a command that satisfies the row -/
theorem unloop2_pair_of_block (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (C : BaseCom dim) (hC : Block loopRow gDefs (fuel F D cl) c dim C)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (p q : Index) (hp : p ∈ indices dim D) (hq : q ∈ indices dim D) :
    forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (c_eval C
          (outerOf dim (labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
            (labL D cl dlogBase cb q.1 (valF D cl modulus q.2)))) =
      forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (outerOf dim (labL D cl dlogBase cb p.1 p.2) (labL D cl dlogBase cb q.1 q.2)) := by
  have hva (α : ℕ → ℂ) : Values (ampC c α) dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires _ (ampC c 0) dim D cl modulus dlogBase cb (hva 0) (hr 0)
  have h2 : 2 ≤ D + cl := by have := h.cl2; omega
  refine HoareOnePrimeCoherent.family_pair loopRow gDefs (fuel F D cl) dim (ampC c)
    C _ _ _ source_fields.1 source_fields.2 rfl rfl
    (indices dim D) (encode dim)
    (fun p hp q hq e ↦ enc2_inj dim p q ((mem_indices _ _ p).mp hp).1
      ((mem_indices _ _ q).mp hq).1 e)
    (fun p ↦ labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
    (fun p ↦ labL D cl dlogBase cb p.1 p.2)
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ hC α (hr α)) p q hp hq
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) input rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [input_basis F (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) output rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [output_basis (fuel F D cl) (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · unfold restWires
    apply List.filter_congr
    intro w _
    rw [decide_eq_decide]
    rw [family_mem (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb (hva α) a e) h.clD h2),
      family_mem (fuel F D cl) c dim D cl modulus dlogBase cb hv output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb hv a e) h.clD h2)]

/-- the `abUnreduce` row on a pair of its members -/
theorem unreduce_pair (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (p q : Index) (hp : p ∈ indices dim D) (hq : q ∈ indices dim D) :
    forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (c_eval (Unreduce.command dim D cl modulus dlogBase cb)
          (outerOf dim (labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
            (labL D cl dlogBase cb q.1 (valF D cl modulus q.2)))) =
      forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (outerOf dim (labL D cl dlogBase cb p.1 p.2) (labL D cl dlogBase cb q.1 q.2)) :=
  unloop2_pair_of_block F c dim D cl modulus dlogBase cb _
    (Unreduce.loopRow_block F c dim D cl modulus dlogBase cb hv) hv hr p q hp hq

end unloop2

#verify_clean loop2_pair_of_block
#verify_clean reduce_pair
#verify_clean unloop2_pair_of_block
#verify_clean unreduce_pair

end FormalRV.Audit.AliceBob.Semantic.OnePrime
