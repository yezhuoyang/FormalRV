import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReduceStagePairs
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeLoop2Stage

/-!
# `abReduce` and `abUnreduce` as branch-invariant stages

This module turns a command that satisfies Gidney2025's parsed `gLoop2` row, or its `gUnloop2` row, into a
stage of the branch invariant `BrInv` (`loop2_stage_of_block`, `unloop2_stage_of_block`): a label is
admitted when it is the loop's label at its canonical member (`canon2`, `canonU`), and the stage moves it
to the loop's output label at that member, forgetting the loop's records. The stage is built from the row
on pairs of members (`loop2_pair_of_block`, `unloop2_pair_of_block`). The region `Reg2`, the canonical
members and the label lemmas `l2_spect`, `l2_reg`, `u2_spect`, `u2_reg` are Gidney2025's.

`reduce_stage` and `unreduce_stage` are the two stages at the lowered bodies of `abReduce` and
`abUnreduce` (`Reduce.command`, `Unreduce.command`).

It follows Gidney2025's `OnePrimeLoop2Stage`, which proves `l2_stage` and `u2_stage` for the lowered
bodies of `gLoop2` and `gUnloop2`.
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
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.HoareLoop3Coherent (BrInv)
open FormalRV.Audit.Gidney2025.OnePrimeFramed (ampC Reg2 canon2 canon2_x canon2_spect l2_spect l2_reg
  u2_spect u2_reg canonU CAdm stage_canon)

section stage
open HoareLoop2Coherent

/-- a command that satisfies Gidney2025's `gLoop2` row, as a stage of the branch invariant -/
theorem loop2_stage_of_block (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (C : BaseCom dim) (hC : Block loopRow gDefs (fuel F D cl) c dim C)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (W B : List Nat) (hW : ∀ w ∈ W, w < dim) (hB : ∀ w ∈ B, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hBreg : ∀ w ∈ B, ¬ Reg2 D cl dlogBase cb w)
    (hWreg : ∀ w ∈ W, ¬ Reg2 D cl dlogBase cb w)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, CAdm (dim := dim) (indices dim D cl modulus)
      (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 p.2) (canon2 dim dlogBase D) (lab m x)) :
    BrInv W (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)) ++ B) T amp
      (fun m x ↦ HoareLoop2Coherent.labL D cl dlogBase cb (canon2 dim dlogBase D (lab m x)).1
        (valT D cl modulus (canon2 dim dlogBase D (lab m x)).2 (D - cl)))
      (c_eval C rho) := by
  have hva (α : ℕ → ℂ) : Values (ampC c α) dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires _ (ampC c 0) dim D cl modulus dlogBase cb (hva 0) (hr 0)
  have hfit : dlogBase + 3 * (D + 2) ≤ dim := by
    have := h.records_after; have := h.records_fit; omega
  have hRrec (w : Nat)
      (hw : w ∈ restWires dim (Ket.wires gDefs (fuel F D cl) c (family output))) :
      Reg2 D cl dlogBase cb w :=
    Or.inr (rest_is_record (fuel F D cl) c dim D cl modulus dlogBase cb hv h w hw)
  exact stage_canon W B _ hW hB (fun w hw ↦ restWires_lt _ _ w hw) hWB
    (fun w hw q hq he ↦ hWreg q hq (he ▸ hRrec w hw)) (indices dim D cl modulus)
    (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 p.2)
    (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 (valT D cl modulus p.2 (D - cl)))
    (canon2 dim dlogBase D) C
    (fun p hp q hq ↦ loop2_pair_of_block F c dim D cl modulus dlogBase cb C hC hv hr p q hp hq)
    (fun f f' hag hf ↦ by
      rw [mem_indices] at hf ⊢
      exact ⟨bitWord_lt _ _, by
        rw [← canon2_x dim D cl dlogBase cb B hBreg hfit f f' hag]; exact hf.2⟩)
    (fun f w hw hwd ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ w = f w
      rw [l2_spect D cl dlogBase cb _ _ w (hBreg w hw), canon2_spect _ _ _ f w hwd])
    (fun f f' hag q hq hqB ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ q = HoareLoop2Coherent.labL D cl dlogBase cb _ _ q
      by_cases hreg : Reg2 D cl dlogBase cb q
      · rw [l2_reg D cl dlogBase cb _ (canon2 dim dlogBase D f').1 _ q hreg,
          canon2_x dim D cl dlogBase cb B hBreg hfit f f' hag]
      · rw [l2_spect D cl dlogBase cb _ _ q hreg, l2_spect D cl dlogBase cb _ _ q hreg,
          canon2_spect _ _ _ f q hq, canon2_spect _ _ _ f' q hq]
        exact hag q hq hqB)
    (fun f w hw hwd ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ w = f w
      rw [l2_spect D cl dlogBase cb _ _ w (hBreg w hw), canon2_spect _ _ _ f w hwd])
    (fun f _ w hw ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ w = f w
      rw [l2_spect D cl dlogBase cb _ _ w (hWreg w hw), canon2_spect _ _ _ f w (hW w hw)])
    (fun f f' hag q hq hqB ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ q = HoareLoop2Coherent.labL D cl dlogBase cb _ _ q
      by_cases hreg : Reg2 D cl dlogBase cb q
      · rw [l2_reg D cl dlogBase cb _ (canon2 dim dlogBase D f').1 _ q hreg,
          canon2_x dim D cl dlogBase cb B hBreg hfit f f' hag]
      · rw [l2_spect D cl dlogBase cb _ _ q hreg, l2_spect D cl dlogBase cb _ _ q hreg,
          canon2_spect _ _ _ f q hq, canon2_spect _ _ _ f' q hq]
        exact hag q hq hqB)
    T amp lab rho I hlab

/-- `abReduce` as a stage of the branch invariant, from its parsed row -/
theorem reduce_stage (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (W B : List Nat) (hW : ∀ w ∈ W, w < dim) (hB : ∀ w ∈ B, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hBreg : ∀ w ∈ B, ¬ Reg2 D cl dlogBase cb w)
    (hWreg : ∀ w ∈ W, ¬ Reg2 D cl dlogBase cb w)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, CAdm (dim := dim) (indices dim D cl modulus)
      (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 p.2) (canon2 dim dlogBase D) (lab m x)) :
    BrInv W (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)) ++ B) T amp
      (fun m x ↦ HoareLoop2Coherent.labL D cl dlogBase cb (canon2 dim dlogBase D (lab m x)).1
        (valT D cl modulus (canon2 dim dlogBase D (lab m x)).2 (D - cl)))
      (c_eval (Reduce.command dim D cl modulus dlogBase cb) rho) :=
  loop2_stage_of_block F c dim D cl modulus dlogBase cb _
    (Reduce.loopRow_block F c dim D cl modulus dlogBase cb hv) hv hr W B hW hB hWB hBreg hWreg
    T amp lab rho I hlab

end stage

#verify_clean loop2_stage_of_block
#verify_clean reduce_stage

section ustage
open HoareUnloop2Coherent

/-- a command that satisfies Gidney2025's `gUnloop2` row, as a stage of the branch invariant -/
theorem unloop2_stage_of_block (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (C : BaseCom dim) (hC : Block loopRow gDefs (fuel F D cl) c dim C)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (W B : List Nat) (hW : ∀ w ∈ W, w < dim) (hB : ∀ w ∈ B, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hBreg : ∀ w ∈ B, ¬ Reg2 D cl dlogBase cb w)
    (hWreg : ∀ w ∈ W, ¬ Reg2 D cl dlogBase cb w)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, CAdm (dim := dim) (indices dim D)
      (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
      (canonU dim dlogBase D cl modulus) (lab m x)) :
    BrInv W (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)) ++ B) T amp
      (fun m x ↦ HoareLoop2Coherent.labL D cl dlogBase cb (canonU dim dlogBase D cl modulus (lab m x)).1
        (canonU dim dlogBase D cl modulus (lab m x)).2)
      (c_eval C rho) := by
  have hva (α : ℕ → ℂ) : Values (ampC c α) dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires _ (ampC c 0) dim D cl modulus dlogBase cb (hva 0) (hr 0)
  have hfit : dlogBase + 3 * (D + 2) ≤ dim := by
    have := h.records_after; have := h.records_fit; omega
  have hRrec (w : Nat)
      (hw : w ∈ restWires dim (Ket.wires gDefs (fuel F D cl) c (family output))) :
      Reg2 D cl dlogBase cb w :=
    Or.inr (rest_is_record (fuel F D cl) c dim D cl modulus dlogBase cb hv h w hw)
  have hx (f f' : Nat → Bool) (hag : ∀ w, w < dim → w ∉ B → f w = f' w) :
      (canonU dim dlogBase D cl modulus f).2 = (canonU dim dlogBase D cl modulus f').2 := by
    unfold canonU
    rw [canon2_x dim D cl dlogBase cb B hBreg hfit f f' hag]
  have hsp (f : Nat → Bool) (w : Nat) (hw : w < dim) :
      (canonU dim dlogBase D cl modulus f).1.testBit w = f w := canon2_spect dim dlogBase D f w hw
  exact stage_canon W B _ hW hB (fun w hw ↦ restWires_lt _ _ w hw) hWB
    (fun w hw q hq he ↦ hWreg q hq (he ▸ hRrec w hw)) (indices dim D)
    (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
    (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 p.2)
    (canonU dim dlogBase D cl modulus) C
    (fun p hp q hq ↦ unloop2_pair_of_block F c dim D cl modulus dlogBase cb C hC hv hr p q hp hq)
    (fun f f' hag hf ↦ by
      rw [mem_indices] at hf ⊢
      exact ⟨bitWord_lt _ _, by rw [← hx f f' hag]; exact hf.2⟩)
    (fun f w hw hwd ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ w = f w
      rw [u2_spect D cl dlogBase cb _ _ w (hBreg w hw), hsp f w hwd])
    (fun f f' hag q hq hqB ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ q = HoareLoop2Coherent.labL D cl dlogBase cb _ _ q
      by_cases hreg : Reg2 D cl dlogBase cb q
      · rw [u2_reg D cl dlogBase cb _ (canonU dim dlogBase D cl modulus f').1 _ q hreg, hx f f' hag]
      · rw [u2_spect D cl dlogBase cb _ _ q hreg, u2_spect D cl dlogBase cb _ _ q hreg,
          hsp f q hq, hsp f' q hq]
        exact hag q hq hqB)
    (fun f w hw hwd ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ w = f w
      rw [u2_spect D cl dlogBase cb _ _ w (hBreg w hw), hsp f w hwd])
    (fun f _ w hw ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ w = f w
      rw [u2_spect D cl dlogBase cb _ _ w (hWreg w hw), hsp f w (hW w hw)])
    (fun f f' hag q hq hqB ↦ by
      show HoareLoop2Coherent.labL D cl dlogBase cb _ _ q = HoareLoop2Coherent.labL D cl dlogBase cb _ _ q
      by_cases hreg : Reg2 D cl dlogBase cb q
      · rw [u2_reg D cl dlogBase cb _ (canonU dim dlogBase D cl modulus f').1 _ q hreg, hx f f' hag]
      · rw [u2_spect D cl dlogBase cb _ _ q hreg, u2_spect D cl dlogBase cb _ _ q hreg,
          hsp f q hq, hsp f' q hq]
        exact hag q hq hqB)
    T amp lab rho I hlab

/-- `abUnreduce` as a stage of the branch invariant, from its parsed row -/
theorem unreduce_stage (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (W B : List Nat) (hW : ∀ w ∈ W, w < dim) (hB : ∀ w ∈ B, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hBreg : ∀ w ∈ B, ¬ Reg2 D cl dlogBase cb w)
    (hWreg : ∀ w ∈ W, ¬ Reg2 D cl dlogBase cb w)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, CAdm (dim := dim) (indices dim D)
      (fun p ↦ HoareLoop2Coherent.labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
      (canonU dim dlogBase D cl modulus) (lab m x)) :
    BrInv W (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)) ++ B) T amp
      (fun m x ↦ HoareLoop2Coherent.labL D cl dlogBase cb (canonU dim dlogBase D cl modulus (lab m x)).1
        (canonU dim dlogBase D cl modulus (lab m x)).2)
      (c_eval (Unreduce.command dim D cl modulus dlogBase cb) rho) :=
  unloop2_stage_of_block F c dim D cl modulus dlogBase cb _
    (Unreduce.loopRow_block F c dim D cl modulus dlogBase cb hv) hv hr W B hW hB hWB hBreg hWreg
    T amp lab rho I hlab

end ustage

#verify_clean unloop2_stage_of_block
#verify_clean unreduce_stage

end FormalRV.Audit.AliceBob.Semantic.OnePrime
