import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeLoop2Pairs
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeCanon

/-!
# The second loop and its reversal as branch-invariant stages

This module turns the second loop and its reversal into stages of the branch invariant: a label is admitted
when it is the loop's label at its canonical member `canon2` (its own spectator word, its rail-1 word), and
the loop's label reads the spectator word only off its own bands (`l2_spect`, `u2_spect`). `l2_stage` and
`u2_stage` give the forward and reverse second loop as stages, from their parsed rows.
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
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open ResourceProof (gDefs)
open HoareLoop3Coherent (BrInv)

/-- the bands the second loop names: its dlog register and its record band -/
def Reg2 (D cl dlogBase cb q : Nat) : Prop :=
  (dlogBase ≤ q ∧ q < dlogBase + 3 * (D + 2)) ∨ (cb ≤ q ∧ q < cb + (D - cl) * (D + cl - 2))

/-- the canonical member of a label: its spectator word and its rail-1 word -/
noncomputable def canon2 (dim dlogBase D : Nat) (f : Nat → Bool) : Nat × Nat :=
  (bitWord f dim, bitWord (fun k ↦ f (dlogBase + 1 + 3 * k)) (D + 2))

section labels
variable (D cl dlogBase cb : Nat)

theorem l2_spect (z x q : Nat) (hq : ¬ Reg2 D cl dlogBase cb q) :
    HoareLoop2Coherent.labL D cl dlogBase cb z x q = z.testBit q := by
  unfold Reg2 at hq
  unfold HoareLoop2Coherent.labL
  rw [ite_eq_right (fun h ↦ hq (Or.inl h)), ite_eq_right (fun h ↦ hq (Or.inr h))]

theorem l2_reg (z z' x q : Nat) (hq : Reg2 D cl dlogBase cb q) :
    HoareLoop2Coherent.labL D cl dlogBase cb z x q =
      HoareLoop2Coherent.labL D cl dlogBase cb z' x q := by
  unfold HoareLoop2Coherent.labL
  split_ifs with h1 h2 <;> first | rfl | (exfalso; unfold Reg2 at hq; tauto)

theorem u2_spect (z x q : Nat) (hq : ¬ Reg2 D cl dlogBase cb q) :
    HoareLoop2Coherent.labL D cl dlogBase cb z x q = z.testBit q := by
  unfold Reg2 at hq
  unfold HoareLoop2Coherent.labL
  rw [ite_eq_right (fun h ↦ hq (Or.inl h)), ite_eq_right (fun h ↦ hq (Or.inr h))]

theorem u2_reg (z z' x q : Nat) (hq : Reg2 D cl dlogBase cb q) :
    HoareLoop2Coherent.labL D cl dlogBase cb z x q =
      HoareLoop2Coherent.labL D cl dlogBase cb z' x q := by
  unfold HoareLoop2Coherent.labL
  split_ifs with h1 h2 <;> first | rfl | (exfalso; unfold Reg2 at hq; tauto)

end labels

section canon
variable (dim D cl dlogBase cb : Nat) (B : List Nat)
  (hBreg : ∀ w ∈ B, ¬ Reg2 D cl dlogBase cb w) (hfit : dlogBase + 3 * (D + 2) ≤ dim)
include hBreg hfit

theorem canon2_x (f f' : Nat → Bool) (hag : ∀ w, w < dim → w ∉ B → f w = f' w) :
    (canon2 dim dlogBase D f).2 = (canon2 dim dlogBase D f').2 := by
  unfold canon2
  exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
    hag _ (by omega) (fun hm ↦ hBreg _ hm (Or.inl ⟨by omega, by omega⟩)))

end canon

/-- a label's canonical spectator word is the label -/
theorem canon2_spect (dim dlogBase D : Nat) (f : Nat → Bool) (w : Nat) (hw : w < dim) :
    (canon2 dim dlogBase D f).1.testBit w = f w := testBit_bitWord _ _ _ hw

section stage
open HoareLoop2Coherent

/-- the second loop as a stage of the branch invariant, from its parsed row -/
theorem l2_stage (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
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
      (c_eval (command dim D cl modulus dlogBase cb) rho) := by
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
    (canon2 dim dlogBase D) (command dim D cl modulus dlogBase cb)
    (fun p hp q hq ↦ l2_pair F c dim D cl modulus dlogBase cb hv hr p q hp hq)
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

end stage

#verify_clean l2_stage

section ustage
open HoareUnloop2Coherent
open Loop2Arith (unloop2StepNat)

/-- the reverse loop's reading of a rail word: its `D - cl` reverse steps -/
def unl (D cl modulus e : Nat) : Nat :=
  (List.range (D - cl)).foldl (fun y t ↦ unloop2StepNat cl modulus y (cl + t)) e

theorem unl_valF (D cl modulus x : Nat) (hclD : cl ≤ D) :
    unl D cl modulus (valF D cl modulus x) = x := by
  rw [unl, ← valU_eq_foldl]
  exact valU_last D cl modulus x hclD

/-- the reverse loop's canonical member: its spectator word, its reading of the rail word -/
noncomputable def canonU (dim dlogBase D cl modulus : Nat) (f : Nat → Bool) : Nat × Nat :=
  ((canon2 dim dlogBase D f).1, unl D cl modulus (canon2 dim dlogBase D f).2)

/-- the reverse second loop as a stage of the branch invariant, from its parsed row -/
theorem u2_stage (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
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
      (c_eval (command dim D cl modulus dlogBase cb) rho) := by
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
    (canonU dim dlogBase D cl modulus) (command dim D cl modulus dlogBase cb)
    (fun p hp q hq ↦ u2_pair F c dim D cl modulus dlogBase cb hv hr p q hp hq)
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

end ustage

#verify_clean u2_stage

end FormalRV.Audit.Gidney2025.OnePrimeFramed
