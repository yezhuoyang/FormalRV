import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.HoareOnePrimeTools

/-!
# Callee pair rows on admitted labels

This module reads a callee's pair rows on its members on every label its family admits: a label is admitted
(`CAdm`) when the callee's input label at the label's canonical index is the label itself (below `dim`), and
moves to the output label at that index (`rows_of_members`). With the canonical index spectator-local, the
admission and the move ignore every forgotten record, as the branch stages require; `stage_canon` gives one
callee stage on the branch invariant from its member pair rows alone.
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

/-- two labels' basis columns agree when the labels agree below `dim` -/
theorem outerOf_congr_below (dim : Nat) (f f' g g' : Nat → Bool)
    (hf : ∀ q, q < dim → f q = f' q) (hg : ∀ q, q < dim → g q = g' q) :
    outerOf dim f g = outerOf dim f' g' := by
  unfold outerOf
  rw [FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim f f' hf,
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim g g' hg]

section canon
variable {dim : Nat} {ι : Type} (S : Finset ι) (Lin Lout : ι → Nat → Bool)
  (canon : (Nat → Bool) → ι)

/-- a label the family admits: its canonical member's input label is the label -/
def CAdm (f : Nat → Bool) : Prop := canon f ∈ S ∧ ∀ q, q < dim → Lin (canon f) q = f q

/-- member pair rows, read on admitted labels -/
theorem rows_of_members (C : BaseCom dim) (R B : List Nat)
    (hpair : ∀ p ∈ S, ∀ q ∈ S, forgetRest dim R (c_eval C (outerOf dim (Lin p) (Lin q))) =
      forgetRest dim R (outerOf dim (Lout p) (Lout q))) :
    ∀ f g, CAdm (dim := dim) S Lin canon f → CAdm (dim := dim) S Lin canon g →
      forgetRest dim (R ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ B) (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
          outerOf dim (Lout (canon f)) (Lout (canon g))) := by
  intro f g hf hg
  rw [show outerOf dim f g = outerOf dim (Lin (canon f)) (Lin (canon g)) from
    outerOf_congr_below dim _ _ _ _ (fun q hq ↦ (hf.2 q hq).symm) (fun q hq ↦ (hg.2 q hq).symm)]
  simp only [star_one, mul_one, one_smul]
  rw [forgetRest_append, forgetRest_append, hpair _ hf.1 _ hg.1]

/-- spectator locality makes admission blind to the forgotten records `B` -/
theorem cadm_off (B : List Nat)
    (hS : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → canon f ∈ S → canon f' ∈ S)
    (hB : ∀ f, ∀ w ∈ B, w < dim → Lin (canon f) w = f w)
    (hoff : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) →
      ∀ q, q < dim → q ∉ B → Lin (canon f) q = Lin (canon f') q) :
    ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) →
      CAdm (dim := dim) S Lin canon f → CAdm (dim := dim) S Lin canon f' := by
  intro f f' hag hf
  refine ⟨hS f f' hag hf.1, fun q hq ↦ ?_⟩
  by_cases hqB : q ∈ B
  · exact hB f' q hqB hq
  · rw [← hoff f f' hag q hq hqB, hf.2 q hq]
    exact hag q hq hqB

end canon

open HoareLoop3Coherent (BrInv)

/-- one callee stage on the branch invariant, from its member pair rows alone -/
theorem stage_canon {dim : Nat} {ι κ : Type} (W B R : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
    (S : Finset ι) (Lin Lout : ι → Nat → Bool) (canon : (Nat → Bool) → ι)
    (C : BaseCom dim)
    (hpair : ∀ p ∈ S, ∀ q ∈ S, forgetRest dim R (c_eval C (outerOf dim (Lin p) (Lin q))) =
      forgetRest dim R (outerOf dim (Lout p) (Lout q)))
    (hS : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → canon f ∈ S → canon f' ∈ S)
    (hinB : ∀ f, ∀ w ∈ B, w < dim → Lin (canon f) w = f w)
    (hinoff : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) →
      ∀ q, q < dim → q ∉ B → Lin (canon f) q = Lin (canon f') q)
    (houtB : ∀ f, ∀ w ∈ B, w < dim → Lout (canon f) w = f w)
    (houtW : ∀ f, CAdm (dim := dim) S Lin canon f → ∀ w ∈ W, Lout (canon f) w = f w)
    (houtoff : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) →
      ∀ q, q < dim → q ∉ B → Lout (canon f) q = Lout (canon f') q)
    (T : Finset κ) (amp : Nat → κ → ℂ) (lab : Nat → κ → Nat → Bool) (rho : DensityMat dim)
    (I : BrInv W B T amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, CAdm (dim := dim) S Lin canon (lab m x)) :
    BrInv W (R ++ B) T amp (fun m x ↦ Lout (canon (lab m x))) (c_eval C rho) := by
  have I1 := HoareLoop3Coherent.stage_plain W B R hW hB hR hWB hWR T amp lab rho I
    (CAdm (dim := dim) S Lin canon) (cadm_off S Lin canon B hS hinB hinoff) hlab C
    (fun _ ↦ 1) (fun f ↦ Lout (canon f)) (fun f _ w hw ↦ houtB f w hw (hB w hw))
    (fun f hf w hw ↦ houtW f hf w hw) (fun f f' _ _ hag w hw hwB ↦ houtoff f f' hag w hw hwB)
    (fun _ _ _ _ _ ↦ rfl) (rows_of_members S Lin Lout canon C R B hpair)
  exact HoareLoop1Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _) (fun _ _ _ _ _ _ ↦ rfl)

#verify_clean stage_canon
#verify_clean rows_of_members
#verify_clean cadm_off

end FormalRV.Audit.Gidney2025.OnePrimeFramed
