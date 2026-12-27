import FormalRV.QParamSpec.Hoare
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Row

/-!
# The reduction loop's compositional state invariant

Every cell consumes its invariant and establishes the next one. The invariant includes the
measurement mixture accumulated so far, and the proof explicitly preserves the initialization
of future record slots. The parsed arithmetic row imports this proof and uses its loop rule.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareLoop2

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisMxLCFold
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.QParamSpec.BasisRail (pureOf)
open FormalRV.Audit.Gidney2025.Loop2Row
open FormalRV.Audit.Gidney2025.ConstAdders
open FormalRV.QParam.ExE (comAsc)

/-- The state after `k` iterations, including every record already produced. -/
noncomputable def invariant (dim D cl modulus dlogBase cb : Nat) (f : BasisFn)
    (k : Nat) : Predicate dim :=
  fun ρ ↦ ρ = bandMix dim cb (bandOffset (l2W D) k)
    (foldMap (l2F dlogBase D cl modulus) k f)

private theorem offset_mono (w : Nat → Nat) {k n : Nat} (h : k ≤ n) :
    bandOffset w k ≤ bandOffset w n := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; omega)

/-- A step's bit action preserves the whole record region. -/
theorem step_frames (D cl modulus dlogBase cb k : Nat)
    (hcl : 2 ≤ cl) (hk : k < D - cl)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb) :
    Frames cb (l2F dlogBase D cl modulus k) := by
  have hspace : dlogBase + (3 * (D - 3 - k) + 12) ≤ cb := by omega
  exact Frames_comp cb (l2sMap1 dlogBase (D - 3 - k) cl modulus)
    (l2sMap2 dlogBase (D - 3 - k) cl modulus)
    (Frames_l2sMap1 dlogBase (D - 3 - k) cl modulus cb hspace)
    (Frames_l2sMap2 dlogBase (D - 3 - k) cl modulus cb hspace)

/-- One actual loop cell establishes the next invariant, including the new record band. -/
theorem step (dim D cl modulus dlogBase cb : Nat) (f : BasisFn)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hclean : ∀ i, i < (D - cl) * (D + cl - 2) → f (cb + i) = false)
    (k : Nat) (hk : k < D - cl) :
    Triple (invariant dim D cl modulus dlogBase cb f k)
      (l2Cell dim D cl modulus dlogBase cb k)
      (invariant dim D cl modulus dlogBase cb f (k + 1)) := by
  have hoff := offset_mono (l2W D) (Nat.succ_le_of_lt hk)
  rw [l2_full_band_is_the_prog_record_width D cl hcl hclD, bandOffset_succ] at hoff
  have hspace : dlogBase + (3 * (D - 3 - k) + 12) ≤ cb := by omega
  have hcell : MxLC dim (cb + bandOffset (l2W D) k) (l2W D k)
      (l2Cell dim D cl modulus dlogBase cb k) (l2F dlogBase D cl modulus k) :=
    MxLC_gLoop2Step dim (D - 3 - k) cl modulus dlogBase
      (cb + bandOffset (l2W D) k) (by omega) (by dsimp [l2W] at hoff ⊢; omega)
  have hframes := step_frames D cl modulus dlogBase cb k hcl hk hsep
  have hprefix : Frames cb (foldMap (l2F dlogBase D cl modulus) k) :=
    Frames_foldMap cb _ k (fun j hj ↦
      step_frames D cl modulus dlogBase cb j hcl (by omega) hsep)
  intro ρ hρ
  change ρ = _ at hρ
  subst ρ
  unfold invariant
  rw [bandOffset_succ, foldMap_succ]
  apply MxL_push' cb (cb + bandOffset (l2W D) k) (l2W D k) _ _ hcell hframes
    (bandOffset (l2W D) k) cb rfl (le_refl cb)
  intro i hi
  rw [Frames_fixes hprefix f _ (by omega), Nat.add_assoc]
  exact hclean (bandOffset (l2W D) k + i) (by omega)

/-- The complete loop follows from its step contracts by the canonical Hoare loop rule. -/
theorem loop (dim D cl modulus dlogBase cb : Nat) (f : BasisFn)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hclean : ∀ i, i < (D - cl) * (D + cl - 2) → f (cb + i) = false) :
    Triple (fun ρ ↦ ρ = pureOf dim f)
      (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl))
      (fun ρ ↦ ρ = bandMix dim cb ((D - cl) * (D + cl - 2))
        (foldMap (l2F dlogBase D cl modulus) (D - cl) f)) := by
  have h := Triple.range (l2Cell dim D cl modulus dlogBase cb)
    (invariant dim D cl modulus dlogBase cb f) (D - cl)
    (step dim D cl modulus dlogBase cb f hcl hclD hsep hdim hclean)
  rw [← comAsc_eq_foldl] at h
  unfold HoareLoop2.invariant at h
  simpa only [bandOffset_zero, bandMix_zero, foldMap, List.range_zero,
    List.foldl_nil, l2_full_band_is_the_prog_record_width D cl hcl hclD] using! h

end FormalRV.Audit.Gidney2025.HoareLoop2
