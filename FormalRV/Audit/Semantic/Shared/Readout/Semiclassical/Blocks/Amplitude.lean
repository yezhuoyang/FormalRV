import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Loop

/-!
# The amplitudes of a Kraus branch, exponent by exponent

`blk_loop` gives the amplitudes of a Kraus branch `J` on the records `r` window by window
(`blkAmp`).  When the blocks are linear they are a sum over the exponents `e` read so far,

`blkAmp … J r = Σ_e semiAmp 0 nA p r ((0, 0), e) · blkU … J e`,

of the readout's amplitude on `e` and `r` (`semiAmp`, the recycled readout's: the window Hadamards
and the semiclassical stages of each read bit) times the work amplitudes `blkU … J e` that the
chosen Kraus operators leave when window `k` holds the bits of `e` at its position
(`blkAmp_eq`).  The work amplitudes do not depend on the records: the windows' commands are the
oracle, the readout is the transform of the exponent.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework
open GEFullStatePilot (hadS)

/-- The work amplitudes of the Kraus branch `J` when the exponent read so far is `e`: window `k`'s
chosen operator acts by its block on the bits of `e` at the window's position. -/
noncomputable def blkU {dim : Nat} (Λ : Nat → Square dim → Nat → (Nat → ℂ) → Nat → ℂ)
    (wid : Nat → Nat) (u0 : Nat → ℂ) : List (Square dim) → Nat → Nat → ℂ
  | [], _ => u0
  | K :: J, e =>
      Λ J.length K (e / 2 ^ blkPos wid J.length)
        (blkU Λ wid u0 J (e % 2 ^ blkPos wid J.length))

/-- A block is linear on finite combinations of amplitude functions. -/
def BlkLinear (L : (Nat → ℂ) → Nat → ℂ) : Prop :=
  ∀ (s : Finset Nat) (c : Nat → ℂ) (f : Nat → Nat → ℂ),
    L (fun z ↦ ∑ e ∈ s, c e * f e z) = fun z ↦ ∑ e ∈ s, c e * L (f e) z

/-- **The amplitudes of a Kraus branch are the readout's transform of its work amplitudes.** -/
theorem blkAmp_eq {dim : Nat} (Λ : Nat → Square dim → Nat → (Nat → ℂ) → Nat → ℂ) (nA : Nat)
    (wid : Nat → Nat) (u0 : Nat → ℂ) (hnA : 0 < nA) (hlin : ∀ k K a, BlkLinear (Λ k K a)) :
    ∀ (J : List (Square dim)) (r : Nat), blkPos wid J.length ≤ 2 * nA →
      r < 2 ^ blkPos wid J.length →
      blkAmp Λ nA wid u0 J r = fun z ↦ ∑ e ∈ Finset.range (2 ^ blkPos wid J.length),
        semiAmp 0 nA (blkPos wid J.length) r ((0, 0), e) * blkU Λ wid u0 J e z
  | [], r, _, _ => by
      funext z
      simp [blkAmp, blkU, blkPos, semiAmp, hadS]
  | K :: J, r', h2, hr' => by
      obtain ⟨p, hp⟩ : ∃ p, p = blkPos wid J.length := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, w = wid J.length := ⟨_, rfl⟩
      have hpos : blkPos wid (K :: J).length = p + w := by rw [hp, hw]; rfl
      rw [hpos] at h2 hr' ⊢
      have hrlt : r' % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
      have IH := blkAmp_eq Λ nA wid u0 hnA hlin J (r' % 2 ^ p) (by rw [← hp]; omega)
        (by rw [← hp]; exact hrlt)
      rw [← hp] at IH
      funext z
      simp only [blkAmp, blkU]
      rw [← hp, ← hw, IH]
      unfold blkNext
      rw [pow_add, FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ p) _ (2 ^ w)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hl := hlin J.length K a (Finset.range (2 ^ p))
        (fun e ↦ semiAmp 0 nA p (r' % 2 ^ p) ((0, 0), e)) (fun e z ↦ blkU Λ wid u0 J e z)
      beta_reduce at hl
      rw [hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' := Finset.mem_range.mp he
      have hmod : (e + 2 ^ p * a) % 2 ^ p = e := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he']
      have hdiv : (e + 2 ^ p * a) / 2 ^ p = a := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt he', Nat.zero_add]
      have hstep := semiAmp_step 0 nA p w (r' % 2 ^ p) (r' / 2 ^ p) a ((0, 0), e) hnA h2 hrlt he'
      rw [Nat.mod_add_div r' (2 ^ p)] at hstep
      rw [hmod, hdiv, ← hstep]
      unfold blkFactor
      ring

#verify_clean blkAmp_eq

end FormalRV.Audit.Shared.Semiclassical
