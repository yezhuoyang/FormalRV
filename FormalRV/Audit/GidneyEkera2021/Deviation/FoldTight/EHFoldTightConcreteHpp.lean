/-
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHpp — the per-pass IDEAL wrap-mass bound (`hpp`).
  ════════════════════════════════════════════════════════════════════════════════════════════════

  The abstract fold-tight engine `EHFoldHybridAgreeOff.foldTight_pmDist_le_of_framePreserved`
  requires the per-pass IDEAL deviation obligation
    `hpp : ∀ k, k < t → bornWeightOn (ideal (k+1)) (bad k) ≤ cε`.

  At the CONCRETE instances of `EHFoldTightConcrete` (`concreteIdeal`, `concreteBad`, `concreteCε`)
  this is `concrete_hpp`.  The proof has three moving parts:

  * `bornWeightOn_super_perE_bad` — on the per-`e₀` wrap set (which lives entirely in `e₀`'s footprint
    `bandEmbed2AtMul … e₀`), the exponent superposition collapses to its `e₀`-term:
    `bornWeightOn super (bad e₀) = ‖c e₀‖² · bornWeightOn (band e₀) (bad e₀)`.  The other exponent
    branches vanish there because `bandEmbed2AtMul` writes `bitReverseVal Le e` into the low `Le` bits,
    which is injective in `e` (`bandEmbed2AtMul_ne_of_ne_exp`).

  * `cosetBandStateTwoAtMul_jointWrapBad2_mass_le` (from `EHMulTwoCoset`) — the per-`e` band's own wrap
    mass is `≤ 2·mulNumWin/2^cm`.

  * `bornWeightOn_biUnion_le` (from `EHFoldTightPmDist`) — ℓ²-subadditivity over the union-over-`e`
    bad set, turning the union bound into a per-branch sum `∑ₑ ‖c e‖²·(2·mulNumWin/2^cm) = concreteCε`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcrete
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightPmDist
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHpp

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (jointWrapBad2)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW mulResidueV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (mulResidueV_lt)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
open FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete
open FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist (bornWeightOn_biUnion_le)

/-! ## §1. Cross-exponent footprint disjointness. -/

/-- **★ `bandEmbed2AtMul` writes DISTINCT low-`Le` blocks for distinct exponents.**  For `e ≠ e'` with
    both `< 2^Le`, `bandEmbed2AtMul e p ≠ bandEmbed2AtMul e' q` (the low `Le` bits carry
    `bitReverseVal Le e` resp. `bitReverseVal Le e'`, which are unequal by `bitReverseVal_involutive`). -/
theorem bandEmbed2AtMul_ne_of_ne_exp (wEmax wMmax bits Le e e' : Nat)
    (he : e < 2 ^ Le) (he' : e' < 2 ^ Le) (hee : e ≠ e')
    (p q : Fin (2 ^ bits) × Fin (2 ^ bits)) :
    bandEmbed2AtMul wEmax wMmax bits Le e p ≠ bandEmbed2AtMul wEmax wMmax bits Le e' q := by
  intro hcontra
  have hval := congrArg Fin.val hcontra
  rw [bandEmbed2AtMul_val wEmax wMmax bits Le e p,
      bandEmbed2AtMul_val wEmax wMmax bits Le e' q] at hval
  -- extract the low-`Le` residue: `bitReverseVal Le e = bitReverseVal Le e'`
  have hbr : bitReverseVal Le e = bitReverseVal Le e' := by
    have hlt1 : bitReverseVal Le e < 2 ^ Le := bitReverseVal_lt Le e
    have hlt2 : bitReverseVal Le e' < 2 ^ Le := bitReverseVal_lt Le e'
    have hmod : ((dataEnc2AtMul wEmax wMmax bits (p.1 : Nat) (p.2 : Nat)).val * 2 ^ Le
          + bitReverseVal Le e) % 2 ^ Le
        = ((dataEnc2AtMul wEmax wMmax bits (q.1 : Nat) (q.2 : Nat)).val * 2 ^ Le
          + bitReverseVal Le e') % 2 ^ Le := by rw [hval]
    rw [Nat.mul_comm _ (2 ^ Le), Nat.mul_comm _ (2 ^ Le),
        Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hmod
  -- `bitReverseVal` injective on `[0,2^Le)` ⇒ `e = e'`, contradiction
  apply hee
  calc e = bitReverseVal Le (bitReverseVal Le e) := (bitReverseVal_involutive Le e he).symm
    _ = bitReverseVal Le (bitReverseVal Le e') := by rw [hbr]
    _ = e' := bitReverseVal_involutive Le e' he'

/-! ## §2. The exponent-superposition collapse on a per-`e₀` footprint. -/

/-- **★★ The super-state amplitude on `e₀`'s footprint collapses to the `e₀`-term.**  At any index
    `bandEmbed2AtMul e₀ p` (with `e₀ < 2^Le`), every other exponent branch `e ≠ e₀` in the superposition
    range vanishes (their footprints are disjoint, `bandEmbed2AtMul_ne_of_ne_exp` + off-embed vanishing),
    so the whole sum reduces to `c e₀ · band_{e₀}`. -/
theorem cosetBandStateTwoExpSuperRAtMul_apply_bandEmbed2 (wEmax wMmax bits Le N cm : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ) (e₀ : Nat) (he₀ : e₀ < 2 ^ Le)
    (p : Fin (2 ^ bits) × Fin (2 ^ bits)) :
    cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c
        (bandEmbed2AtMul wEmax wMmax bits Le e₀ p) 0
      = c e₀ * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e₀) e₀
          (bandEmbed2AtMul wEmax wMmax bits Le e₀ p) 0 := by
  classical
  unfold cosetBandStateTwoExpSuperRAtMul
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single e₀]
  · rw [Matrix.smul_apply, smul_eq_mul]
  · intro e he hne
    -- off-branch `e ≠ e₀`: `band_e` vanishes on `e₀`'s footprint
    rw [Matrix.smul_apply, smul_eq_mul]
    rw [cosetBandStateTwoAtMul_apply_offEmbed2 wEmax wMmax bits Le N cm 0 (R e) e
        (bandEmbed2AtMul wEmax wMmax bits Le e₀ p)
        (fun va vy => bandEmbed2AtMul_ne_of_ne_exp wEmax wMmax bits Le e₀ e he₀
          (Finset.mem_range.mp he) (fun h => hne h.symm) p (va, vy))]
    rw [mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr he₀) h

/-- **★★ The per-`e₀` wrap mass of the exponent superposition** factors as `‖c e₀‖²` times the per-`e₀`
    band's own wrap mass.  Rewrite the union-image Born sum via `Finset.sum_image` (`bandEmbed2AtMul`
    injective) and collapse each summand with `cosetBandStateTwoExpSuperRAtMul_apply_bandEmbed2`. -/
theorem bornWeightOn_super_perE_bad (wEmax wMmax bits Le N cm : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ) (e₀ : Nat) (he₀ : e₀ < 2 ^ Le) :
    bornWeightOn (cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c)
        ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e₀))
      = Complex.normSq (c e₀)
        * bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e₀) e₀)
            ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image
              (bandEmbed2AtMul wEmax wMmax bits Le e₀)) := by
  classical
  unfold bornWeightOn
  rw [Finset.sum_image (fun p _ p' _ h => bandEmbed2AtMul_injective wEmax wMmax bits Le e₀ h),
      Finset.sum_image (fun p _ p' _ h => bandEmbed2AtMul_injective wEmax wMmax bits Le e₀ h),
      Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [cosetBandStateTwoExpSuperRAtMul_apply_bandEmbed2 wEmax wMmax bits Le N cm R c e₀ he₀ p,
      Complex.normSq_mul]

/-! ## §3. The per-pass IDEAL wrap-mass bound `hpp`. -/

section Hpp

variable (wEmax wMmax bits N Le cm : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)

/-- **★★★ `concrete_hpp` — the per-pass IDEAL wrap-mass obligation of the fold-tight engine.**  For every
    pass `k < t`, the ideal `(k+1)`-th state's Born weight on the accumulated wrap set `concreteBad` is
    `≤ concreteCε`.

    Route: `concreteBad` is the union-over-`e` of the per-`e` footprint wrap sets, so `bornWeightOn_biUnion_le`
    (ℓ²-subadditivity) gives `≤ ∑ₑ bornWeightOn (super) (bad e)`.  Each per-`e` term collapses to
    `‖c e‖²·(band_e wrap mass)` (`bornWeightOn_super_perE_bad`) and the band's own wrap mass is
    `≤ 2·mulNumWin/2^cm` (`cosetBandStateTwoAtMul_jointWrapBad2_mass_le`).  Summing gives
    `∑ₑ ‖c e‖²·(2·mulNumWin/2^cm) = concreteCε`. -/
theorem concrete_hpp (t : Nat) (hN : 0 < N) (hN1 : 1 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits) :
    ∀ k, k < t → bornWeightOn (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c (k + 1))
        (concreteBad wEmax wMmax bits N Le cm) ≤ concreteCε wMmax bits Le cm c := by
  intro k _
  classical
  -- fit conditions for each exponent branch's residue at pass `k+1`
  have hfit0 : (2 ^ cm - 1) * N < 2 ^ bits := by
    have : mulNumWin bits wMmax * N > 0 := Nat.mul_pos hnw hN
    omega
  have hfitT : ∀ e, mulResidueV w gSchedule N e (k + 1) + (2 ^ cm - 1) * N < 2 ^ bits := fun e => by
    have := mulResidueV_lt w gSchedule N e (k + 1) hN1; omega
  -- unfold the ideal state to the super over the pass-`(k+1)` residues
  have hideal : concreteIdeal wEmax wMmax bits N Le cm w gSchedule c (k + 1)
      = cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm
          (fun e => mulResidueV w gSchedule N e (k + 1)) c := rfl
  rw [hideal]
  -- (1) ℓ²-subadditivity over the union-over-`e` bad set
  refine le_trans (bornWeightOn_biUnion_le _ (Finset.range (2 ^ Le))
    (fun e => (jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image
      (bandEmbed2AtMul wEmax wMmax bits Le e))) ?_
  -- (2) per-`e` term ≤ ‖c e‖²·(2·mulNumWin/2^cm)
  have hterm : ∀ e ∈ Finset.range (2 ^ Le),
      bornWeightOn (cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm
          (fun e => mulResidueV w gSchedule N e (k + 1)) c)
          ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image
            (bandEmbed2AtMul wEmax wMmax bits Le e))
        ≤ Complex.normSq (c e) * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
    intro e he
    rw [bornWeightOn_super_perE_bad wEmax wMmax bits Le N cm
        (fun e => mulResidueV w gSchedule N e (k + 1)) c e (Finset.mem_range.mp he)]
    refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
    exact cosetBandStateTwoAtMul_jointWrapBad2_mass_le wEmax wMmax bits Le N cm
      (mulResidueV w gSchedule N e (k + 1)) e hN hnw
      (mulResidueV_lt w gSchedule N e (k + 1) hN1) hfit0 (hfitT e)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  -- (3) `∑ₑ ‖c e‖²·(2·mulNumWin/2^cm) = concreteCε`
  unfold concreteCε
  rw [← Finset.sum_mul]

end Hpp

/-! ## §4. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHpp.bandEmbed2AtMul_ne_of_ne_exp
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHpp.cosetBandStateTwoExpSuperRAtMul_apply_bandEmbed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHpp.bornWeightOn_super_perE_bad
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHpp.concrete_hpp

end FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHpp
