/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt — Round 70 Deliverables A/B: the VARIABLE-WIDTH
  (partial-window) `At`-layer analogue of `EHTwoBaseFoldEnc`.  The data-band encoding `encAt` is ORTHONORMAL
  over the finite label type `Fin N`, so it can feed the finite-label ideal-QFT control marginal
  `prob_partial_meas_twoRegLabelEncodedQFTMeasState`; and the Round-68 ideal target
  `twoBaseFoldIdealTargetStateAt` factors into `∑∑ c • kron_vec (encAt (ehCosetLabel …)) (expBasis …)`.

  A DIRECT port of `EHTwoBaseFoldEnc` (fixed `wE`/`numExpWin` → variable `wEmax`/`Le`, `eBaseDefault →
  eBaseDefaultV`, `expTopIdx → expTopIdxV`): the generic single-coset machinery (`cosetState_inner`,
  `cosetState_normalized`, `expBasis_orth`, `kron_vec_inner_split`) and the At-layer band helpers
  (`bandEmbed2At_injective`, `cosetBandStateTwoAt_apply_embed2`/`_apply_offEmbed2`, `cosetBandStateTwoAt_eq_kron`,
  `dataBandStateTwoAt_e_indep`) all carry over unchanged.  NO selected representatives, NO shadow oracle.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.  Coherent ideal
  QFT scope only.  `numWin * wM = bits` remains the multiplication-window exactness assumption.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFoldAt
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHCosetEncodedMarginal
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNorm
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt

open FormalRV.Framework (kron_vec)
open FormalRV.SQIRPort (kron_vec_inner_split)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal (cosetState_inner)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm (expBasis_orth)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal (ehCosetLabel)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (twoBaseFoldIdealTargetStateAt)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt
  (cosetBandStateTwoAt cosetBandStateTwoAt_eq_kron dataBandStateTwoAt dataBandStateTwoAt_e_indep
   bandEmbed2At bandEmbed2At_injective cosetBandStateTwoAt_apply_embed2 cosetBandStateTwoAt_apply_offEmbed2
   expTopIdxV eBaseDefaultV)

/-- **★ The SESQUILINEAR paired-index factor** (At analogue of `cosetBandStateTwo_inner_embed2_factor`):
    same accumulator residue `rAcc`, different multiplicand residues `rY`, `rY'`, at the paired index — the
    cross amplitude factors as (accumulator coset cross) × (Y coset cross). -/
theorem cosetBandStateTwoAt_inner_embed2_factor (wEmax wM bits numWin Le N cm rAcc rY rY' e : Nat)
    (hbits : numWin * wM = bits) (za zy : Fin (2 ^ bits)) :
    starRingEnd ℂ (cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY' e
          (bandEmbed2At wEmax wM bits numWin Le e (za, zy)) 0)
        * cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e
          (bandEmbed2At wEmax wM bits numWin Le e (za, zy)) 0
      = (starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [cosetBandStateTwoAt_apply_embed2 wEmax wM bits numWin Le N cm rAcc rY' e hbits za zy,
      cosetBandStateTwoAt_apply_embed2 wEmax wM bits numWin Le N cm rAcc rY e hbits za zy]
  simp only [cosetState]
  have hu : starRingEnd ℂ ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) = ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  by_cases hza : za ∈ cosetWindow (2 ^ bits) N cm rAcc
  · by_cases hzy' : zy ∈ cosetWindow (2 ^ bits) N cm rY' <;>
      by_cases hzy : zy ∈ cosetWindow (2 ^ bits) N cm rY <;>
      simp only [hza, hzy', hzy, and_true, and_false, if_true, if_false, true_and, false_and,
        map_mul, hu, map_zero, mul_zero, zero_mul] <;> ring
  · simp only [hza, false_and, and_false, if_false, map_zero, zero_mul, mul_zero, if_neg hza]

/-- **★★ The two-coset ℓ² inner product FACTORS** into (accumulator coset inner) × (Y coset inner) (At layer).
    Off the paired image the state vanishes (`cosetBandStateTwoAt_apply_offEmbed2`); collapse onto the injective
    image of `bandEmbed2At`, then the per-point sesquilinear factor separates the double sum. -/
theorem cosetBandStateTwoAt_inner (wEmax wM bits numWin Le N cm rAcc rY rY' e : Nat)
    (hbits : numWin * wM = bits) :
    (∑ i : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le),
        starRingEnd ℂ (cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY' e i 0)
          * cosetBandStateTwoAt wEmax wM bits numWin Le N cm rAcc rY e i 0)
      = (∑ za : Fin (2 ^ bits),
            starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (∑ zy : Fin (2 ^ bits),
            starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [← Finset.sum_subset (Finset.subset_univ
        ((Finset.univ ×ˢ Finset.univ).image (bandEmbed2At wEmax wM bits numWin Le e)))
      (fun i _ hni => by
        rw [cosetBandStateTwoAt_apply_offEmbed2 wEmax wM bits numWin Le N cm rAcc rY e i
              (fun va vy hib => hni (by
                rw [hib]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))), mul_zero])]
  rw [Finset.sum_image
        (fun p _ p' _ h => bandEmbed2At_injective wEmax wM bits numWin Le e hbits h),
      Finset.sum_congr rfl (fun p _ =>
        cosetBandStateTwoAt_inner_embed2_factor wEmax wM bits numWin Le N cm rAcc rY rY' e hbits p.1 p.2),
      Finset.sum_mul_sum]
  exact Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun za zy =>
      (starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0))

/-- **★★ The two-coset inner product is the Kronecker delta on the multiplicand residue** (accumulator pinned
    at `0`), At layer.  `cosetState_inner` per factor: accumulator `0 = 0 ⇒ 1`, Y `rY = rY' ⇒ δ`. -/
theorem cosetBandStateTwoAt_inner_delta (wEmax wM bits numWin Le N cm rY rY' e : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hrY : rY < N) (hrY' : rY' < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    (∑ i : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le),
        starRingEnd ℂ (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 rY' e i 0)
          * cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 rY e i 0)
      = if rY = rY' then (1 : ℂ) else 0 := by
  rw [cosetBandStateTwoAt_inner wEmax wM bits numWin Le N cm 0 rY rY' e hbits,
      cosetState_inner (2 ^ bits) N cm 0 0 hN hN hN (by omega),
      cosetState_inner (2 ^ bits) N cm rY rY' hN hrY hrY' hfitY, if_pos rfl, one_mul]

/-- **The DATA-band encoding `encAt`**: the two-coset data band, accumulator coset pinned at residue `0`,
    multiplicand/Y coset at the label residue `r : Fin N` — target dim `eBaseDefaultV`. -/
noncomputable def encAt (wEmax wM bits numWin Le N cm : Nat) (r : Fin N) :
    Matrix (Fin (2 ^ eBaseDefaultV wEmax wM bits numWin)) (Fin 1) ℂ :=
  dataBandStateTwoAt wEmax wM bits numWin Le N cm 0 r.val 0 (fun v => v)

/-- **★★★ Deliverable A — the DATA-band encoding is ORTHONORMAL over `Fin N`** (At layer).  The exponent-register
    kron factorization (`cosetBandStateTwoAt_eq_kron`) bridges the DATA-band inner product to the full two-coset
    inner product at exponent `e = 0` (the `expBasis` factor is `1` by `expBasis_orth`), which is `δ` by
    `cosetBandStateTwoAt_inner_delta`.  EXACTLY the `horth` hypothesis that
    `prob_partial_meas_twoRegLabelEncodedQFTMeasState` consumes with `encAt r = dataBandStateTwoAt … r`. -/
theorem encAt_orth_finN (wEmax wM bits numWin Le N cm : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (r r' : Fin N) :
    (∑ z : Fin (2 ^ eBaseDefaultV wEmax wM bits numWin),
        starRingEnd ℂ (encAt wEmax wM bits numWin Le N cm r' z 0)
          * encAt wEmax wM bits numWin Le N cm r z 0)
      = if r = r' then (1 : ℂ) else 0 := by
  unfold encAt
  have key := kron_vec_inner_split
    (dataBandStateTwoAt wEmax wM bits numWin Le N cm 0 r.val 0 (fun v => v))
    (dataBandStateTwoAt wEmax wM bits numWin Le N cm 0 r'.val 0 (fun v => v))
    (expBasis Le 0) (expBasis Le 0)
  rw [expBasis_orth Le 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _), if_pos rfl, mul_one] at key
  have hbridge : (∑ z : Fin (2 ^ eBaseDefaultV wEmax wM bits numWin),
        starRingEnd ℂ (dataBandStateTwoAt wEmax wM bits numWin Le N cm 0 r'.val 0 (fun v => v) z 0)
          * dataBandStateTwoAt wEmax wM bits numWin Le N cm 0 r.val 0 (fun v => v) z 0)
      = ∑ i : Fin (2 ^ expTopIdxV wEmax wM bits numWin Le),
          starRingEnd ℂ (cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 r'.val 0 i 0)
            * cosetBandStateTwoAt wEmax wM bits numWin Le N cm 0 r.val 0 i 0 := by
    simp_rw [cosetBandStateTwoAt_eq_kron]
    exact key.symm
  rw [hbridge, cosetBandStateTwoAt_inner_delta wEmax wM bits numWin Le N cm r.val r'.val 0 hbits hN
      r.isLt r'.isLt hfit0 (hfitAll r)]
  simp only [Fin.val_eq_val]

/-- **★★★ Deliverable B — the Round-68 ideal target in DATA⊗EXPONENT kron form with the `encAt` factor.**
    Each `cosetBandStateTwoAt` summand of `twoBaseFoldIdealTargetStateAt` factors (exponent-register kron,
    `cosetBandStateTwoAt_eq_kron`) into `kron_vec (encAt (ehCosetLabel x y)) (expBasis … branch)`: the data band
    is exponent-INDEPENDENT (`dataBandStateTwoAt_e_indep`), so it is literally `encAt` at the group-target label
    `ehCosetLabel g y_inv N x y`.  Identifies the DATA factor as the orthonormal encoding of Deliverable A. -/
theorem twoBaseFoldIdealTargetStateAt_eq_encKron (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) :
    twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c
      = ∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
          c x y • kron_vec
            (encAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
              (ehCosetLabel g y_inv N hN x y))
            (expBasis (prefixW wY nY + prefixW wX nX) (x * 2 ^ prefixW wY nY + y)) := by
  unfold twoBaseFoldIdealTargetStateAt
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [cosetBandStateTwoAt_eq_kron]
  congr 1
  congr 1
  exact dataBandStateTwoAt_e_indep wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm 0
    (ehModexpGroupTarget g y_inv N x y) (x * 2 ^ prefixW wY nY + y) 0 (fun v => v)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt.cosetBandStateTwoAt_inner_embed2_factor
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt.cosetBandStateTwoAt_inner
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt.cosetBandStateTwoAt_inner_delta
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt.encAt_orth_finN
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt.twoBaseFoldIdealTargetStateAt_eq_encKron

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt
