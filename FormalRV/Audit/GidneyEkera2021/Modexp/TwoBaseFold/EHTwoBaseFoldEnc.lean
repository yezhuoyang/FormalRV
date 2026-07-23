/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc — Round 44 Deliverable B: the DATA-band encoding `enc`
  is ORTHONORMAL over the finite label type `Fin N`, so it can feed the finite-label ideal-QFT control
  marginal `prob_partial_meas_twoRegLabelEncodedQFTMeasState`.

  `enc r := dataBandStateTwo … 0 r.val 0 id` is the two-coset DATA band with the accumulator coset pinned
  at residue `0` and the multiplicand/Y coset at residue `r`.  We prove
  `∑ z, conj(enc r' z) · enc r z = δ_{r r'}` genuinely (NO selected representatives, NO shadow oracle):

    • `cosetBandStateTwo_inner_embed2_factor` — the SESQUILINEAR (cross) analogue of the diagonal
      `cosetBandStateTwo_normSq_embed2_factor`: the paired-index cross amplitude factors into the
      product of the two single-register coset cross amplitudes.
    • `cosetBandStateTwo_inner` — restrict the ℓ² inner product to the paired-embedding image (off it the
      state vanishes, `cosetBandStateTwo_apply_offEmbed2`), then `Finset.sum_image` (injectivity) +
      `Finset.sum_mul_sum` gives `(acc coset inner) · (Y coset inner)`.
    • `cosetBandStateTwo_inner_delta` — apply `cosetState_inner` on each factor (accumulator `0=0 ⇒ 1`,
      Y `rY = rY' ⇒ δ`).
    • `dataBandStateTwo_orth_finN` — bridge the DATA-band inner product to the full-state inner product via
      the exponent-register kron factorization (`cosetBandStateTwo_eq_kron`, `kron_vec_inner_split`,
      `expBasis_orth` at `e = 0` giving factor `1`); package as the `Fin N` orthonormality
      `horth` interface consumed by `prob_partial_meas_twoRegLabelEncodedQFTMeasState`.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNorm
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHCosetEncodedMarginal
namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc

open FormalRV.Framework (kron_vec)
open FormalRV.SQIRPort (kron_vec_inner_split)
open FormalRV.Shor.WindowedCircuit (expTopIdx eBaseDefault)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState cosetState_normSq)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal (cosetState_inner)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm (expBasis_orth)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal (ehCosetLabel)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold (twoBaseFoldIdealTargetState)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (cosetBandStateTwo cosetBandStateTwo_eq_kron dataBandStateTwo dataBandStateTwo_e_indep bandEmbed2
   bandEmbed2_injective cosetBandStateTwo_apply_embed2 cosetBandStateTwo_apply_offEmbed2)

/-- **★ The SESQUILINEAR paired-index factor** (cross analogue of `cosetBandStateTwo_normSq_embed2_factor`):
    the cross amplitude of the two-coset states with the SAME accumulator residue `rAcc` and DIFFERENT
    multiplicand residues `rY`, `rY'` at the paired index factors as (accumulator coset cross) × (Y coset
    cross).  Both `cosetBandStateTwo_apply_embed2` (uniform on the window intersection). -/
theorem cosetBandStateTwo_inner_embed2_factor (wE wM bits numWin numExpWin N cm rAcc rY rY' e : Nat)
    (hbits : numWin * wM = bits) (za zy : Fin (2 ^ bits)) :
    starRingEnd ℂ (cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY' e
          (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0)
        * cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e
          (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0
      = (starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [cosetBandStateTwo_apply_embed2 wE wM bits numWin numExpWin N cm rAcc rY' e hbits za zy,
      cosetBandStateTwo_apply_embed2 wE wM bits numWin numExpWin N cm rAcc rY e hbits za zy]
  simp only [cosetState]
  have hu : starRingEnd ℂ ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) = ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  by_cases hza : za ∈ cosetWindow (2 ^ bits) N cm rAcc
  · by_cases hzy' : zy ∈ cosetWindow (2 ^ bits) N cm rY' <;>
      by_cases hzy : zy ∈ cosetWindow (2 ^ bits) N cm rY <;>
      simp only [hza, hzy', hzy, and_true, and_false, if_true, if_false, true_and, false_and,
        map_mul, hu, map_zero, mul_zero, zero_mul] <;> ring
  · simp only [hza, false_and, and_false, if_false, map_zero, zero_mul, mul_zero, if_neg hza]

/-- **★★ The two-coset ℓ² inner product FACTORS** into (accumulator coset inner) × (Y coset inner).  Off the
    paired-embedding image the state vanishes (`cosetBandStateTwo_apply_offEmbed2`), so the full-register sum
    collapses onto the injective image of `bandEmbed2`; the per-point sesquilinear factor then separates the
    double sum (`Finset.sum_mul_sum`).  The sesquilinear analogue of `cosetBandStateTwo_bornWeightOn_image_factor`. -/
theorem cosetBandStateTwo_inner (wE wM bits numWin numExpWin N cm rAcc rY rY' e : Nat)
    (hbits : numWin * wM = bits) :
    (∑ i : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin),
        starRingEnd ℂ (cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY' e i 0)
          * cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e i 0)
      = (∑ za : Fin (2 ^ bits),
            starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (∑ zy : Fin (2 ^ bits),
            starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0) := by
  -- collapse the full-register sum onto the paired-embedding image
  rw [← Finset.sum_subset (Finset.subset_univ
        ((Finset.univ ×ˢ Finset.univ).image (bandEmbed2 wE wM bits numWin numExpWin e)))
      (fun i _ hni => by
        rw [cosetBandStateTwo_apply_offEmbed2 wE wM bits numWin numExpWin N cm rAcc rY e i
              (fun va vy hib => hni (by
                rw [hib]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))), mul_zero])]
  rw [Finset.sum_image
        (fun p _ p' _ h => bandEmbed2_injective wE wM bits numWin numExpWin e hbits h),
      Finset.sum_congr rfl (fun p _ =>
        cosetBandStateTwo_inner_embed2_factor wE wM bits numWin numExpWin N cm rAcc rY rY' e hbits p.1 p.2),
      Finset.sum_mul_sum]
  exact Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun za zy =>
      (starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0))

/-- **★★ The two-coset inner product is the Kronecker delta on the multiplicand residue** (accumulator pinned
    at `0`).  `cosetState_inner` on each factor: accumulator `0 = 0 ⇒ 1`, Y `rY = rY' ⇒ δ`. -/
theorem cosetBandStateTwo_inner_delta (wE wM bits numWin numExpWin N cm rY rY' e : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hrY : rY < N) (hrY' : rY' < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    (∑ i : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin),
        starRingEnd ℂ (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY' e i 0)
          * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY e i 0)
      = if rY = rY' then (1 : ℂ) else 0 := by
  rw [cosetBandStateTwo_inner wE wM bits numWin numExpWin N cm 0 rY rY' e hbits,
      cosetState_inner (2 ^ bits) N cm 0 0 hN hN hN (by omega),
      cosetState_inner (2 ^ bits) N cm rY rY' hN hrY hrY' hfitY, if_pos rfl, one_mul]

/-- **★★★ Deliverable B — the DATA-band encoding is ORTHONORMAL over `Fin N`.**  `enc r := dataBandStateTwo …
    0 r 0 id`; the exponent-register kron factorization (`cosetBandStateTwo_eq_kron`) bridges the DATA-band
    inner product to the full two-coset inner product at exponent `e = 0` (the `expBasis` factor is `1` by
    `expBasis_orth`), which is `δ` by `cosetBandStateTwo_inner_delta`.  This is EXACTLY the `horth` hypothesis
    that `prob_partial_meas_twoRegLabelEncodedQFTMeasState` consumes with `enc r = dataBandStateTwo … r`. -/
theorem dataBandStateTwo_orth_finN (wE wM bits numWin numExpWin N cm : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (r r' : Fin N) :
    (∑ z : Fin (2 ^ eBaseDefault wE wM bits numWin),
        starRingEnd ℂ (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 r'.val 0 (fun v => v) z 0)
          * dataBandStateTwo wE wM bits numWin numExpWin N cm 0 r.val 0 (fun v => v) z 0)
      = if r = r' then (1 : ℂ) else 0 := by
  -- bridge: DATA-band inner product = full two-coset inner product at e = 0 (expBasis factor = 1)
  have key := kron_vec_inner_split
    (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 r.val 0 (fun v => v))
    (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 r'.val 0 (fun v => v))
    (expBasis (numExpWin * wE) 0) (expBasis (numExpWin * wE) 0)
  rw [expBasis_orth (numExpWin * wE) 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _),
      if_pos rfl, mul_one] at key
  have hbridge : (∑ z : Fin (2 ^ eBaseDefault wE wM bits numWin),
        starRingEnd ℂ (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 r'.val 0 (fun v => v) z 0)
          * dataBandStateTwo wE wM bits numWin numExpWin N cm 0 r.val 0 (fun v => v) z 0)
      = ∑ i : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin),
          starRingEnd ℂ (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 r'.val 0 i 0)
            * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 r.val 0 i 0 := by
    simp_rw [cosetBandStateTwo_eq_kron]
    exact key.symm
  rw [hbridge, cosetBandStateTwo_inner_delta wE wM bits numWin numExpWin N cm r.val r'.val 0 hbits hN
      r.isLt r'.isLt hfit0 (hfitAll r)]
  simp only [Fin.val_eq_val]

/-- **The DATA-band encoding `enc`** (Deliverable B/C): the two-coset data band with accumulator coset
    pinned at residue `0` and multiplicand/Y coset at the label residue `r : Fin N` — target dim
    `eBaseDefault`. -/
noncomputable def enc (wE wM bits numWin nE1 nE2 N cm : Nat) (r : Fin N) :
    Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ :=
  dataBandStateTwo wE wM bits numWin (nE1 + nE2) N cm 0 r.val 0 (fun v => v)

/-- **★★ Deliverable B — `enc` is ORTHONORMAL over `Fin N`** (packaged for the finite-label `horth`
    interface `prob_partial_meas_twoRegLabelEncodedQFTMeasState`). -/
theorem enc_orth_finN (wE wM bits numWin nE1 nE2 N cm : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (r r' : Fin N) :
    (∑ z : Fin (2 ^ eBaseDefault wE wM bits numWin),
        starRingEnd ℂ (enc wE wM bits numWin nE1 nE2 N cm r' z 0)
          * enc wE wM bits numWin nE1 nE2 N cm r z 0)
      = if r = r' then (1 : ℂ) else 0 :=
  dataBandStateTwo_orth_finN wE wM bits numWin (nE1 + nE2) N cm hbits hN hfit0 hfitAll r r'

/-- **★★ Deliverable C (DATA side) — the ideal target state in DATA⊗EXPONENT kron form with the ENC factor.**
    Each `cosetBandStateTwo` summand of `twoBaseFoldIdealTargetState` factors (exponent-register kron,
    `cosetBandStateTwo_eq_kron`) into `kron_vec (enc (ehCosetLabel x y)) (expBasis … branch)`: the data band
    is exponent-INDEPENDENT (`dataBandStateTwo_e_indep`), so it is literally `enc` evaluated at the group-target
    label `ehCosetLabel g y_inv N x y`.  This identifies the DATA factor as the orthonormal encoding of
    Deliverable B.  The remaining Deliverable-C seam is purely the CONTROL-register reindex
    (`permState cosetBandSwap` / `colReindex`, `permState_cosetBandSwap_kron_apply`): turning
    `expBasis ((nE1+nE2)·wE) (x·(2^wE)^nE2 + y)` into `controlBasis (nE1·wE) (nE2·wE) x y` — a two-register
    split plus bit-reversal of `branch = x·(2^wE)^nE2 + y`. -/
theorem twoBaseFoldIdealTargetState_eq_encKron
    (wE wM bits numWin nE1 nE2 N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) :
    twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c
      = ∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
          c x y • kron_vec (enc wE wM bits numWin nE1 nE2 N cm (ehCosetLabel g y_inv N hN x y))
                    (expBasis ((nE1 + nE2) * wE) (x * (2 ^ wE) ^ nE2 + y)) := by
  unfold twoBaseFoldIdealTargetState
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [cosetBandStateTwo_eq_kron]
  congr 1
  congr 1
  exact (dataBandStateTwo_e_indep wE wM bits numWin (nE1 + nE2) N cm 0
    (ehModexpGroupTarget g y_inv N x y) (x * (2 ^ wE) ^ nE2 + y) 0 (fun v => v))

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.cosetBandStateTwo_inner_embed2_factor
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.cosetBandStateTwo_inner
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.cosetBandStateTwo_inner_delta
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.dataBandStateTwo_orth_finN
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.enc_orth_finN
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc.twoBaseFoldIdealTargetState_eq_encKron

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc
