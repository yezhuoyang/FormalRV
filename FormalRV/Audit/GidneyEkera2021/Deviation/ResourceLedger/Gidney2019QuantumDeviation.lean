/-
  FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation
  ════════════════════════════════════════════════════════════════════════════
  A FAITHFUL TRANSCRIPTION of the central result of Gidney 2019
  (arXiv:1905.08488, "Approximate encoded permutations and piecewise quantum adders") —
  the theorem GE2021 CITES for the approximate-arithmetic deviation bound.  Elementary
  inner-product algebra; transcribed here as a standalone, reusable result.

  Paper source: Library/1905.08488/source/main.tex.

  ───────────────────────────────────────────────────────────────────────────
  ★ WHAT IS TRANSCRIBED.
    • `subvector_dot_product_lower_bound` — Lemma `subvector-dot-product` (main.tex l.205-249):
      for unit vectors `u, v` agreeing on a subset `S` of basis indices,
        `|⟨u|v⟩| ≥ 2‖subvec(u,S)‖² − 1`,
      proved (l.216-248) by the reverse triangle `|a+b| ≥ |a|−|b|` (`norm_sub_norm_le`) plus
      Cauchy–Schwarz on the off-`S` part (`Finset.sum_mul_sq_le_sq_mul_sq`).
    • `quantum_deviation_trace_distance_le` — Theorem `quantum-deviation` (main.tex l.252-346):
      an approximate encoded permutation of deviation `≤ ε` has trace distance `≤ 2√ε` from the
      ideal, proved via fidelity `d ≥ 1 − 2ε` (l.326-333, from the Lemma) then
      `T = √(1−d²) ≤ 2√ε` (l.337-346).  Here the deviation is the Born weight the desired state
      places on the bad set `B` (the "Deviated" set); `S = Bᶜ` is the agreement set.

  ───────────────────────────────────────────────────────────────────────────
  REPO CONNECTION (honest — see the corollary + the round report).
  The repo's ACTIVE deviation→distance route is ROUTE 2 (`pmDist`, the ℓ² state distance): the
  GENERIC `pmDist_le_of_agree_off` proves `pmDist ≤ 2√W` DIRECTLY (`√(Σ‖φᵢ−ψᵢ‖²) ≤ √(4W)`), NOT via
  fidelity.  The repo's `Approx.CosetContract.TraceDistanceFromDeviation` states `pmDist ≤ 2√totalDev`
  as a NAMED OBLIGATION cited to "Gidney Thm 2.6 (fidelity ≥ 1−2ε ⟹ T=√(1−d²) ≤ 2√ε)" — i.e. the
  FIDELITY argument this file now PROVES.  So this file supplies the paper-faithful fidelity/
  trace-distance proof the repo cites but leaves as an obligation.  HONEST CAVEAT: the repo's
  quantity is `pmDist` (ℓ² distance `‖φ−ψ‖`), whereas the paper's — and this file's — quantity is the
  pure-state TRACE DISTANCE `√(1−|⟨φ|ψ⟩|²)`; the two are related-but-distinct metrics (both `≤ 2√ε`
  under the same agree-off-bad + bad-mass hypotheses).  `coset_quantum_deviation_trace_distance_le`
  instantiates this generic theorem on the actual coset state (via `cosetBandStateTwoAtMul_normalized`
  + `cosetBandStateTwoAtMul_jointWrapBad2_mass_le`), reproducing the coset's `ε = 2·mulNumWin/2^cm`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.CosetBornWeight
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCoset
namespace FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation

open FormalRV.SQIRPort
open FormalRV.Shor.CosetBornWeight (bornWeightOn bornWeightOn_nonneg)

/-- Born weight splits over a set and its complement: `bornWeightOn w S + bornWeightOn w Sᶜ
    = bornWeightOn w univ`.  Robust helper (avoids fragile `rw [bornWeightOn]` folds). -/
theorem bornWeightOn_compl {d : Nat} (w : QState d) (S : Finset (Fin d)) :
    bornWeightOn w S + bornWeightOn w Sᶜ = bornWeightOn w Finset.univ := by
  unfold bornWeightOn
  exact Finset.sum_add_sum_compl S (fun i => Complex.normSq (w i 0))

/-! ## §0. The pure-state overlap (fidelity numerator) `⟨u|v⟩ = Σ_i conj(uᵢ)·vᵢ`. -/

/-- The pure-state overlap `⟨u|v⟩ = Σ_i (uᵢ)* · vᵢ` on column-vector states (paper: the fidelity
    numerator `d = |⟨ψ_desired|ψ_actual⟩|`). -/
noncomputable def overlap {d : Nat} (u v : QState d) : ℂ :=
  ∑ i, (starRingEnd ℂ) (u i 0) * (v i 0)

/-- **Cauchy–Schwarz over a subset** (the off-`S` estimate of the paper, l.235): the magnitude of the
    partial overlap `Σ_{i∈T} (uᵢ)*·vᵢ` is at most `√(Σ_{i∈T}‖uᵢ‖²)·√(Σ_{i∈T}‖vᵢ‖²)`. -/
theorem norm_partial_overlap_le {d : Nat} (u v : QState d) (T : Finset (Fin d)) :
    ‖∑ i ∈ T, (starRingEnd ℂ) (u i 0) * (v i 0)‖
      ≤ Real.sqrt (∑ i ∈ T, Complex.normSq (u i 0)) * Real.sqrt (∑ i ∈ T, Complex.normSq (v i 0)) := by
  have htri : ‖∑ i ∈ T, (starRingEnd ℂ) (u i 0) * (v i 0)‖ ≤ ∑ i ∈ T, ‖u i 0‖ * ‖v i 0‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_mul, Complex.norm_conj]
  have hcs : (∑ i ∈ T, ‖u i 0‖ * ‖v i 0‖) ^ 2
      ≤ (∑ i ∈ T, ‖u i 0‖ ^ 2) * (∑ i ∈ T, ‖v i 0‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq T _ _
  have hnn : 0 ≤ ∑ i ∈ T, ‖u i 0‖ * ‖v i 0‖ := Finset.sum_nonneg (fun i _ => by positivity)
  have hstep : ∑ i ∈ T, ‖u i 0‖ * ‖v i 0‖
      ≤ Real.sqrt (∑ i ∈ T, ‖u i 0‖ ^ 2) * Real.sqrt (∑ i ∈ T, ‖v i 0‖ ^ 2) := by
    calc ∑ i ∈ T, ‖u i 0‖ * ‖v i 0‖
        = Real.sqrt ((∑ i ∈ T, ‖u i 0‖ * ‖v i 0‖) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((∑ i ∈ T, ‖u i 0‖ ^ 2) * (∑ i ∈ T, ‖v i 0‖ ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (∑ i ∈ T, ‖u i 0‖ ^ 2) * Real.sqrt (∑ i ∈ T, ‖v i 0‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _) _
  have hconv : ∀ (w : QState d), (∑ i ∈ T, ‖w i 0‖ ^ 2) = ∑ i ∈ T, Complex.normSq (w i 0) :=
    fun w => Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq (w i 0)).symm)
  rw [hconv u, hconv v] at hstep
  exact le_trans htri hstep

/-! ## §1. Lemma subvector-dot-product (main.tex l.205-249). -/

/-- **★ LEMMA (main.tex l.205, `lemma:subvector-dot-product`).**  For finite-dimensional unit vectors
    `u, v` agreeing on the subset `S` of basis indices (`∀ i∈S, uᵢ = vᵢ`),
        `2‖subvec(u,S)‖² − 1 ≤ |⟨u|v⟩|`,
    where `‖subvec(u,S)‖² = bornWeightOn u S`.  Proof (l.216-248): split `⟨u|v⟩` into the `S`-part
    (which equals the real `a = ‖subvec(u,S)‖²`) and the off-`S` part `T`; reverse triangle gives
    `|⟨u|v⟩| ≥ a − ‖T‖`; Cauchy–Schwarz + unit + agreement give `‖T‖ ≤ (1−a)`, so `|⟨u|v⟩| ≥ 2a−1`. -/
theorem subvector_dot_product_lower_bound {d : Nat} (u v : QState d) (S : Finset (Fin d))
    (hu : bornWeightOn u Finset.univ = 1) (hv : bornWeightOn v Finset.univ = 1)
    (hagree : ∀ i ∈ S, u i 0 = v i 0) :
    2 * bornWeightOn u S - 1 ≤ ‖overlap u v‖ := by
  set a : ℝ := bornWeightOn u S with ha
  set T : ℂ := ∑ i ∈ Sᶜ, (starRingEnd ℂ) (u i 0) * (v i 0) with hTdef
  -- the S-part of the overlap equals the real number `a`
  have hSpart : ∑ i ∈ S, (starRingEnd ℂ) (u i 0) * (v i 0) = (a : ℂ) := by
    rw [ha]; unfold bornWeightOn; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hagree i hi, ← Complex.normSq_eq_conj_mul_self]
  have hsplit : overlap u v = (a : ℂ) + T := by
    rw [overlap, ← Finset.sum_add_sum_compl S, hSpart, hTdef]
  -- born-weight bookkeeping
  have huC : bornWeightOn u Sᶜ = 1 - a := by
    have h := bornWeightOn_compl u S; rw [hu] at h; rw [ha]; linarith
  have hvS : bornWeightOn v S = a := by
    rw [ha]; unfold bornWeightOn
    exact Finset.sum_congr rfl (fun i hi => by rw [hagree i hi])
  have hvC : bornWeightOn v Sᶜ = 1 - a := by
    have h := bornWeightOn_compl v S; rw [hv, hvS] at h; linarith
  have ha_nonneg : 0 ≤ a := by rw [ha]; exact bornWeightOn_nonneg u S
  have h1a_nonneg : 0 ≤ 1 - a := by rw [← huC]; exact bornWeightOn_nonneg u Sᶜ
  -- bound ‖T‖ ≤ 1 − a via Cauchy–Schwarz (`bornWeightOn _ Sᶜ` is defeq to the raw off-S sum)
  have hT : ‖T‖ ≤ 1 - a := by
    rw [hTdef]
    refine le_trans (norm_partial_overlap_le u v Sᶜ) ?_
    -- `bornWeightOn _ Sᶜ` is DEFEQ to the raw off-S sum, so these `have`s retype `huC`/`hvC`
    have eu : (∑ i ∈ Sᶜ, Complex.normSq (u i 0)) = 1 - a := huC
    have ev : (∑ i ∈ Sᶜ, Complex.normSq (v i 0)) = 1 - a := hvC
    rw [eu, ev, ← Real.sqrt_mul h1a_nonneg, ← pow_two, Real.sqrt_sq h1a_nonneg]
  -- reverse triangle: ‖overlap‖ = ‖(a:ℂ) + T‖ ≥ ‖(a:ℂ)‖ − ‖T‖ = a − ‖T‖
  have hrev : a - ‖T‖ ≤ ‖overlap u v‖ := by
    rw [hsplit]
    have hr := norm_sub_norm_le ((a : ℂ)) (-T)
    have haC : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real]; exact Real.norm_of_nonneg ha_nonneg
    rw [haC, norm_neg, sub_neg_eq_add] at hr
    exact hr
  linarith [hrev, hT]

/-! ## §2. Theorem quantum-deviation (main.tex l.252-346). -/

/-- The pure-state TRACE DISTANCE `T = √(1 − |⟨u|v⟩|²)` (main.tex l.342). -/
noncomputable def traceDist {d : Nat} (u v : QState d) : ℝ :=
  Real.sqrt (1 - ‖overlap u v‖ ^ 2)

/-- The overlap of unit vectors has magnitude `≤ 1` (Cauchy–Schwarz; the fidelity `d ≤ 1`). -/
theorem overlap_norm_le_one {d : Nat} (u v : QState d)
    (hu : bornWeightOn u Finset.univ = 1) (hv : bornWeightOn v Finset.univ = 1) :
    ‖overlap u v‖ ≤ 1 := by
  have h := norm_partial_overlap_le u v Finset.univ
  rw [← bornWeightOn, ← bornWeightOn, hu, hv, Real.sqrt_one, mul_one] at h
  exact h

/-- **★★ THEOREM (main.tex l.252, `theorem:quantum-deviation`).**  If the desired state `u` and the
    actual state `v` are unit vectors that agree off the bad ("Deviated") set `B`, and `u` places Born
    weight `≤ ε` on `B` (the deviation bound), then the trace distance is `≤ 2√ε`.  Proof: the Lemma at
    `S = Bᶜ` gives fidelity `‖⟨u|v⟩‖ ≥ 2(1−ε) − 1 = 1 − 2ε` (l.326-333); then
    `√(1−d²) ≤ 2√ε` since `1 − d² = (1−d)(1+d) ≤ 2ε·2 = 4ε` (l.337-346). -/
theorem quantum_deviation_trace_distance_le {d : Nat} (u v : QState d) (B : Finset (Fin d)) (ε : ℝ)
    (hu : bornWeightOn u Finset.univ = 1) (hv : bornWeightOn v Finset.univ = 1)
    (hagree : ∀ i ∉ B, u i 0 = v i 0) (hε : bornWeightOn u B ≤ ε) :
    traceDist u v ≤ 2 * Real.sqrt ε := by
  set D : ℝ := ‖overlap u v‖ with hD
  -- fidelity lower bound via the Lemma at S = Bᶜ
  have hagree' : ∀ i ∈ Bᶜ, u i 0 = v i 0 := fun i hi => hagree i (Finset.mem_compl.mp hi)
  have hlem := subvector_dot_product_lower_bound u v Bᶜ hu hv hagree'
  have hBcompl : bornWeightOn u Bᶜ = 1 - bornWeightOn u B := by
    have h := bornWeightOn_compl u B; rw [hu] at h; linarith
  have hDlo : 1 - 2 * ε ≤ D := by rw [hD]; rw [hBcompl] at hlem; linarith
  have hDhi : D ≤ 1 := by rw [hD]; exact overlap_norm_le_one u v hu hv
  have hDnn : 0 ≤ D := by rw [hD]; positivity
  have hεnn : 0 ≤ ε := le_trans (bornWeightOn_nonneg u B) hε
  -- 1 − D² ≤ 4ε
  have hkey : 1 - D ^ 2 ≤ 4 * ε := by nlinarith [hDlo, hDhi, hDnn]
  have h1D2nn : 0 ≤ 1 - D ^ 2 := by nlinarith [hDhi, hDnn]
  -- √(1−D²) ≤ √(4ε) = 2√ε
  calc traceDist u v = Real.sqrt (1 - D ^ 2) := by rw [traceDist, hD]
    _ ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt hkey
    _ = 2 * Real.sqrt ε := by
        rw [show (4 : ℝ) * ε = 2 ^ 2 * ε by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-! ## §3. REPO CONNECTION — the coset case is an instance (reproduces `ε = 2·mulNumWin/2^cm`). -/

open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (cosetBandStateTwoAtMul cosetBandStateTwoAtMul_normalized
   cosetBandStateTwoAtMul_jointWrapBad2_mass_le bandEmbed2AtMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (jointWrapBad2)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)

/-- **The coset case is an instance of the generic theorem.**  For the actual two-coset band state
    `cosetBandStateTwoAtMul … 0 r' e` (normalized by `cosetBandStateTwoAtMul_normalized`, bad-mass
    `≤ 2·mulNumWin/2^cm` by `cosetBandStateTwoAtMul_jointWrapBad2_mass_le`) and ANY unit ideal state
    `videal` agreeing with it off the joint wrap-bad set, the generic Gidney-2019 theorem yields the
    paper-faithful trace distance `≤ 2√(2·mulNumWin/2^cm)` — reproducing the coset deviation `ε`.  The
    agree-off-bad witness is carried as a hypothesis (the coset chain's structural fact). -/
theorem coset_quantum_deviation_trace_distance_le
    (wEmax wMmax bits Le N cm r' e : Nat)
    (videal : QState (2 ^ expTopIdxVMul wEmax wMmax bits Le))
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hr' : r' < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitT : r' + (2 ^ cm - 1) * N < 2 ^ bits)
    (hv_unit : bornWeightOn videal Finset.univ = 1)
    (hagree : ∀ i ∉ (jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e),
        cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r' e i 0 = videal i 0) :
    traceDist (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r' e) videal
      ≤ 2 * Real.sqrt (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm) := by
  refine quantum_deviation_trace_distance_le
    (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r' e) videal
    ((jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e))
    (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)
    (cosetBandStateTwoAtMul_normalized wEmax wMmax bits Le N cm 0 r' e hN (by omega) hfitT)
    hv_unit hagree
    (cosetBandStateTwoAtMul_jointWrapBad2_mass_le wEmax wMmax bits Le N cm r' e hN hnw hr' hfit0 hfitT)

#verify_clean FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.norm_partial_overlap_le
#verify_clean FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.subvector_dot_product_lower_bound
#verify_clean FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.overlap_norm_le_one
#verify_clean FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.quantum_deviation_trace_distance_le
#verify_clean FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation.coset_quantum_deviation_trace_distance_le

end FormalRV.Audit.GidneyEkera2021.Gidney2019QuantumDeviation
