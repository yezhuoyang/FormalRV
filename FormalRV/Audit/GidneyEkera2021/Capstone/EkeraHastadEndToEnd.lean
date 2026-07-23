/-
  FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd
  ════════════════════════════════════════════════════════════════════════════
  AUDIT-HARDENED end-to-end assembly for GE2021 Ekerå–Håstad, with the vacuity check.

  This composes PRE-EXISTING theorems (no novelty claimed for them) into
  (A) a POSITIVITY guarantee for the ≥1/8−error success bound (closing the vacuity risk), and
  (B) the honest circuit ⟹ factors composition, with every obligation as an explicit hypothesis.

  Provenance of every composed object is in the section headers; nothing here re-proves pre-existing math.

  ── QFT STATUS (GE2021 §"The quantum Fourier transform", arXiv:1905.09749, main.tex:525–533) ──────────────
  The success bound here is on the COHERENT (ideal) `liftedTwoRegQFT`, which is PAPER-FAITHFUL for the
  success analysis: GE2021 analyzes success on the IDEAL QFT, stating verbatim (main.tex:533): "Note
  furthermore that when we analyze the success probabilities of Shor's algorithms, and the various
  derivatives, we assume the use of an ideal QFT even though the implemented QFT is technically an
  approximation."  The implemented QFT is semi-classical (main.tex:528–531, the recycled-qubit resource
  form), and its equivalence to the ideal is GE2021's OWN stated ASSUMPTION (approximation negligible), NOT
  proven by GE2021 or here.  So this bound matches the paper's rigor for success; it does NOT claim the
  implemented semi-classical circuit's success is proven (that equivalence is assumed, exactly as in the
  paper — "analyzed on ideal / implemented as approximation").
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulConcreteCapstone
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastad
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd

open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)

/-! ## Deliverable A — the vacuity check (positivity of the success bound).

The from-|0…0⟩ capstone's bound is `≥ 1/8 − 2·(nY+nX)·√(4·(1·(2·mulNumWin/2^cm)))`.  Nothing pinned `cm`,
so the RHS could be negative (vacuous).  Here we prove: if the coset pad satisfies
`8192·(nY+nX)²·mulNumWin ≤ 2^cm`, then the error term is `≤ 1/16`, hence the bound is `≥ 1/16 > 0`.
`cm := Nat.clog 2 (8192·(nY+nX)²·mulNumWin)` is an EXPLICIT function of the parameters realizing the pad. -/

/-- **★ (A) The error term is ≤ 1/16 under the explicit coset pad.**  Pure real analysis; no EH machinery. -/
theorem ge2021_error_le_sixteenth (A W cm : ℕ) (hpad : 8192 * A ^ 2 * W ≤ 2 ^ cm) :
    2 * (A : ℝ) * Real.sqrt (4 * (1 * (2 * (W : ℝ) / 2 ^ cm))) ≤ 1 / 16 := by
  have hP : (0 : ℝ) < 2 ^ cm := by positivity
  have harg : 4 * (1 * (2 * (W : ℝ) / 2 ^ cm)) = 8 * W / 2 ^ cm := by ring
  rw [harg]
  have hnn : (0 : ℝ) ≤ 8 * W / 2 ^ cm := by positivity
  set s := Real.sqrt (8 * W / 2 ^ cm) with hs_def
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 8 * W / 2 ^ cm := Real.sq_sqrt hnn
  have hsP : s ^ 2 * 2 ^ cm = 8 * W := by
    rw [hs_sq]; field_simp
  have hAnn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hpadR : (8192 : ℝ) * (A : ℝ) ^ 2 * (W : ℝ) ≤ 2 ^ cm := by exact_mod_cast hpad
  have hkey : 1024 * ((A : ℝ) * s) ^ 2 ≤ 1 := by
    nlinarith [hsP, hpadR, hP, sq_nonneg ((A : ℝ) * s), mul_nonneg hAnn hs_nn]
  nlinarith [hkey, mul_nonneg hAnn hs_nn, sq_nonneg (32 * (A : ℝ) * s - 1)]

/-- **★ (A) An explicit coset pad realizing the hypothesis.**  `cmPad A W := Nat.clog 2 (8192·A²·W)`
    satisfies `8192·A²·W ≤ 2^(cmPad A W)`, so `ge2021_error_le_sixteenth` applies unconditionally. -/
def cmPad (A W : ℕ) : ℕ := Nat.clog 2 (8192 * A ^ 2 * W)

theorem cmPad_spec (A W : ℕ) : 8192 * A ^ 2 * W ≤ 2 ^ cmPad A W :=
  Nat.le_pow_clog (by norm_num) _

/-- **★ (A) The success bound is ≥ 1/16 > 0 under the coset pad** — the vacuity check, abstracted.
    `1/8 − error ≥ 1/16` whenever `8192·A²·W ≤ 2^cm`. -/
theorem ge2021_success_bound_positive (A W cm : ℕ) (hpad : 8192 * A ^ 2 * W ≤ 2 ^ cm) :
    (1 / 16 : ℝ) ≤ 1 / 8 - 2 * (A : ℝ) * Real.sqrt (4 * (1 * (2 * (W : ℝ) / 2 ^ cm))) := by
  have := ge2021_error_le_sixteenth A W cm hpad
  linarith

#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_error_le_sixteenth
#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.cmPad_spec
#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_success_bound_positive

/-! ## Deliverable B1 — the literal circuit succeeds with POSITIVE probability.

Composition ONLY (no re-derivation): the PRE-EXISTING from-|0…0⟩ capstone
`EHMulConcreteCapstone.ehMul_from_zero_prepScratch_success_concrete` (bound `≥ 1/8 − error`) chained with
Deliverable A (`error ≤ 1/16`).  The conclusion's RHS is the LITERAL circuit's good-control probability
(inferred from the capstone term — it contains inline proof arguments that cannot be transcribed). -/

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone
  (EHMulConcreteSideConditions ehMul_from_zero_prepScratch_success_concrete)

/-- **★ (B1) The literal from-|0…0⟩ EH circuit's good-control probability is ≥ 1/16 > 0.**  Under the
    mechanical bundle, `EHNoWrap`, and the coset pad, the exact same circuit whose bound was `≥ 1/8 − error`
    now has a POSITIVE lower bound — closing the vacuity risk on the REAL circuit.  Pure composition.
    Stated as a `def` because its conclusion's RHS is the literal capstone circuit sum, whose type carries
    inline proof terms and can only be INFERRED (never transcribed). -/
def ge2021_circuit_success_prob_positive
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S)
    (hpad : 8192 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) ^ 2
              * mulNumWin (cm + rest) wMmax ≤ 2 ^ cm) :=
  le_trans
    (ge2021_success_bound_positive
      (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) (mulNumWin (cm + rest) wMmax) cm hpad)
    (ehMul_from_zero_prepScratch_success_concrete S wEmax wMmax cm rest ginv y_inv_inv params hnw)

/-! ## Deliverable B2 — the honest CHAINED circuit ⟹ RSA-factors recovery.

The probability `≥ 1/16` attaches to the RECOVERY EVENT itself: the literal circuit's measured control
outcome lands in the set of good outcomes FROM WHICH the carried lattice post-processing recovers the
factors.  This is a SINGLE fused inequality — NOT `(circuit succeeds) ∧ (unrelated algebra)`:

  `1/16 ≤ ∑_{x ∈ goodPairControls | (latticePostProcess x)+1 ± √(…) = 2a+1, 2b+1} prob_partial_meas(circuit, x)`.

Removing the recovery predicate changes the index set, so the two are inseparable.  `S.d = a+b` appears
ONLY as the RSA-setup relation `hd`; the factor-formula correctness on the recovered DL is
`ge2021_ekera_hastad_per_run` (via `ekera_recover_actual`).

⚠️⚠️ FAITHFULNESS CAVEAT — `hrecover` is an IDEALIZATION strictly STRONGER than Ekerå's Lemma 1/2, and is
NOT discharged.  Read the "end-to-end" as CONDITIONAL, never as "the circuit's measurement recovers the
factors".  Three precise gaps to the paper:
  (1) CERTAIN vs PROBABILISTIC: `hrecover` asserts recovery on EVERY good outcome; Ekerå's real Lemma 1/2
      is probabilistic and succeeds only on a lattice-good SUBSET of the good outcomes.
  (2) ALL-GOOD vs LATTICE-GOOD ⇒ NO EXTRA PROBABILISTIC CONTENT: because `hrecover` makes the recovery
      predicate provably TOTAL on `goodPairControls`, `filter_true_of_mem` fires and this bound reduces
      EXACTLY to B1 (`ge2021_circuit_success_prob_positive`).  It adds nothing beyond
      "B1 ∧ (assume the lattice step always works)"; it does NOT show the measurement determines `d`.
  (3) EXISTENCE vs EFFICIENCY: `latticePostProcess` is a FREE function and `hrecover` is satisfiable by
      `fun _ => S.d` (the constant returning the KNOWN answer — exactly what the witness plugs in).  So the
      formalized obligation is "∃ a function returning `d` on good outcomes" (trivially true), NOT "an
      EFFICIENT lattice/CVP algorithm computes `d` from the measurement data" (the paper's actual claim).
A faithful Lemma 1/2 needs LLL/CVP theory absent from Mathlib — the research wall.  The genuine new results
of this file are A + B1 (the literal circuit's good-outcome probability is a positive constant `≥ 1/16`);
B2 is the correctly-SHAPED conditional wrapper, whose only writable substantive content is the
recovery-totality theorem `ge2021_recoverySet_eq_goodControls` below. -/

open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EkeraHastad (ge2021_ekera_hastad_per_run)

/-- **★ (B2, substantive core — a genuine `theorem`) The recovery-success set IS the full good-control set.**
    Under the RSA structure and the CARRIED, IDEALIZED Lemma-1/2 obligation `hrecover` (see the caveat
    above — it asserts CERTAIN recovery on EVERY good outcome, stronger than the paper), the subset of
    measured good outcomes from which `latticePostProcess` recovers `2a+1, 2b+1` equals ALL good outcomes.
    This is exactly why the conditional B2 reduces to B1 — the honest, writable content of the chaining. -/
theorem ge2021_recoverySet_eq_goodControls
    (S : EHWeldSetting) (wEmax : Nat) (a b : ℕ)
    (latticePostProcess :
      Fin (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) → ℕ)
    (hab : b ≤ a) (hd : S.d = a + b) (hNfac : S.N = (2 * a + 1) * (2 * b + 1))
    (hrecover : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
        latticePostProcess x = S.d) :
    (goodPairControls S (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))).filter
      (fun x => (latticePostProcess x + 1)
            + ((latticePostProcess x + 1) * (latticePostProcess x + 1) - S.N).sqrt = 2 * a + 1
          ∧ (latticePostProcess x + 1)
            - ((latticePostProcess x + 1) * (latticePostProcess x + 1) - S.N).sqrt = 2 * b + 1)
    = goodPairControls S (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)) :=
  Finset.filter_true_of_mem (fun x hx => by
    rw [hrecover x hx]
    exact (ge2021_ekera_hastad_per_run S.ℓ S.m S.d S.h_ℓ S.h_m S.h_d0 S.h_dlt a b S.N hab hd hNfac).2)

/-- **★ (B2) CHAINED end-to-end (CONDITIONAL): prob ≥ 1/16 of a measured outcome from which the lattice
    recovers the RSA factors.**  The probability is over the recovery-success subset of the circuit's good
    outcomes (`ge2021_recoverySet_eq_goodControls` shows this subset = all good outcomes under the idealized
    `hrecover`, so it reduces to B1).  ⚠️ CONDITIONAL on the idealized, undischarged `hrecover` — see the
    section caveat: it is stronger than Ekerå Lemma 1/2 and has no computational teeth.  A `def` (not a
    `theorem`) SOLELY because its conclusion embeds the literal capstone circuit, whose type carries inline
    proof terms that cannot be transcribed into an explicit signature; it is nonetheless a kernel-checked
    proof of its (inferred) Prop, as `#verify_clean` confirms. -/
def ge2021_end_to_end_circuit_recovers_factors
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat) (a b : ℕ)
    (latticePostProcess :
      Fin (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) → ℕ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S)
    (hpad : 8192 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) ^ 2
              * mulNumWin (cm + rest) wMmax ≤ 2 ^ cm)
    (hab : b ≤ a) (hd : S.d = a + b) (hNfac : S.N = (2 * a + 1) * (2 * b + 1))
    (hrecover : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
        latticePostProcess x = S.d) :=
  le_of_le_of_eq
    (ge2021_circuit_success_prob_positive S wEmax wMmax cm rest ginv y_inv_inv params hnw hpad)
    (Finset.sum_congr
      (ge2021_recoverySet_eq_goodControls S wEmax a b latticePostProcess hab hd hNfac hrecover).symm
      (fun _ _ => rfl))

#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_circuit_success_prob_positive
#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_recoverySet_eq_goodControls
#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.ge2021_end_to_end_circuit_recovers_factors

/-! ## Non-vacuity — a CONCRETE DISTINCT-PRIME RSA + no-wrap witness.

`N = 143 = 11·13` (DISTINCT primes, RSA form `(2·6+1)(2·5+1)`, so `a=6 ≠ b=5`), `g = 2` a primitive-λ
element mod `143` of order `r = 60` (`ord₁₁(2)=10`, `ord₁₃(2)=12`, `lcm=60`), `ℓ=1, m=4, d=11 = 6+5`.
No-wrap: `2^(ℓ+m) + 2^ℓ·d = 32 + 22 = 54 ≤ 60 = r`.  Register/budget: `wEmax=5, wMmax=1, cm=20, rest=8`
(`bits = eBaseDefaultVMul 5 1 28 = 98`).  Pad: `8192·(1+1)²·28 = 917504 ≤ 2^20`.  `latticePostProcess` is
instantiated as the constant `fun _ => 11` (the true DL — at toy scale it is known; at cryptographic scale
this slot is the real lattice/CVP).  Every hypothesis is `decide`-checked, so
`ge2021_end_to_end_circuit_recovers_factors` is INHABITED at a genuine RSA instance — NOT vacuous, and now
at DISTINCT primes.  (Cryptographic-scale `EHNoWrap` for large RSA remains the open number-theoretic step.) -/

open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)

/-- A DISTINCT-PRIME RSA-form (`143 = 11·13`) Ekerå–Håstad weld setting satisfying `EHNoWrap` (order `60 ≥ 54`). -/
def weldWitnessRSA : EHWeldSetting where
  ℓ := 1
  m := 4
  d := 11
  g := 2
  y_elt := 46
  y_inv := 28
  N := 143
  bits := 98
  r := 60
  h_ℓ := by decide
  h_m := by decide
  h_d0 := by decide
  h_dlt := by decide
  h_y_elt := by decide
  h_y_inv := by decide
  h_N := by decide
  h_bits := by decide
  h_r_pos := by decide
  h_r_period := by decide
  h_r_minimal := by intro s hs0 hs; interval_cases s <;> decide

theorem weldWitnessRSA_noWrap : EHNoWrap weldWitnessRSA := by
  show 2 ^ (weldWitnessRSA.ℓ + weldWitnessRSA.m) + 2 ^ weldWitnessRSA.ℓ * weldWitnessRSA.d
      ≤ weldWitnessRSA.r
  decide

/-- The mechanical side conditions for the capstone at the `N=143` witness — all `decide`-checked. -/
def weldWitnessRSA_params : EHMulConcreteSideConditions weldWitnessRSA 5 1 20 8 72 46 where
  hwEmax := by decide
  hwMmax := by decide
  hcm := by decide
  hgg := by decide
  hyi := by decide
  hbudget := by decide
  hfit0 := by decide
  hfitAll := by
    intro r
    have hr : r.val < 143 := r.isLt
    show r.val + (2 ^ 20 - 1) * 143 < 2 ^ 28
    omega
  hfitT := by
    intro r hr
    replace hr : r < 143 := hr
    show r + (2 ^ 20 - 1) * 143 < 2 ^ (98 : ℕ)
    omega
  ht := by decide

/-- **★ NON-VACUITY of the chained end-to-end theorem at DISTINCT primes.**
    `ge2021_end_to_end_circuit_recovers_factors` is INHABITED at the concrete `N = 143 = 11·13` witness
    (`a = 6 ≠ b = 5`), with `latticePostProcess := fun _ => 11` recovering the true DL — so the theorem is
    not vacuously true, and at a genuine two-distinct-prime RSA modulus. -/
noncomputable def weldWitnessRSA_endToEnd :=
  ge2021_end_to_end_circuit_recovers_factors weldWitnessRSA 5 1 20 8 72 46 6 5
    (fun _ => 11) weldWitnessRSA_params weldWitnessRSA_noWrap
    (by decide) (by decide) (by decide) (by decide) (fun _ _ => rfl)

#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.weldWitnessRSA_noWrap
#verify_clean FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd.weldWitnessRSA_endToEnd

end FormalRV.Audit.GidneyEkera2021.EkeraHastadEndToEnd
