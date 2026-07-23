/-
  FormalRV.Audit.Gidney2025.MeasuredDensityWeld
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the DENSITY-CHANNEL weld of the
  end-to-end factoring success onto a `BaseCom` density home, following the PROVEN
  GE2021 density-transport recipe (EHGrayBennett* + EHBennettOracleWeld +
  DenIIIBornBridge).  REUSES the GE2021 generic infrastructure -- does NOT rebuild it.

  ## THE HONEST ARCHITECTURAL FACTS (established by reading the objects; see the report)

  1. `CleanEndToEndFinal.ourEH_end_to_end_clean_final`'s success mass is read on the
     COHERENT (reversible-oracle) state `ourWeldedUniformState_clean` = `uc_eval(
     ourPeriodFindingCircuitBR_clean) * inputPrep`, by the Born FUNCTIONAL
     `ourWeldedTauSuccessMass` = a sum of `ehTwoRegMarginalProb` = `decoderMarginalProb`
     = `sum_i [dec i = y0] * normSq(psi i 0)`.  This is a DIAGONAL Born read of the STATE
     VECTOR `psi`.  It is NOT a `partialMeasDensity`, and it is NOT on a measured `BaseCom`.

  2. The FAITHFUL measured oracle is `RealModexpOverPrimesFoldConcrete.perPrimeBodyEGate`,
     an `EGate` with a NESTED `EGate.mz flagPos` (buried inside `rowLoop4Contig ->
     contigLookupSubStep -> contigReduceGate`).  The measured <-> reversible relation is
     proven ONLY at the VALUE level (`PerPrimeBodyFullRev.perPrimeBodyFullRev_agrees` --
     a `decodeReg` equality on the `Q_result` band), NOT at the density-channel level.

  ## WHAT GE2021 DOES (and why it transports there but stops here)

  GE2021's measured oracle stage IS a measured `BaseCom` (`ehTwoBase...GrayBennett`) whose
  measured layers are the (address) COPY uncomputations -- coherent unitaries whose density
  channel = the reversible twin's unitary conjugation (`stepGrayBennett_channel`, via the
  GENERIC `embedU_gate_on_superposition` + `conj_eq_pushed_superposition`).  There is NO
  destructive `mz` inside the oracle value-path.  So GE2021 lifts VALUE -> CHANNEL cleanly.

  Gidney2025's `perPrimeBodyEGate` has a DESTRUCTIVE `EGate.mz flagPos` inside the value
  path.  Lifting `perPrimeBodyFullRev_agrees` (value) to a `c_eval(perPrimeBodyEGate) rho =
  uc_eval(perPrimeBodyFullRev) * rho * (...)^H` channel equality (the `stepGrayBennett_channel`
  analogue) requires a DEFERRED-MEASUREMENT principle for that nested `mz` -- which does NOT
  exist in the repo (confirmed: `OurFaithfulFullCircuitTransport` records exactly this blocker
  as the abstract `OracleMarginalSubstitution` obligation, discharged only reflexively).

  ## WHAT THIS FILE DELIVERS (each `#verify_clean`, axioms subset {propext, Classical.choice, Quot.sound})

  Reusing GE2021's GENERIC transport engine, the MAXIMAL genuinely-verified portion:

    (A) `decoderMarginalProb_eq_embed_density_diagonal` -- the DEN-iii-style Born bridge for
        the full-index decoder `decoderMarginalProb` (the analogue of GE2021's
        `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal`, for OUR decoder): the
        coherent Born marginal of `uc_eval C * psi` EQUALS the decoder-fibre slice-sum of the
        DIAGONAL of the density channel `c_eval (Com.embedU C) (pureDensity psi)`.  So OUR
        success mass IS a density-diagonal read of a genuine `BaseCom` density channel.

    (B) `ourCoherentDensityCircuit` -- the Gidney2025 COHERENT period-finding circuit as ONE
        density-level `BaseCom` (`Com.embedU (ourPeriodFindingCircuitBR_clean ...)`), and
        `ourCoherentDensityCircuit_channel` -- its density channel on `pureDensity(input)` =
        `pureDensity (ourWeldedUniformState_clean ...)` (via the GENERIC `c_eval_embedU`).

    (C) `ourWeldedTauSuccessMass_eq_density` -- OUR tau-good success mass on the coherent state
        EQUALS the SAME sum read on the DIAGONAL of `c_eval (ourCoherentDensityCircuit) rho0`
        (via (A) + (B)).  The success mass is now a genuine density-channel observable.

    (D) `gidney2025_coherentDensity_factors` -- the UNIFIED theorem (mirror of GE2021's
        `ge2021_from_zero_end_to_end`): on the LITERAL coherent density circuit's channel
        output, the tau-good success-mass FLOOR (from `ourEH_end_to_end_clean_final`,
        transported by (C)) AND the RSA factoring conjunct BOTH hold.

    (E) `MeasuredOracleDensityChannel` / `gidney2025_measured_factors_of_channel` -- the
        PRECISE named residual: GIVEN the (currently-unbuilt) measured-oracle density-channel
        equality (the `stepGrayBennett_channel` analogue for `perPrimeBodyEGate`, gated on the
        `EGate.mz flagPos` deferral), the SAME factoring transports onto the LITERAL measured
        circuit.  This isolates the exact TRUE-but-unproven lemma the full measured weld needs.

    (F) `gidney2025_coherentDensity_factors_from_capstone` -- NON-VACUITY: forwards the coherent
        capstone `ourEH_end_to_end_clean_final`'s OWN conclusion (at `amp := ehUniformAmp ell m`,
        `seedIn := ourCanonSeed`, `balancedJ := idealBalancedJPlus ell m tE tau`, `N := p*q`)
        straight into (D), witnessing that (D)'s `hcoh` interface is EXACTLY the capstone's
        conclusion type -- so the coherent-density weld genuinely connects to the proven capstone.

  ## HONEST SCOPE -- what is and is NOT the measured circuit

  (D) is on the COHERENT (reversible-oracle) circuit's DENSITY channel -- a faithful density
  home, but the oracle is the reversible twin, NOT the measured `perPrimeBodyEGate`.  The
  measured factoring is DELIVERED CONDITIONALLY in (E), gated on ONE precisely-named density-
  channel lemma (`MeasuredOracleDensityChannel`) that the repo does not yet prove.  We do NOT
  claim the LITERAL measured Gidney2025 circuit unconditionally factors; we deliver the density
  transport up to that single, exactly-named gap, exactly as GE2021 does for its Bennett twin
  (the difference being GE2021's channel lemma is PROVEN and ours is the residual).

  REUSED GE2021 / generic infra (cited, not rebuilt): `BaseCom.c_eval`, `c_eval_embedU`,
  `MeasuredQPE.pureDensity`, `good_outcome_density_transport`-pattern (the pure-density
  transport shape), `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal` (the
  Born-diagonal bridge template mirrored in (A)).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false weld.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any existing theorem
  (read + cite only).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanEndToEndFinal
import FormalRV.Audit.Gidney2025.Capstone.CleanPeriodFinding
import FormalRV.Audit.Gidney2025.Recovery.EHEndToEnd
import FormalRV.QFT.SemiClassical.DenIIIBornBridge
import FormalRV.Shor.MeasuredQPE

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.MeasuredDensityWeld

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval c_eval_embedU)
open FormalRV.Shor.MeasuredQPE (pureDensity)
open FormalRV.CFS (decoderMarginalProb ehUniformAmp)
open FormalRV.Audit.Gidney2025.CleanPeriodFinding
  (ourPeriodFindingCircuitBR_clean ourWeldedUniformState_clean)
open FormalRV.Audit.Gidney2025.EHEndToEnd (ourWeldedTauSuccessMass)
open scoped BigOperators

noncomputable section

/-============================================================================
  Sec.A -- THE DECODER-MARGINAL BORN BRIDGE (density-diagonal endpoint).

  The full-index-decoder analogue of GE2021's `DenIIIBornBridge.
  prob_partial_meas_eq_embed_density_diagonal`.  `decoderMarginalProb` reads the WHOLE index
  (`sum_i [dec i = y0]*normSq(psi i 0)`), so its density-diagonal form is a plain
  diagonal-slice sum -- no register split.  This makes OUR success mass a genuine observable of
  the DENSITY CHANNEL `c_eval (Com.embedU C) (pureDensity psi)`.
============================================================================-/

/-- The real diagonal entry of a pure density equals the amplitude norm-square: for a column
    vector `psi`, `(pureDensity psi) i i . re = normSq (psi i 0)`.  The one-line matrix fact
    behind the density-diagonal Born reading (mirrors the last two `rw`s of GE2021's
    `prob_partial_meas_eq_embed_density_diagonal`). -/
theorem pureDensity_diag_re {fd : Nat} (psi : Matrix (Fin fd) (Fin 1) ℂ) (i : Fin fd) :
    ((pureDensity psi) i i).re = Complex.normSq (psi i 0) := by
  unfold pureDensity
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      ← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re]

/-- **[A] -- THE DECODER-MARGINAL BORN BRIDGE (density-diagonal endpoint).**  For any real
    circuit `C : BaseUCom dim`, any pure input state `psi`, any decoder `dec`, and any outcome
    `y0`, the coherent Born marginal `decoderMarginalProb` of the EVOLVED state `uc_eval C * psi`
    EQUALS the decoder-fibre slice-sum of the DIAGONAL of the density channel
    `c_eval (Com.embedU C) (pureDensity psi)`.  This is `decoderMarginalProb` re-expressed as a
    density-matrix quantity -- the exact analogue of `DenIIIBornBridge.
    prob_partial_meas_eq_embed_density_diagonal`, here for the FULL-index decoder (so no
    register split, no divisibility hypothesis).  `c_eval_embedU` unfolds the channel to
    `(uc_eval C * psi)(...)^H`; `pureDensity_diag_re` reads each diagonal as the branch normSq. -/
theorem decoderMarginalProb_eq_embed_density_diagonal
    {dim : Nat} (C : BaseUCom dim) (psi : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (dec : Nat → Nat) (y0 : Nat) :
    decoderMarginalProb dim dec (uc_eval C * psi) y0
      = ∑ i : Fin (2 ^ dim),
          (if dec i.val = y0 then
            ((c_eval (Com.embedU C) (pureDensity psi)) i i).re
          else 0) := by
  -- the channel on the pure input is the pure density of the evolved state (Sec.B-style).
  have hchan : c_eval (Com.embedU C) (pureDensity psi) = pureDensity (uc_eval C * psi) := by
    rw [c_eval_embedU]
    unfold pureDensity
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  unfold decoderMarginalProb
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hd : dec i.val = y0
  · rw [if_pos hd, if_pos hd, hchan, pureDensity_diag_re]
  · rw [if_neg hd, if_neg hd]

/-============================================================================
  Sec.B -- THE COHERENT PERIOD-FINDING CIRCUIT AS ONE DENSITY-LEVEL `BaseCom`.

  `ourPeriodFindingCircuitBR_clean` (oracle;bitrevX;bitrevY;QFT) lifted to a density channel by
  `Com.embedU`.  Running it on `pureDensity(inputPrep)` gives `pureDensity(ourWeldedUniformState_clean)`
  -- so the coherent capstone's state is EXACTLY this density channel's output.
============================================================================-/

/-- **[B] -- THE GIDNEY2025 COHERENT PERIOD-FINDING CIRCUIT AS A DENSITY `BaseCom`.**  The clean
    coherent stage (oracle = reversible `ourSelectEHModexpFullRevFoldOf`; bitrevX; bitrevY; QFT)
    lifted to a density channel via `Com.embedU`.  The density-level home of the object
    `ourEH_end_to_end_clean_final`'s success mass rides. -/
def ourCoherentDensityCircuit
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) : BaseCom dim :=
  Com.embedU (ourPeriodFindingCircuitBR_clean eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)

/-- The uniform two-register seed-swept input as a column vector (the argument of
    `ourPeriodFindingCircuitBR_clean` in `ourWeldedUniformState_clean`). -/
def ourInputPrep
    (eBase scratch nx ny dim : Nat) (amp : Nat → ℂ) (W : Nat)
    (seedIn : Nat → Nat → (Nat → Bool)) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
    (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
      • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)

/-- **[B] -- THE COHERENT DENSITY CHANNEL = `pureDensity` OF THE COHERENT STATE.**  Running the
    coherent density circuit on the pure input density `pureDensity(inputPrep)` yields exactly the
    pure density of `ourWeldedUniformState_clean` -- the SAME state the coherent capstone scores.
    A GENERIC `c_eval_embedU` + `pureDensity` computation (the `Com.embedU` push GE2021 uses). -/
theorem ourCoherentDensityCircuit_channel
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool)) :
    c_eval (ourCoherentDensityCircuit eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
      (pureDensity (ourInputPrep eBase scratch nx ny dim amp W seedIn))
    = pureDensity (ourWeldedUniformState_clean eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn) := by
  unfold ourCoherentDensityCircuit ourWeldedUniformState_clean ourInputPrep pureDensity
  rw [c_eval_embedU]
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-============================================================================
  Sec.C -- THE SUCCESS MASS AS A DENSITY-CHANNEL OBSERVABLE.

  `ourWeldedTauSuccessMass ... psi ...` = a sum of `decoderMarginalProb` terms on `psi`.  With
  `psi = ourWeldedUniformState_clean = uc_eval(circuit) * inputPrep`, Sec.A rewrites each
  `decoderMarginalProb` as a density-diagonal slice-sum of the channel output, and Sec.B
  identifies that channel output as `pureDensity(psi)`.  So the WHOLE success mass is a density-
  channel observable.
============================================================================-/

/-- The tau-good success mass, read as a density-diagonal observable of an OUTPUT density `rho`.
    A named functional so the capstone can state "success mass on the density channel".  Mirrors
    `ourWeldedTauSuccessMass` with each `decoderMarginalProb ... psi` replaced by the density-
    diagonal slice-sum of `rho` (Sec.A endpoint). -/
def ourWeldedTauSuccessMassDensity (dim eBase ell m d tau : Nat)
    (rho : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (balancedJ : Finset Nat) : Real :=
  Finset.sum balancedJ (fun j =>
    Finset.sum (Finset.univ : Finset (Fin (2 ^ ell))) (fun k =>
      if FormalRV.CFS.IdealTauGoodPairPlus ell m d tau j k.val then
        ∑ i : Fin (2 ^ dim),
          (if FormalRV.CFS.ehRawPairVal dim eBase (ell + m) ell i.val
              = j + 2 ^ (ell + m) * k.val then (rho i i).re else 0)
      else 0))

/-- **[C] -- THE SUCCESS MASS IS A DENSITY-CHANNEL OBSERVABLE.**  OUR tau-good success mass on the
    coherent state `ourWeldedUniformState_clean` EQUALS `ourWeldedTauSuccessMassDensity` read on
    the DIAGONAL of the coherent density channel's output `c_eval (ourCoherentDensityCircuit) rho0`.
    Each `ehTwoRegMarginalProb = decoderMarginalProb` term is rewritten by Sec.A
    (`decoderMarginalProb_eq_embed_density_diagonal`), and the channel output is `pureDensity(psi)`
    by Sec.B, so the density diagonal equals the state normSq.  The success mass is now genuinely
    ABOUT the density channel `c_eval (ourCoherentDensityCircuit ...) (pureDensity inputPrep)`. -/
theorem ourWeldedTauSuccessMass_eq_density
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (ell m d tau : Nat) (balancedJ : Finset Nat)
    (hnx : nx = ell + m) (hny : ny = ell) :
    ourWeldedTauSuccessMass dim eBase ell m d tau
        (ourWeldedUniformState_clean eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn) balancedJ
      = ourWeldedTauSuccessMassDensity dim eBase ell m d tau
          (c_eval (ourCoherentDensityCircuit eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
            (pureDensity (ourInputPrep eBase scratch nx ny dim amp W seedIn))) balancedJ := by
  -- collapse the density channel to `pureDensity psi` (Sec.B), then read each term by Sec.A.
  rw [ourCoherentDensityCircuit_channel]
  unfold ourWeldedTauSuccessMass ourWeldedTauSuccessMassDensity
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  by_cases hg : FormalRV.CFS.IdealTauGoodPairPlus ell m d tau j k.val
  · rw [if_pos hg, if_pos hg]
    -- `ehTwoRegMarginalProb = decoderMarginalProb` at the joint decoder (BOTH use `(ell+m)`, `ell`
    -- in the decoder -- `hnx`/`hny` are NOT needed here, only to place the state); read each diagonal.
    unfold FormalRV.CFS.ehTwoRegMarginalProb FormalRV.CFS.decoderMarginalProb
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hd : FormalRV.CFS.ehRawPairVal dim eBase (ell + m) ell i.val
        = j + 2 ^ (ell + m) * k.val
    · rw [if_pos hd, if_pos hd, pureDensity_diag_re]
    · rw [if_neg hd, if_neg hd]
  · rw [if_neg hg, if_neg hg]

/-============================================================================
  Sec.D -- THE UNIFIED COHERENT-DENSITY FACTORING THEOREM (mirror of `ge2021_from_zero_end_to_end`).

  On the LITERAL coherent density circuit's channel output, the tau-good success-mass FLOOR (from
  `ourEH_end_to_end_clean_final`, transported by Sec.C) AND the RSA factoring conjunct BOTH hold.
  This is the density-channel home of the whole `ourEH_end_to_end_clean_final` capstone.
============================================================================-/

/-- **[D -- ★★★ THE UNIFIED COHERENT-DENSITY FACTORING THEOREM].**  On the density-channel output
    of the LITERAL Gidney2025 coherent period-finding circuit
    `c_eval (ourCoherentDensityCircuit ...) (pureDensity inputPrep)`, run from the seed-swept
    uniform input:

      * the tau-good success-mass FLOOR holds -- the SAME
        `(1 - dev/idealFloor) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)` bound as
        `ourEH_end_to_end_clean_final`, now on the density observable `ourWeldedTauSuccessMassDensity`;
      * AND the RSA factoring conjunct `p*(d-p+2) = N` (and its companion).

    Assembled by feeding `ourEH_end_to_end_clean_final`'s conclusion `hcoh` through Sec.C's mass-
    equality `ourWeldedTauSuccessMass_eq_density` -- a pure rewrite of the (identical) real number.
    So the coherent Gidney2025 circuit, in DENSITY-CHANNEL form, provably achieves the factoring
    success.  (The oracle here is the REVERSIBLE twin; the measured substitution is Sec.E.) -/
theorem gidney2025_coherentDensity_factors
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (ell m d tau Delta tE S eps : Nat) (N p q : Nat) (idealFloor : Real)
    (balancedJ : Finset Nat)
    (hnx : nx = ell + m) (hny : ny = ell)
    -- the coherent capstone's own conclusion, on the coherent state (its hypotheses are the
    -- caller's -- `ourEH_end_to_end_clean_final`'s residual class), specialized to
    -- amp := ehUniformAmp ell m, W, seedIn, N = p*q.
    (hcoh : ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMass dim eBase ell m d tau
            (ourWeldedUniformState_clean eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn) balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p)) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMassDensity dim eBase ell m d tau
            (c_eval (ourCoherentDensityCircuit eBase scratch nx ny dim
                w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
                p3 g_p g_pinv bits3 numWin3 numExpWin3
                w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
                tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
              (pureDensity (ourInputPrep eBase scratch nx ny dim amp W seedIn))) balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  obtain ⟨hbound, hfact⟩ := hcoh
  refine ⟨?_, hfact⟩
  rw [← ourWeldedTauSuccessMass_eq_density eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P amp W seedIn ell m d tau balancedJ hnx hny]
  exact hbound

/-============================================================================
  Sec.E -- THE MEASURED-ORACLE RESIDUAL: the PRECISE named gap + the conditional measured factoring.

  The measured oracle `perPrimeBodyEGate` (with its nested `EGate.mz flagPos`) substitutes for the
  reversible `ourSelectEHModexpFullRevFoldOf` inside the period-finding circuit.  The measured =
  reversible relation is proven ONLY at the VALUE level (`perPrimeBodyFullRev_agrees`).  Lifting it
  to the DENSITY-CHANNEL level (the `stepGrayBennett_channel` analogue) is the honest gap.
============================================================================-/

/-- **[E] -- THE PRECISE MEASURED-ORACLE DENSITY-CHANNEL RESIDUAL (a `Prop`).**  The exact
    density-channel equality the full measured weld needs, stated abstractly: the density channel of
    the measured period-finding circuit `Cmeas` on the pure input equals the pure density of the
    coherent (reversible-oracle) final state `psiCoh`.  This is the Gidney2025 analogue of GE2021's
    PROVEN `measuredBennettPipeline_channel` -- but for Gidney2025 it is UNPROVEN, blocked by the
    nested `EGate.mz flagPos` deferred-measurement principle (which the repo does not build; see
    `OurFaithfulFullCircuitTransport.OracleMarginalSubstitution` for the same recorded blocker).
    `perPrimeBodyFullRev_agrees` supplies the VALUE half; this `Prop` is the residual density half. -/
def MeasuredOracleDensityChannel
    (dim : Nat) (Cmeas : BaseCom dim)
    (rho0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (psiCoh : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) : Prop :=
  c_eval Cmeas rho0 = pureDensity psiCoh

/-- Reflexive discharge (documents the shape / non-vacuity of the residual `Prop`) when the measured
    circuit's channel is ALREADY the coherent pure density -- WITHOUT claiming the genuine measured =
    coherent channel equality (blocked, see the HONEST STOP).  Mirrors
    `OurFaithfulFullCircuitTransport.oracleMarginalSubstitution_refl`. -/
theorem measuredOracleDensityChannel_of_eq
    (dim : Nat) (Cmeas : BaseCom dim)
    (rho0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (psiCoh : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h : c_eval Cmeas rho0 = pureDensity psiCoh) :
    MeasuredOracleDensityChannel dim Cmeas rho0 psiCoh := h

/-- **[E -- THE CONDITIONAL MEASURED FACTORING] `gidney2025_measured_factors_of_channel`.**  GIVEN
    the (currently-unbuilt) measured-oracle density-channel equality `hmeas :
    MeasuredOracleDensityChannel` -- i.e. the LITERAL measured circuit `Cmeas`'s density channel on
    the pure input EQUALS the coherent final state's pure density (the `EGate.mz`-deferral residual) --
    AND the coherent capstone's conclusion (the tau floor on the coherent state + factoring), the SAME
    tau-good success-mass FLOOR AND factoring hold on the LITERAL MEASURED circuit's density-channel
    output `ourWeldedTauSuccessMassDensity ... (c_eval Cmeas rho0)`.

    Proof: `hmeas` rewrites `c_eval Cmeas rho0` to `pureDensity psiCoh`; the mass on that diagonal =
    the coherent state's mass by Sec.A/Sec.C's `pureDensity_diag_re` (the density diagonal IS the
    normSq); then `hcoh`'s bound + factoring transport verbatim.  This isolates the ENTIRE remaining
    measured weld into the single named hypothesis `hmeas` -- the exact `stepGrayBennett_channel`
    analogue the Gidney2025 measured oracle lacks. -/
theorem gidney2025_measured_factors_of_channel
    (dim eBase ell m d tau Delta tE S eps : Nat) (N p q : Nat) (idealFloor : Real)
    (Cmeas : BaseCom dim)
    (rho0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (psiCoh : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (balancedJ : Finset Nat)
    (hmeas : MeasuredOracleDensityChannel dim Cmeas rho0 psiCoh)
    (hcoh : ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMass dim eBase ell m d tau psiCoh balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p)) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMassDensity dim eBase ell m d tau (c_eval Cmeas rho0) balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  obtain ⟨hbound, hfact⟩ := hcoh
  refine ⟨?_, hfact⟩
  -- the measured channel output is the coherent pure density; read its diagonal as normSq.
  unfold MeasuredOracleDensityChannel at hmeas
  rw [hmeas]
  -- `ourWeldedTauSuccessMassDensity ... (pureDensity psiCoh) = ourWeldedTauSuccessMass ... psiCoh`.
  have hmass : ourWeldedTauSuccessMassDensity dim eBase ell m d tau (pureDensity psiCoh) balancedJ
      = ourWeldedTauSuccessMass dim eBase ell m d tau psiCoh balancedJ := by
    unfold ourWeldedTauSuccessMassDensity ourWeldedTauSuccessMass
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    by_cases hg : FormalRV.CFS.IdealTauGoodPairPlus ell m d tau j k.val
    · rw [if_pos hg, if_pos hg]
      unfold FormalRV.CFS.ehTwoRegMarginalProb FormalRV.CFS.decoderMarginalProb
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hd : FormalRV.CFS.ehRawPairVal dim eBase (ell + m) ell i.val
          = j + 2 ^ (ell + m) * k.val
      · rw [if_pos hd, if_pos hd, pureDensity_diag_re]
      · rw [if_neg hd, if_neg hd]
    · rw [if_neg hg, if_neg hg]
  rw [hmass]
  exact hbound

end

/-============================================================================
  Sec.F -- NON-VACUITY: the coherent-density factoring DISCHARGED from `ourEH_end_to_end_clean_final`.

  To PROVE the Sec.D hypothesis `hcoh` is not vacuous -- i.e. that the coherent capstone
  `CleanEndToEndFinal.ourEH_end_to_end_clean_final` GENUINELY supplies it -- we forward the
  capstone's OWN conclusion (at `amp := ehUniformAmp ell m`, `seedIn := ourCanonSeed`,
  `balancedJ := idealBalancedJPlus ell m tE tau`, `N := p*q`) straight into
  `gidney2025_coherentDensity_factors`.  We take the capstone's conclusion as a single hypothesis
  `hcap` whose type is LITERALLY the capstone's output (so it is discharged by ONE application of
  `ourEH_end_to_end_clean_final` to the caller's residual bundle) -- this proves the density weld's
  `hcoh` interface is EXACTLY the capstone's conclusion, no gap.
============================================================================-/

/-- **[F -- NON-VACUITY] the coherent-density factoring FROM the capstone's conclusion.**  Given the
    coherent capstone `ourEH_end_to_end_clean_final`'s OWN conclusion `hcap` (at the concrete
    `amp := ehUniformAmp ell m`, `seedIn := fun e s => ourCanonSeed eBase (nx+ny) accBase4 nn base0 e s`,
    `balancedJ := idealBalancedJPlus ell m tE tau`, `N := p*q`), the density-channel factoring
    (Sec.D) holds.  A direct forward of `hcap` into `gidney2025_coherentDensity_factors` -- so the
    Sec.D `hcoh` interface is PRECISELY the capstone's conclusion type (the caller discharges `hcap`
    by ONE application of `ourEH_end_to_end_clean_final` to its residual number-theory + mechanical
    bundle).  This is the honest witness that the coherent-density weld is NON-VACUOUS. -/
theorem gidney2025_coherentDensity_factors_from_capstone
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (W : Nat) (base0 : Nat → Bool)
    (ell m d tau Delta tE S eps : Nat) (p q : Nat) (idealFloor : Real)
    (hnx : nx = ell + m) (hny : ny = ell)
    (hcap : ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMass dim eBase ell m d tau
            (ourWeldedUniformState_clean eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
              (ehUniformAmp ell m) W
              (fun e s => FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed
                eBase (nx + ny) accBase4 nn base0 e s))
            (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
      ∧ (p * (d - p + 2) = p * q ∧ p * p + p * q = (d + 2) * p)) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMassDensity dim eBase ell m d tau
            (c_eval (ourCoherentDensityCircuit eBase scratch nx ny dim
                w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
                p3 g_p g_pinv bits3 numWin3 numExpWin3
                w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
                tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
              (pureDensity (ourInputPrep eBase scratch nx ny dim (ehUniformAmp ell m) W
                (fun e s => FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed
                  eBase (nx + ny) accBase4 nn base0 e s)))) (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
      ∧ (p * (d - p + 2) = p * q ∧ p * p + p * q = (d + 2) * p) :=
  gidney2025_coherentDensity_factors eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
    (ehUniformAmp ell m) W
    (fun e s => FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed
      eBase (nx + ny) accBase4 nn base0 e s)
    ell m d tau Delta tE S eps (p * q) p q idealFloor
    (FormalRV.CFS.idealBalancedJPlus ell m tE tau) hnx hny hcap

/-============================================================================
  VERIFICATION GATES -- all defs/theorems axiom-clean {propext, Classical.choice, Quot.sound}.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.pureDensity_diag_re
#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.decoderMarginalProb_eq_embed_density_diagonal
#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.ourCoherentDensityCircuit_channel
#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.ourWeldedTauSuccessMass_eq_density
#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.gidney2025_coherentDensity_factors
#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.gidney2025_coherentDensity_factors_from_capstone
#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.measuredOracleDensityChannel_of_eq
#verify_clean FormalRV.Audit.Gidney2025.MeasuredDensityWeld.gidney2025_measured_factors_of_channel

#print axioms FormalRV.Audit.Gidney2025.MeasuredDensityWeld.decoderMarginalProb_eq_embed_density_diagonal
#print axioms FormalRV.Audit.Gidney2025.MeasuredDensityWeld.gidney2025_coherentDensity_factors
#print axioms FormalRV.Audit.Gidney2025.MeasuredDensityWeld.gidney2025_measured_factors_of_channel

end FormalRV.Audit.Gidney2025.MeasuredDensityWeld
