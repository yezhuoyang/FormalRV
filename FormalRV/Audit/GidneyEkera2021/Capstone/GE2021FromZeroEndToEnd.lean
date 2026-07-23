/-
  FormalRV.Audit.GidneyEkera2021.GE2021FromZeroEndToEnd
  ════════════════════════════════════════════════════════════════════════════
  THE SINGLE END-TO-END GIDNEY–EKERÅ (arXiv:1905.09749) CORRECTNESS THEOREM, on the LITERAL
  from-|0…0⟩ synthetic circuit — conjoining, in ONE statement:

    (i)   s-RUN SEPARATING QUANTUM SUCCESS MASS  `(1/2)(1/8)^s − s·dev ≤ ∑_{sep good J} ∏_i P(J i)`
          (a positive constant floor, `dev` the tracked deviation) — on the LITERAL physical circuit
          `P := P_phys`;
    (ii)  the mass is STRICTLY POSITIVE  `0 < ∑_{sep good J} ∏_i P(J i)`;
    (iii) the EXPECTED-SHOTS LAW  `E(shots) = (s+1)/((1 − P_deviant)·0.99)` (Gidney–Ekerå main.tex:1124);
    (iv)  CLASSICAL EH RECOVERY  `ehMultiRecover … = S.d` on every separating good tuple (the REAL
          lattice post-processing, no idealized `fun _ => d`), hence the DETERMINISTIC RSA factor
          extraction `d = a+b ⟹ N = (2a+1)(2b+1)`.

  ──────────────────────────────────────────────────────────────────────────────
  WHAT `P` IS (the LITERAL from-|0…0⟩ synthetic circuit — NOT a proxy).  `P := P_phys` is the Born
  probability of the LITERAL physical circuit
      `uc_eval ( QFT ; bit-reversal ; coset band-swap/colReindex ; lifted oracle
                 ; ehTwoBaseAtMulInitGateWithScratch ) · basis0 fullDim`,
  i.e. the initialization GATE from |0…0⟩ WITH its `2·(cm+rest)` prep scratch, followed by the whole
  `map_qubits`-lifted pipeline (oracle, bit-reversal, two-register QFT), measured on the control
  register at the canonical joint control `pairIdx x`.  Identical object to the packaged from-|0…0⟩
  success headline `EHPackagedCapstone.ge2021_from_zero_success_packaged` (same init gate, same lifted
  oracle, same cosetBandSwap/permState/colReindex, same flatControlBitReverse, same liftedTwoRegQFT,
  same `basis0`), here at the concrete windowing schedule `wX = widthsOf (ℓ+m) wEmax`,
  `wY = widthsOf ℓ wEmax`.

  ──────────────────────────────────────────────────────────────────────────────
  ★ HOW THIS IS ASSEMBLED (honest — no re-proof, no false weld).

  The multi-run quantum mass floor (i)+(ii) and the classical recovery/factoring (iv) are ALREADY
  proven ON THIS LITERAL PHYSICAL CIRCUIT by
      `EHResourceRealCircuitPhys.ge2021_realCircuit_multiRun_separating_end_to_end_phys`
  (whose `P := P_phys` is exactly the object above; its `hdevL1`/`hdev`/Born facts are discharged
  internally, welded to `Preg` by `P_phys_eq_Preg`).  This file ADDS the expected-shots law (iii) —
  which is CIRCUIT-AGNOSTIC and PARAMETRIC in `P_deviant : ℝ`
  (`EHExpectedShots.expectedShots_law`, the genuine negative-binomial mean derived from the geometric
  tail sum) — and conjoins all five conclusions into one statement.  No marginal identity is forged
  between separate circuit families: the quantum content is literally `P_phys`, and E(shots) is a
  parametric fact appended, exactly as the Gidney2025 headline
  `EHWeldedExpectedShotsEndToEnd.ge2021_ekeraHastad_expectedShots_endToEnd` conjoins it.

  ──────────────────────────────────────────────────────────────────────────────
  ★★ EXACT RESIDUAL HYPOTHESES (nothing hidden; each labeled paper-assumption / mechanical).

  PAPER'S OWN ASSUMPTIONS:
    • `hnw : EHNoWrap S`  — Assumption 1 (order-size / no-wrap `2^(ℓ+m)+2^ℓ·d ≤ S.r`, a lower bound on
      the multiplicative order, satisfiable at GE2021's `ℓ = m − 20`).  The sole ANALYTIC gap.
    • `hregime : S.m + 2*s + 2 ≤ s*S.ℓ`  — the register regime powering the separating fraction
      (GE2021 `1030 ≤ 2008`); a satisfiable arithmetic side-condition, discharged UNCONDITIONALLY where
      it is used.
    • `hcm`  — the coset-pad √-threshold making the deviation `dev` small enough that the mass floor is
      positive.  Satisfiable at GE2021-scale constants (`hcm_satisfiable_witness`, ~+7 bits over ≈43.6).
    • RSA factor structure `hab, hd, hNfac`  — `b' ≤ a`, `d = a+b'`, `N = (2a+1)(2b'+1)` (the
      short-DL / balanced-prime factoring inputs of the paper's post-processing).

  ABSTRACT PARAMETER (paper-faithful, M3-scoped):
    • `P_deviant : ℝ`  — the E(shots) law's per-shot deviation.  Carried ABSTRACT, exactly as
      `EHExpectedShots.expectedShots_law` and the Gidney2025 headline carry it; wiring `P_deviant` to
      the circuit's tracked `dev` couples to the shared main line and is deliberately out of scope
      (M3), NOT a hidden gap.  (i)+(ii)+(iv) DO NOT reference `P_deviant`; (iii) is the parametric law.

  MECHANICAL (schedule / positivity / windowing / inverses — none an analytic gap):
    • `hwEmax, hwMmax, hwEM, hcmpos, hb1, hnw0, hnX, hN, hw` (positivity);
    • `hgg, hyi` (the two modular inverses `S.g·ginv ≡ 1`, `S.y_inv·y_inv_inv ≡ 1`);
    • `hwC, hbudget, hle, hfit0, hfitAll, hfitT, hbudget2, hdim, hstc, ht, hbits, hN2, hmass`
      (register-fit / coset-register sizing / footprint / windowing-schedule consistency);
    • `hwX, hwY, hnXeq, hnYeq, hA, hB` (the concrete GE2021 windowing schedule
      `wX = widthsOf (ℓ+m) wEmax`, `wY = widthsOf ℓ wEmax`, `prefixW … = ℓ+m`, `ℓ`).

  Kernel-clean: no `sorry`, no `admit`, no `native_decide`; axioms ⊆ {propext, Classical.choice,
  Quot.sound}.  Pure term-mode ASSEMBLY — nothing re-proved.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitPhys
import FormalRV.Shor.EkeraHastad.EHExpectedShots
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.GE2021FromZeroEndToEnd

open FormalRV.Framework (uc_eval BaseUCom)
open FormalRV.SQIRPort (prob_partial_meas basis_vector map_qubits)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys (P_phys)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys
  (ge2021_realCircuit_multiRun_separating_end_to_end_phys)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull expectedShots_law)

/-- **★★★ THE SINGLE GE2021 FROM-|0…0⟩ END-TO-END CORRECTNESS THEOREM.**

    On the LITERAL physical from-|0…0⟩ synthetic circuit `P := P_phys` (init GATE with `2·(cm+rest)`
    prep scratch ; lifted oracle ; bit-reversal ; coset band-swap/colReindex ; two-register QFT ·
    `basis0 fullDim`, measured at the canonical joint control), the following FIVE facts hold jointly:

      (i)   the `s`-run separating QUANTUM success mass is `≥ (1/2)(1/8)^s − s·dev` (a positive constant
            floor; `dev` the tracked EH deviation);
      (ii)  that mass is STRICTLY POSITIVE;
      (iii) the EXPECTED-SHOTS LAW `E(shots) = (s+1)/((1 − P_deviant)·0.99)` (main.tex:1124), parametric
            in `P_deviant`;
      (iv)  on EVERY separating good tuple the REAL classical EH lattice recovery `ehMultiRecover`
            returns the true short DL `S.d`, and the DETERMINISTIC RSA factor extraction yields the
            factors of `N = (2a+1)(2b'+1)`.

    Residual hypotheses (see the module header for the full labeled list): `EHNoWrap S` (Assumption 1,
    the sole analytic gap), the register regime `hregime`, the coset-pad √-threshold `hcm`, the RSA
    factor structure, an abstract `P_deviant : ℝ` for the E(shots) law (M3-scoped, paper-faithful), and
    the mechanical windowing-schedule / positivity / inverse side-conditions.  Pure assembly of
    `ge2021_realCircuit_multiRun_separating_end_to_end_phys` (i,ii,iv — on the literal circuit) and
    `expectedShots_law` (iii — parametric); nothing re-proved, no false weld. -/
theorem ge2021_from_zero_end_to_end
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hN S.h_N hbudget2 hstc hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    -- (i) s-run separating quantum success mass floor (a positive constant), on the LITERAL circuit:
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    -- (ii) the mass is strictly positive:
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    -- (iii) the expected-shots law (Gidney–Ekerå main.tex:1124), parametric in P_deviant:
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
    -- (iv) real classical EH recovery of the short DL on every separating good tuple:
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
    -- (iv, cont.) the deterministic RSA factor extraction:
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  -- The quantum multi-run + recovery + factoring conjuncts, ON THE LITERAL PHYSICAL from-|0…0⟩ circuit.
  have hphys := ge2021_realCircuit_multiRun_separating_end_to_end_phys S wEmax wMmax cm rest restDim
    wY wX nX nY w numWin ginv y_inv_inv s hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle
    hfit0 hfitAll hfitT hwX hwY hnXeq hnYeq hcmpos hN hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass
    hnw hs hregime hcm a b' hab hd hNfac
  obtain ⟨hmassFloor, hmassPos, hrecover, hfactors⟩ := hphys
  -- (iii): the parametric expected-shots law, appended.
  exact ⟨hmassFloor, hmassPos, expectedShots_law s P_deviant, hrecover, hfactors⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.GE2021FromZeroEndToEnd.ge2021_from_zero_end_to_end

end FormalRV.Audit.GidneyEkera2021.GE2021FromZeroEndToEnd
