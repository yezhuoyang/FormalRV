/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.FaithfulEndToEnd
  ═══════════════════════════════════════════════════════════
  ★★★★★ **THE FROZEN GE2021 PROGRAM FACTORS — AGAINST THE PAPER-FAITHFUL OBJECT.**

  ## Why this module exists (and why `Seam/EndToEnd.lean` is not enough)

  `Seam/EndToEnd.ge2021_program_end_to_end_of_seam` already transports the five-conjunct factoring
  end-to-end onto the frozen program — but it transports it along `ProgramSeam … P_phys`, and
  `P_phys` is built from `liftedTwoRegQFT` on a REVERSIBLE oracle.  That module's own header says it
  plainly: *"`realizes` as stated would be false"*.  A reversible-oracle coherent-QFT reference is not
  what the frozen program is, and it is not what the paper specifies.

  The paper-faithful object is **measured oracle + semi-classical IQFT**, and the repo already has its
  full end-to-end:

  > `Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL`
  > — the five conjuncts with the per-run probability `P_meas_SC`, the measure-and-feed-forward
  > `scTwoRegIQFT` control marginal.  Rests on `EHNoWrap` plus mechanical/regime/RSA side conditions —
  > exactly the paper's own assumptions, and nothing else.

  So the correct seam is against `P_meas_SC`, not `P_phys`.  This module states it and transports.

  ## What is proved here, exactly

  `ge2021_program_factors_paperFaithful_of_marginal`: given

  * `EHNoWrap S` and the mechanical GE2021 side conditions (the paper's own assumptions), and
  * ONE named program-side obligation `MarginalAgreesAtEnv … (P_meas_SC …)` — the frozen program's
    outcome distribution agrees, outcome by outcome, with the paper-faithful object's,

  the FROZEN PARAMETRIC PROGRAM's own outcome distribution satisfies all five conjuncts: the `s`-run
  separating success-mass floor, its strict positivity, the expected-shots law, Ekerå–Håstad recovery of
  the short discrete log on every separating good tuple, and deterministic RSA factor extraction.

  `lowers` is NOT an extra hypothesis — `MarginalAgreesAtEnv` is stated on `progOutcomeDist`, and
  `Seam/ProgramLowers.ge2021_program_lowers_at` already discharges lowering at every environment.

  ⚠ SCOPE, stated exactly.  The marginal identity is NOT proved here; it is the seam.  What this module
  changes is WHICH object the seam must be proved against — a paper-faithful one, so that discharging it
  is a meaningful goal rather than a false statement.  §3 makes the object swap machine-checked.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` on each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MeasuredEndToEnd
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnarySemiClassical
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Shor.ProgramAdapters.BandMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircProgramSeam (progOutcomeDist)
open FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured
  (progAt MarginalAgreesAtEnv program_inherits_of_marginal)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW widthsOf numWindows concatWidths)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical
  (P_meas_SC regA regB ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE FIVE-CONJUNCT FACTORING PREDICATE, AS A FUNCTION OF THE OUTCOME DISTRIBUTION

Naming it once means the program-side statement and the circuit-side statement are the SAME `Prop`
applied to two different distributions — which is what makes the transport an object swap and nothing
more.  Both `ehDev` and `EHFactorsWith` are transcribed verbatim from
`ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL`'s conclusion. -/

/-- The GE2021 multi-run deviation budget `dev`, verbatim from the circuit-side capstone. -/
def ehDev (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) : ℝ :=
  4 * ((↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)) * Real.sqrt (4 *
        ((∑ xx ∈ Finset.range (2 ^ prefixW (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax)),
          ∑ yy ∈ Finset.range (2 ^ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
            Complex.normSq (ehInput S.ℓ S.m xx yy))
          * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))

/-- **The five-conjunct GE2021 factoring statement, parameterized by the per-run outcome
    distribution `P`.**  (i) separating success-mass floor, (ii) strict positivity, (iii) the
    expected-shots law, (iv) Ekerå–Håstad recovery of the short discrete log, (v) RSA factor
    extraction. -/
def EHFactorsWith (S : EHWeldSetting) (wEmax wMmax cm rest s : Nat) (P_deviant : ℝ) (a b' : ℕ)
    (P : Fin (2 ^ (S.ℓ + S.m)) → ℝ) : Prop :=
  ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * ehDev S wEmax wMmax cm rest
      ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
        = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
    ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
        (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
          ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
    ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
        ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1)

/-! ## §2. ★★★★★ THE PAPER-FAITHFUL CIRCUIT-SIDE CAPSTONE, IN `EHFactorsWith` FORM

A restatement of `ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL` against the named predicate.
Proved by `exact` on that theorem, so if the transcription in §1 drifted from the real conclusion this
would fail to elaborate — the `def` cannot silently weaken the capstone. -/

/-- **★★★★ THE MEASURED + SEMI-CLASSICAL OBJECT FACTORS.**  `P_meas_SC` satisfies all five conjuncts,
    under `EHNoWrap` and the paper's mechanical side conditions.  Verbatim re-export. -/
theorem measuredSC_factors
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < numWindows (S.ℓ + S.m) wEmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
        concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows S.ℓ wEmax) k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
      ≤ expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))),
        Complex.normSq (cFlatV (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax)),
          ∑ yy ∈ Finset.range (2 ^ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
            Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s)
              / ((s : ℝ) * (4 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1))
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))) :
    EHFactorsWith S wEmax wMmax cm rest s P_deviant a b'
      (P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB) :=
  ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL S wEmax wMmax cm rest restDim
    w numWin ginv y_inv_inv s P_deviant params hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget
    hle hfit0 hfitAll hfitT hcmpos hN hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass hnw hs
    hregime hcm a b' hab hd hNfac hassoc

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.measuredSC_factors

/-! ## §3. ★★★★★ THE FROZEN PROGRAM FACTORS

`program_inherits_of_marginal` transports §2 onto `progOutcomeDist` along the seam.  `lowers` is
already discharged inside that transport by `Seam/ProgramLowers.ge2021_program_lowers_at`; the seam
owes only the marginal identity. -/

/-- **★★★★★ THE FROZEN GE2021 PROGRAM'S OWN OUTCOME DISTRIBUTION FACTORS `N`.**

At any variable environment `V`, array environment `aenv`, fuel, ambient dimension and input density
`rho`, IF the program's outcome distribution agrees outcome-by-outcome with the PAPER-FAITHFUL
measured-oracle + semi-classical-IQFT object's (`hmarg`), THEN the program satisfies all five
conjuncts of the GE2021 factoring end-to-end.

Assumption ledger, complete:
* `EHNoWrap S` — the paper's own analytic assumption;
* the mechanical GE2021 side conditions and the RSA regime, as in the circuit-side capstone;
* `hmarg` — the seam.

Nothing else.  In particular NO `lowers` hypothesis, NO `P_phys`, NO coherent-QFT reference, and no
reversible-oracle object anywhere in the statement. -/
theorem ge2021_program_factors_paperFaithful_of_marginal
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < numWindows (S.ℓ + S.m) wEmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
        concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows S.ℓ wEmax) k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
      ≤ expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))),
        Complex.normSq (cFlatV (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax)),
          ∑ yy ∈ Finset.range (2 ^ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
            Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s)
              / ((s : ℝ) * (4 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1))
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    -- the PROGRAM side — one obligation, against the PAPER-FAITHFUL object:
    (V : VarEnv) (aenv : ArrEnv) (fuel dim : Nat) (rho : DensityMat dim)
    (hmarg : MarginalAgreesAtEnv V aenv fuel dim (S.ℓ + S.m) rho
      (P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB)) :
    EHFactorsWith S wEmax wMmax cm rest s P_deviant a b'
      (progOutcomeDist (progAt V aenv fuel) V aenv dim (S.ℓ + S.m) rho) :=
  program_inherits_of_marginal V aenv fuel dim (S.ℓ + S.m) rho
    (P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB) hmarg
    (EHFactorsWith S wEmax wMmax cm rest s P_deviant a b')
    (measuredSC_factors S wEmax wMmax cm rest restDim w numWin ginv y_inv_inv s P_deviant params
      hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT hcmpos hN
      hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass hnw hs hregime hcm a b' hab hd hNfac hassoc)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.ge2021_program_factors_paperFaithful_of_marginal

/-! ## §4. THE TRANSPORT IS AN OBJECT SWAP AND NOTHING ELSE

A seam earns its name only if it changes the object and leaves the statement alone.  §4 makes that
machine-checked: the program-side and circuit-side conclusions are the SAME `Prop` at two
distributions, and under the seam those distributions are literally equal. -/

/-- **★★★ NON-WEAKENING.**  Program side and circuit side are `EHFactorsWith` at two distributions;
    under the seam they are the same function, so no conjunct is weakened in transport. -/
theorem transport_is_object_swap_only
    (S : EHWeldSetting) (wEmax wMmax cm rest s : Nat) (P_deviant : ℝ) (a b' : ℕ)
    (V : VarEnv) (aenv : ArrEnv) (fuel dim : Nat) (rho : DensityMat dim)
    (Pref : Fin (2 ^ (S.ℓ + S.m)) → ℝ)
    (hmarg : MarginalAgreesAtEnv V aenv fuel dim (S.ℓ + S.m) rho Pref) :
    progOutcomeDist (progAt V aenv fuel) V aenv dim (S.ℓ + S.m) rho = Pref
      ∧ (EHFactorsWith S wEmax wMmax cm rest s P_deviant a b'
            (progOutcomeDist (progAt V aenv fuel) V aenv dim (S.ℓ + S.m) rho)
          ↔ EHFactorsWith S wEmax wMmax cm rest s P_deviant a b' Pref) := by
  have h : progOutcomeDist (progAt V aenv fuel) V aenv dim (S.ℓ + S.m) rho = Pref := funext hmarg
  exact ⟨h, by rw [h]⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.transport_is_object_swap_only

/-! ## §5. ANTI-VACUITY

`#verify_clean` cannot see an empty implication.  §5a: the seam's shape is satisfiable (so §3 is not
vacuous).  §5b: it is not free (so the seam asserts something). -/

/-- ⚠★★★ **THE SEAM IS SATISFIABLE** — a program whose outcome distribution IS the reference satisfies
    `MarginalAgreesAtEnv` reflexively.  So §3 is not an empty implication.

    ⚠ Shape only: this is NOT a claim that the frozen program agrees with the measured-SC object. -/
theorem marginal_seam_is_satisfiable (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) :
    MarginalAgreesAtEnv V aenv fuel dim kctrl rho
      (progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho) :=
  fun _ => rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.marginal_seam_is_satisfiable

/-- ⚠★★★ **AND IT IS NOT FREE.**  Two outcome distributions need not agree, so `MarginalAgreesAtEnv`
    is a real demand rather than a tautology discharged by its own shape. -/
theorem marginal_seam_is_not_free : ¬ (∀ (P Q : Fin 2 → ℝ), ∀ x, P x = Q x) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) 0
  norm_num at this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.marginal_seam_is_not_free

/-! ## §6. ⚠★★★★★ THE SEAM NEEDS AN OUTCOME RELABELLING — MEASURED, NOT GUESSED

`MarginalAgreesAtEnv` as stated in §3 is **FALSE**, and the reason is now known exactly.

`.recycle_design/validate_program_read_vs_sciqft.py` simulates both reads on `QFT|y⟩` (whose exact
inverse QFT is `|y⟩`) at `n = 2, 3, 4`, using the repo's own conventions (`pad_u` ⇒ wire 0 is the MSB;
`ladderAngleAt base k jc = -(π / 2^(jc-(base+k)))`):

```
  PROGRAM   recovers y :  direct=False   bit-reversed=True
  REFERENCE recovers y :  direct=True    bit-reversed=False
  determinism: worst branch prob  program 1.000e+00   reference 1.000e+00
```

So BOTH reads are exact inverse QFTs — every branch probability is `1`, at every `y`, at every width
tested — and they differ ONLY by a **bit-reversal of the outcome label**.  (The reference `scIQFTAt`
carries a coherent `bit_reversal_swaps w` prefix; the frozen program has no bit reversal anywhere in
`FormalRV/Shor/Program/`, and instead reads ascending.  The two conventions cancel differently.)

The negative control discriminates: the RETIRED angle `-(π/2^(d+1))` gives worst branch probability
`0.691342`, so determinism is a real signal and not an artefact of the harness.

⇒ The correct seam is agreement **up to a permutation of the outcome label**.  §6a states that, §6b
transports the capstone along it, §6c instantiates at the bit-reversal permutation, and §6d checks that
nothing is lost relative to §3.

⚠⚠⚠ **BUT THAT IS ONLY THE SINGLE-BLOCK STORY, AND IT IS NOT ENOUGH.  READ THIS.**

The run quoted above uses ONE window.  GE2021's control register is TWO registers, and
`scTwoRegIQFT a b t = scIQFTAt … 0 a ⨾ scIQFTAt … a b` (`SemiClassicalTwoRegIQFT.lean:674-675`), whose
ladders range over `List.range' (base+k+1) (w-(k+1))` (`:99`) and therefore **never leave their own
block** — it is `IQFT_a ⊗ IQFT_b`, matching `liftedTwoRegQFT`.

The frozen program's correction loop starts at ZERO:
`forRange "t" n0 (add (mul (v "m") (v "wExp")) (v "i"))` (`GE2021Paper.lean:480`) — every earlier
GLOBAL outcome, INCLUDING earlier blocks.  On a product input those cross-block phases are spurious.
`.recycle_design/validate_program_read_two_block.py`:

```
  a=2,b=2   reference 16/16 worstP 1.000000 | FROZEN 10/16 worstP 0.500000 | repaired 16/16 worstP 1.000000
  a=2,b=3   reference 32/32 worstP 1.000000 | FROZEN 16/32 worstP 0.500000 | repaired 32/32 worstP 1.000000
  a=3,b=2   reference 32/32 worstP 1.000000 | FROZEN 18/32 worstP 0.500000 | repaired 32/32 worstP 1.000000
```

Worst branch probability `0.5` means the read WAS **NON-DETERMINISTIC**, so this was a genuine defect
and NOT a relabelling — no `σ` whatsoever could have repaired it.

✅ **THE REPAIR LANDED 2026-07-31 AND IS KERNEL-CONFIRMED.**  `gExpWindowRead`'s `t` loop now starts at
the current BLOCK's base `(m·wExp / nA)·nA`, not at `0`.  Pinned by
`Fold/ModExp.expRead_t_loop_starts_at_the_block_base` (`rfl` on the SHIPPED body) and by the read-stage
`#guard` asserting record counts `2 / 4 / 2` — which require the count to DROP at the block boundary and
fail if anyone reverts the bound.

⇒ `MarginalAgreesUpToPerm` is therefore **no longer refuted** at the shipped program.  It is OPEN, which
is a different thing.

⚠ THAT DIFFERENCE IS LOAD-BEARING, AND THIS BLOCK PROVED IT THE HARD WAY: an adversarial reviewer read
an earlier draft of this paragraph — which still narrated the pre-repair state — and concluded that the
whole oracle obligation was *unprovable pending a program repair that had in fact already landed*.  The
term was correct; the prose was stale; the reviewer read the prose.  Docstrings that narrate a defect
must be updated in the SAME increment that fixes it. -/

/-- Bit reversal as a map on outcome labels, from the repo's `bitReverseVal`. -/
def bitRevFin (k : Nat) (x : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨FormalRV.Framework.bitReverseVal k x.val, FormalRV.Framework.bitReverseVal_lt k x.val⟩

/-- **Bit reversal is an involution, hence a genuine RELABELLING** — it permutes outcomes, it does not
    merge them.  Without this, "up to relabelling" could hide a collapsing map that makes §6b vacuous. -/
theorem bitRevFin_involutive (k : Nat) (x : Fin (2 ^ k)) : bitRevFin k (bitRevFin k x) = x :=
  Fin.ext (FormalRV.Framework.bitReverseVal_involutive k x.val x.isLt)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.bitRevFin_involutive

/-- **And therefore injective.**  `bitRevFin` is a permutation of the outcome labels. -/
theorem bitRevFin_injective (k : Nat) : Function.Injective (bitRevFin k) :=
  Function.LeftInverse.injective (bitRevFin_involutive k)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.bitRevFin_injective

/-- **§6a — THE CORRECTED SEAM.**  The program's outcome distribution agrees with the reference AFTER
    relabelling outcomes by `σ`.  At `σ = id` this is exactly `MarginalAgreesAtEnv` (§6d). -/
def MarginalAgreesUpToPerm (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (σ : Fin (2 ^ kctrl) → Fin (2 ^ kctrl))
    (Pref : Fin (2 ^ kctrl) → ℝ) : Prop :=
  ∀ x : Fin (2 ^ kctrl),
    progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho (σ x) = Pref x

/-- **★★★★★ §6b — THE FROZEN PROGRAM FACTORS, UP TO AN OUTCOME RELABELLING.**

Identical to §3 except that the seam is agreement after relabelling by `σ`, and the conclusion is about
the RELABELLED distribution `fun x => progOutcomeDist … (σ x)` — which is precisely what the classical
post-processing consumes, since it reads the recorded outcome bits in the paper's order.

⇒ This is the statement §3 should have been.  §3 is the `σ = id` case and remains available. -/
theorem ge2021_program_factors_paperFaithful_upToPerm
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < numWindows (S.ℓ + S.m) wEmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
        concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows S.ℓ wEmax) k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
      ≤ expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))),
        Complex.normSq (cFlatV (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax)),
          ∑ yy ∈ Finset.range (2 ^ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
            Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s)
              / ((s : ℝ) * (4 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1))
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    (V : VarEnv) (aenv : ArrEnv) (fuel dim : Nat) (rho : DensityMat dim)
    (σ : Fin (2 ^ (S.ℓ + S.m)) → Fin (2 ^ (S.ℓ + S.m)))
    (hmarg : MarginalAgreesUpToPerm V aenv fuel dim (S.ℓ + S.m) rho σ
      (P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB)) :
    EHFactorsWith S wEmax wMmax cm rest s P_deviant a b'
      (fun x => progOutcomeDist (progAt V aenv fuel) V aenv dim (S.ℓ + S.m) rho (σ x)) := by
  have h : (fun x => progOutcomeDist (progAt V aenv fuel) V aenv dim (S.ℓ + S.m) rho (σ x))
      = P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB := funext hmarg
  rw [h]
  exact measuredSC_factors S wEmax wMmax cm rest restDim w numWin ginv y_inv_inv s P_deviant params
    hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT hcmpos hN
    hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass hnw hs hregime hcm a b' hab hd hNfac hassoc

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.ge2021_program_factors_paperFaithful_upToPerm

/-- **§6d — NOTHING IS LOST.**  `MarginalAgreesAtEnv` is the `σ = id` case of §6a, so §6b subsumes §3
    and the redirect orphans nothing. -/
theorem marginalAgreesAtEnv_is_the_identity_case (V : VarEnv) (aenv : ArrEnv)
    (fuel dim kctrl : Nat) (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ) :
    MarginalAgreesAtEnv V aenv fuel dim kctrl rho Pref
      ↔ MarginalAgreesUpToPerm V aenv fuel dim kctrl rho id Pref :=
  Iff.rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.marginalAgreesAtEnv_is_the_identity_case

/-- ⚠★★★★ **AND THE RELABELLING IS LOAD-BEARING** — `σ` genuinely changes the demand.  Exhibited on
    `Fin 2` with the swap: a distribution can agree with a reference after relabelling and disagree
    before it.  So §6b is not §3 with decoration, and the numerics' `σ = bitRevFin` is not optional. -/
theorem the_relabelling_is_load_bearing :
    ∃ (P Q : Fin 2 → ℝ) (σ : Fin 2 → Fin 2),
      (∀ x, P (σ x) = Q x) ∧ ¬ (∀ x, P x = Q x) := by
  refine ⟨![0, 1], ![1, 0], ![1, 0], ?_, ?_⟩
  · intro x; fin_cases x <;> norm_num
  · intro h; have := h 0; norm_num at this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.the_relabelling_is_load_bearing

/-! ### §6f. ⚠★★★★★★ THE RELABELLING MUST BE PINNED, NOT MERELY "LOAD-BEARING"

`bitRevFin_involutive`'s docstring (`:362`) already says a collapsing map "could hide a collapsing map
that makes §6b vacuous", and `bitRevFin_injective` (`:370`) proves the NAMED map is not one.  But §6b
takes `σ` as a free parameter and never asks for injectivity, so the proved fact guards nothing at the
use site — a register, not a gate.  §6f closes that at the DEFINITION level rather than by adding an
unused hypothesis to §6b (whose proof genuinely does not need injectivity). -/

/-- ⚠★★★★★★ **WITHOUT INJECTIVITY, "AGREES UP TO RELABELLING" DOES NOT EVEN PRESERVE TOTAL MASS.**

Witness: `σ` collapses both outcomes onto `0`, `P = (1,0)`, `Q = (1,1)`.  Then `P (σ x) = Q x` for
every `x`, yet `∑ P = 1` and `∑ Q = 2` — so `Q` is not a relabelling of `P` in any sense, and the
predicate has been satisfied by a map that merges outcomes.

⇒ `MarginalAgreesUpToPerm` at an unconstrained `σ` is not a statement that the program reproduces the
reference.  Compare `the_relabelling_is_load_bearing`, which shows `σ` CHANGES the demand; this shows
it can also EMPTY it. -/
theorem a_collapsing_relabelling_breaks_the_mass :
    ∃ (P Q : Fin 2 → ℝ) (σ : Fin 2 → Fin 2),
      (∀ x, P (σ x) = Q x)
      ∧ ¬ Function.Injective σ
      ∧ (∑ x, P x) ≠ (∑ x, Q x) := by
  refine ⟨![1, 0], ![1, 1], ![0, 0], ?_, ?_, ?_⟩
  · intro x; fin_cases x <;> norm_num
  · intro hinj
    have : (0 : Fin 2) = 1 := hinj (by norm_num)
    exact absurd this (by norm_num)
  · norm_num [Fin.sum_univ_two]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.a_collapsing_relabelling_breaks_the_mass

/-- **★★★★★★ THE SEAM AT THE NAMED RELABELLING — `σ` is a `def`, not a parameter.**

The numerics use bit reversal; this names that choice, so a consumer of the paper-faithful seam
cannot supply a collapsing map.  §6b remains available as the general (correctly-parametric) lemma,
but the obligation the capstone should quote is THIS one. -/
def MarginalAgreesAtBitRev (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ) : Prop :=
  MarginalAgreesUpToPerm V aenv fuel dim kctrl rho (bitRevFin kctrl) Pref

/-- **★★★★★ THE PINNED SEAM IS A GENUINE RELABELLING** — it feeds §6b, and the map it feeds it is
provably bijective, so `a_collapsing_relabelling_breaks_the_mass` cannot apply to it.

⇒ This is the gate the injectivity proof was missing: to use the pinned seam you get bijectivity for
free, and to use §6b directly you must now explain why your `σ` is not a collapse. -/
theorem marginalAgreesAtBitRev_is_a_bijective_relabelling (V : VarEnv) (aenv : ArrEnv)
    (fuel dim kctrl : Nat) (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ)
    (h : MarginalAgreesAtBitRev V aenv fuel dim kctrl rho Pref) :
    MarginalAgreesUpToPerm V aenv fuel dim kctrl rho (bitRevFin kctrl) Pref
    ∧ Function.Bijective (bitRevFin kctrl) :=
  ⟨h, Function.Involutive.bijective (bitRevFin_involutive kctrl)⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.marginalAgreesAtBitRev_is_a_bijective_relabelling

/-- ★★★ **AND THE PINNED SEAM PRESERVES TOTAL MASS** — the failure mode
`a_collapsing_relabelling_breaks_the_mass` exhibits is impossible at `bitRevFin`. -/
theorem marginalAgreesAtBitRev_preserves_mass (V : VarEnv) (aenv : ArrEnv)
    (fuel dim kctrl : Nat) (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ)
    (h : MarginalAgreesAtBitRev V aenv fuel dim kctrl rho Pref) :
    (∑ x, progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho x) = ∑ x, Pref x := by
  classical
  have hb : Function.Bijective (bitRevFin kctrl) :=
    Function.Involutive.bijective (bitRevFin_involutive kctrl)
  have := Fintype.sum_bijective (bitRevFin kctrl) hb _
    (fun x => progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho x)
    (fun x => rfl)
  rw [← this]
  exact Finset.sum_congr rfl (fun x _ => h x)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.marginalAgreesAtBitRev_preserves_mass

/-! ## §7. ⚠★★★★★ THE SEAM WAS READING THE WRONG REGISTER — CORRECTED HERE

`progOutcomeDist` (`CircProgramSeam.lean:60-63`) is `partialMeasDensity (2^kctrl) x.val …`, and
`partialMeasDensity` places the outcome in the HIGH-ORDER index bits while `pad_u` makes wire 0 the
MSB.  So it reads wires `[0, kctrl)`.  At `fullEnvG` that band is `pBase = 0` — the **coset/product
register**.  The frozen program's exponent outcome records are at `recBase = 500`.

⇒ §3 and §6 have been comparing the PRODUCT register against an exponent-outcome probability.  This is
independent of the cross-block read defect and is not fixed by repairing it.  It is the third instance
of the same wire-band bug found on 2026-07-31 (the other two are `recycledGoodMassOf` and
`RecycledBandDefect.recordFibreIndex`).

§7 restates the seam over `BandMarginal.partialMeasDensityAt`, which reads an ARBITRARY wire band
`[lo, lo+k)`.

⚠ NOTE WHAT §7 DOES NOT DO: `lo` is UNIVERSALLY QUANTIFIED in `ge2021_program_factors_on_record_band`.
Nothing in this file forces `lo = recBase`.  The theorem is therefore more general, but it does NOT by
itself repair the defect — a caller who instantiates at `lo = 0` reproduces exactly the wrong-register
bug §7 was written for.  Pinning `lo` to the frozen program's `recBase` is a separate obligation and
it is NOT discharged here.  The capstone transports unchanged: the
factoring conjuncts never cared which band the distribution came from, only that it IS the program's
outcome distribution. -/

/-- **The frozen program's outcome distribution, read off the RECORD BAND `[lo, lo+k)`.**
    `progOutcomeDist` is the (wrong, for this program) `lo = 0` case. -/
def progRecordDist (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) : Fin (2 ^ k) → ℝ :=
  fun x => FormalRV.Shor.ProgramAdapters.BandMarginal.partialMeasDensityAt D lo k hfit x
    (BaseCom.c_eval (((progAt V aenv fuel).toBaseCom aenv D V 0).getD Com.cskip) rho)

/-- **§7a — THE CORRECTED SEAM.**  Agreement between the program's RECORD-band outcome distribution
    and the paper-faithful reference, up to the outcome relabelling `σ` of §6. -/
def RecordMarginalAgrees (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (σ : Fin (2 ^ k) → Fin (2 ^ k)) (Pref : Fin (2 ^ k) → ℝ) : Prop :=
  ∀ x : Fin (2 ^ k), progRecordDist V aenv fuel D lo k hfit rho (σ x) = Pref x

/-- **★★★★★ §7b — THE FROZEN PROGRAM FACTORS, READ OFF THE RECORD BAND.**

Same five conjuncts, same assumption ledger (`EHNoWrap` + the paper's mechanical side conditions),
but the seam now compares the register the program actually writes its exponent outcomes to.

⇒ This is the statement §3 and §6 should have been.  Both remain available and are the `lo = 0`
instance of the band. -/
theorem ge2021_program_factors_on_record_band
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < numWindows (S.ℓ + S.m) wEmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
        concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows S.ℓ wEmax) k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
      ≤ expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))),
        Complex.normSq (cFlatV (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax)),
          ∑ yy ∈ Finset.range (2 ^ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
            Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s)
              / ((s : ℝ) * (4 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1))
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    -- the PROGRAM side, on the RECORD BAND:
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo : Nat) (hfit : lo + (S.ℓ + S.m) ≤ D)
    (rho : DensityMat D)
    (σ : Fin (2 ^ (S.ℓ + S.m)) → Fin (2 ^ (S.ℓ + S.m)))
    (hmarg : RecordMarginalAgrees V aenv fuel D lo (S.ℓ + S.m) hfit rho σ
      (P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB)) :
    EHFactorsWith S wEmax wMmax cm rest s P_deviant a b'
      (fun x => progRecordDist V aenv fuel D lo (S.ℓ + S.m) hfit rho (σ x)) := by
  have h : (fun x => progRecordDist V aenv fuel D lo (S.ℓ + S.m) hfit rho (σ x))
      = P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB := funext hmarg
  rw [h]
  exact measuredSC_factors S wEmax wMmax cm rest restDim w numWin ginv y_inv_inv s P_deviant params
    hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT hcmpos hN
    hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass hnw hs hregime hcm a b' hab hd hNfac hassoc

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.ge2021_program_factors_on_record_band

/-- ⚠★★★★ **THE BAND IS LOAD-BEARING IN THE SEAM TOO.**  `BandMarginal.band_offset_changes_the_index`
    shows two bands of equal width select different flat indices, so `RecordMarginalAgrees` at
    `lo = recBase` is a genuinely different demand from `MarginalAgreesUpToPerm` (which is `lo = 0`).
    Re-exported here so the seam's own file records why §7 is not §6 renamed. -/
theorem seam_band_is_load_bearing :
    (FormalRV.Shor.ProgramAdapters.BandMarginal.bandIndex 2 0 1 (by norm_num)
        ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩).val
      ≠ (FormalRV.Shor.ProgramAdapters.BandMarginal.bandIndex 2 1 1 (by norm_num)
        ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩).val := by
  have h := FormalRV.Shor.ProgramAdapters.BandMarginal.band_offset_changes_the_index
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.seam_band_is_load_bearing

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful
