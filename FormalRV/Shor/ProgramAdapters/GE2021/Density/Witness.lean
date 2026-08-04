/-
  FormalRV.Shor.ProgramAdapters.GE2021.Density.Witness
  ────────────────────────────────────────────────────
  COMPOSITION tier.  The FALSIFICATION TEST for `Contract/Instances/BaseComIR.lean`, plus that
  module's axiom gates.

  ## What is being tested, and why a test rather than a theorem

  `BaseComIR` claims that the Contract layer's `Interp` shape — `run : C → S → S` — already fits a
  density SUPEROPERATOR with no coercion, and therefore that the repo's existing measured-channel
  theorems are *instances* of the generic obligations rather than analogues of them.  That claim is
  cheap to assert and easy to get wrong: an `Interp` shaped even slightly off would still compile,
  and every certificate built on top of it would then be a parallel vocabulary that merely looks
  like the Contract one.

  The test is the one the plan specifies: take three EXISTING, independently proved theorems, of
  three different shapes, and restate each as a Contract obligation whose proof term is
  `fun c hc => <the existing theorem>` — nothing else.  If any needed a bridge, a rewrite or a
  coercion, the `Interp` would be shaped wrong.  None does.

  | existing theorem | shape | restated as |
  |---|---|---|
  | `measuredUnaryPipeline_channel` | channel EQUALITY `c_eval C ρ₀ = pureDensity φ` | `ChannelCorrect` (= `FunctionalCorrect`) |
  | `good_outcome_density_transport` | success LOWER BOUND on a Born mass | `DensityInvariant` (= `PreservesInvariant`) |
  | `recordMeas_ctrl_reset` | ancilla RESET `proj q d false * ρ = ρ` | `DensityInvariant` |

  The second row is the one that matters most: `FunctionalCorrect` states equality only, so a
  success *bound* cannot be phrased with it.  That `PreservesInvariant` carries it — with an
  arbitrary `inv : Cfg → S → Prop` — is why the plan's answer to "is a different obligation
  needed?" is no.

  ## The three scope facts a reader must carry

  * `Cfg := Unit` here.  `dim` cannot be a `Cfg` field (`Interp Cfg C S` fixes `C` and `S`
    independently of `Cfg`, while `BaseCom d` and `DensityMat d` depend on `d`), so the `∀ d`
    quantification stays at the theorem's own binders, OUTSIDE the Contract wrapper.  The
    underlying theorems keep full generality; only the wrapper is per-`dim`.
  * The reading-based workspace obligations (`ReturnsZero`/`RestoresBorrowed`/`ResetSafe`) are
    NOT tested, because they are not available: there is no `Nat`-valued reading of a density
    matrix.  `BaseComIR.ancillaRestored_densityRoles_vacuous` states that as a Prop rather than
    leaving it to be discovered.
  * `DensityMat` is a bare matrix abbrev with no PSD and no trace-1 constraint.  Nothing here is
    vacuous, but a `partialMeasDensity` conclusion is not a probability until normalisation is
    established separately.

  No `sorry`, no `native_decide`.
-/
import FormalRV.Contract.Instances.BaseComIR
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHBennettOracleWeld
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryPipeline
import FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.Density.Witness

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Contract
open FormalRV.Contract.BaseComIR
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity)
open FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld (good_outcome_density_transport)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
  (measuredUnaryPipeline measuredUnaryPipeline_channel)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordMeas_ctrl_reset recordResetBody)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity (phiTwin fullDim_eq_Bdim)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## §1. Test 1 — a channel EQUALITY is a `FunctionalCorrect` -/

/-- **★ The measured-unary pipeline's channel theorem IS `ChannelCorrect`.**  Proof term:
`fun _ _ => measuredUnaryPipeline_channel …`.  No bridge, no rewrite, no coercion — which is
exactly the claim under test. -/
theorem pipeline_channel_is_channelCorrect
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    ChannelCorrect (Cfg := Unit) _
      (fun _ => pureDensity
        (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
          + 2 * (cm + rest))))
      (fun _ => True)
      (fun _ => pureDensity
        (colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
          (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)))
      (fun _ => measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params) :=
  fun _ _ => measuredUnaryPipeline_channel S wEmax wMmax cm rest ginv y_inv_inv params

/-! ## §2. Test 2 — a success LOWER BOUND is a `PreservesInvariant`

★ This is the row `FunctionalCorrect` provably cannot carry: it states EQUALITY only, and a Born
mass bound is an inequality.  `PreservesInvariant`'s `inv` is an arbitrary `Cfg → S → Prop`, so it
takes the bound verbatim. -/

/-- **★ The Bennett oracle weld's good-outcome Born bound IS a `DensityInvariant`.** -/
theorem bennett_bound_is_densityInvariant {d kctrl : Nat} (hk : kctrl ≤ d)
    (good : Finset (Fin (2 ^ kctrl))) (C : BaseCom d) (ρ₀ : DensityMat d)
    (φ : Matrix (Fin (2 ^ d)) (Fin 1) ℂ) (bound : ℝ)
    (h_channel : c_eval C ρ₀ = pureDensity φ)
    (h_rev : bound ≤ ∑ x ∈ good,
      FormalRV.SQIRPort.prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ kctrl) x.val) φ) :
    DensityInvariant (Cfg := Unit) d (fun _ => ρ₀) (fun _ => True)
      (fun _ ρ => bound ≤ ∑ x ∈ good, partialMeasDensity (2 ^ kctrl) x.val ρ) (fun _ => C) :=
  fun _ _ => good_outcome_density_transport hk good C ρ₀ φ bound h_channel h_rev

/-! ## §3. Test 3 — an ancilla RESET fact is a `PreservesInvariant` -/

/-- **★ The recycled record channel's control-reset theorem IS a `DensityInvariant`.**  This is the
workspace column at the density level: the obligation the reading-based `ResetSafe` cannot state,
carried by the invariant slot instead. -/
theorem recordReset_is_densityInvariant {dim : Nat} (ctrl rec : Nat) (hc : ctrl < dim)
    (hr : rec < dim) (hcr : ctrl ≠ rec) (τ : DensityMat dim) :
    DensityInvariant (Cfg := Unit) dim (fun _ => τ) (fun _ => True)
      (fun _ ρ => BaseUCom.proj ctrl dim false * ρ = ρ)
      (fun _ => Com.meas ctrl (recordResetBody ctrl rec) Com.cskip) :=
  fun _ _ => recordMeas_ctrl_reset ctrl rec hc hr hcr τ

end FormalRV.Shor.ProgramAdapters.GE2021.Density.Witness

/-! ## §4. Axiom gates

`Contract/` carries no `#verify_clean` of its own (importing the gate would break the layer's
"imports nothing from FormalRV" invariant), so `BaseComIR`'s gates live here. -/

#verify_clean FormalRV.Contract.BaseComIR.interp_run
#verify_clean FormalRV.Contract.BaseComIR.interp_inState
#verify_clean FormalRV.Contract.BaseComIR.out_eq
#verify_clean FormalRV.Contract.BaseComIR.ancillaRestored_densityRoles_vacuous
#verify_clean FormalRV.Contract.BaseComIR.densityRoles_clean_empty
#verify_clean FormalRV.Contract.BaseComIR.channelCorrect_iff
#verify_clean FormalRV.Contract.BaseComIR.densityInvariant_iff
#verify_clean FormalRV.Contract.BaseComIR.densityInvariant_of_channel

-- the three falsification tests
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Density.Witness.pipeline_channel_is_channelCorrect
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Density.Witness.bennett_bound_is_densityInvariant
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.Density.Witness.recordReset_is_densityInvariant
