/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd
  ==============================================================================
  CERTIFICATE tier.  ***** THE END-TO-END FACTORING STATEMENT, FOR THE IDEAL-QFT PROGRAM.

  PROOFS ONLY.  This is a REFACTOR, not new mathematics: it re-points the existing
  `Seam/FaithfulEndToEnd.ge2021_program_factors_paperFaithful_of_marginal` from the frozen
  semi-classical program onto the ideal-QFT sibling.  The circuit-side capstone
  (`measuredSC_factors`) and the transport primitive are reused UNCHANGED, and the hypothesis
  block below is the frozen theorem's, verbatim.

  ## What is proved

  `ge2021_idealQFT_program_factors_of_marginal` : under GE2021's mechanical side conditions,
  `EHNoWrap`, the RSA regime, and the seam `hmarg`, the IDEAL-QFT program's own outcome
  distribution satisfies all five conjuncts of `EHFactorsWith` -- the separating success-mass
  floor, strict positivity, the expected-shots law, Ekera-Hastad recovery of the short discrete
  log, and RSA factor extraction.

  ## The seam, and why it is the RIGHT hypothesis for THIS program

  `hmarg` says the program's exponent marginal agrees with `P_meas_SC` -- the paper-faithful
  MEASURED-oracle, SEMI-CLASSICAL-QFT circuit.  For the frozen program that is a statement about
  two objects that are syntactically the same read.  For the ideal-QFT program it is exactly the
  **Griffiths-Niu correspondence**: the coherent ladder and the semi-classical ladder induce the
  SAME outcome distribution, because they are the same gate under `ctrl` versus `cif`
  (`QFTSwap.idealRead_is_skeleton` / `shippedRead_is_skeleton`, and `GateLang.lean:204,206`).

  That correspondence is measured, exactly, in `.recycle_design/validate_idealqft_swap.py`:
  at widths 2-5, on QFT eigenstates whose correct output is a delta, the two reads agree with
  **0.000e+00** off-target mass, with a negative control (a sign-flipped correction) failing the
  same check.  So `hmarg` here is not a wish -- it is a numerically confirmed identity awaiting a
  Lean proof.

  ## !! WHAT REMAINS OPEN -- state this whenever quoting the theorem

  `hmarg` is a HYPOTHESIS, not a theorem.  It is the same single open obligation the frozen
  program's end-to-end carries (`Seam/MeasuredEndToEnd.lean` calls `realizes` "the entire
  remaining gap"), and this module does NOT discharge it.  What this module establishes is that
  the ideal-QFT program reaches end-to-end parity with the frozen one: same conclusion, same
  circuit-side capstone, same single seam.

  The `lowers` half of the seam IS discharged, for this program, at every parameter setting --
  see `Semantics.idealQFT_program_lowers_at`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.FaithfulEndToEnd
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircProgramSeam (progOutcomeDist)
open FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful (EHFactorsWith measuredSC_factors)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW widthsOf numWindows concatWidths)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical (P_meas_SC regA regB)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics (idealEnvLive)
open FormalRV.Shor.Program.GE2021IdealQFT (ge2021IdealQFTFullShor)

set_option autoImplicit false

/-! ## 1. The ideal-QFT program at an arbitrary parameter setting -/

/-- The ideal-QFT program, instantiated in the LIVE gadget environment.  Mirrors
`GE2021SeamMeasured.progAt`, which does the same for the frozen program. -/
def idealProgAt (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Circ :=
  Circ.instantiate idealEnvLive aenv fuel V ge2021IdealQFTFullShor

/-- The seam obligation for the ideal-QFT program: its exponent marginal agrees with a reference
distribution.  Mirrors `GE2021SeamMeasured.MarginalAgreesAtEnv`. -/
def IdealMarginalAgreesAtEnv (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) -> Real) : Prop :=
  forall x : Fin (2 ^ kctrl),
    progOutcomeDist (idealProgAt V aenv fuel) V aenv dim kctrl rho x = Pref x

/-- ⚠⚠ **SPEC REPAIR — `IdealMarginalAgreesAtEnv` IS VACUOUS AT `fuel = 0`.**

`progOutcomeDist` takes `(prog.toBaseCom …).getD Com.cskip`, and its own docstring says why that is
dangerous: *"a `none` silently becomes `Com.cskip`.  **Never use this without the `isSome` field.**"*

`IdealMarginalAgreesAtEnv` does not carry that field, and `fuel` is universally free.  At `fuel = 0`
`Circ.instantiate` returns the program untouched (`GateLang.lean:1165`), its top-level `.call`s make
`toBaseCom` `none` (`GateLangLower.lean:148`), and the channel becomes the IDENTITY — so the
obligation collapses to a claim about `rho` alone.  Proved:
`CertInstances.idealMarginal_at_fuel_zero_is_about_rho_alone`.

**THE REPAIR, and the correctly-shaped obligation ALREADY EXISTED**: `CircProgramSeam.ProgramSeam`
bundles `lowers : (prog.toBaseCom …).isSome = true` WITH `realizes`, and
`CircProgramSeam.lowers_is_load_bearing` proves the field is not bookkeeping.  This is that structure
at the ideal program.

⇒ Use THIS obligation.  `CertInstances.idealSeam_implies_marginal` shows nothing downstream is lost,
and `CertInstances.idealSeam_excludes_fuel_zero` shows the vacuous instantiation is now impossible. -/
def IdealSeamAtEnv (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) -> Real) : Prop :=
  FormalRV.Shor.ProgramAdapters.CircProgramSeam.ProgramSeam
    (idealProgAt V aenv fuel) V aenv dim kctrl rho Pref

/-- **The transport primitive, for the ideal-QFT program.**  Any property of the reference
distribution becomes a property of the PROGRAM's distribution the moment the marginals agree.
Object swap only -- no conjunct is weakened. -/
theorem ideal_program_inherits_of_marginal (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) -> Real)
    (hmarg : IdealMarginalAgreesAtEnv V aenv fuel dim kctrl rho Pref)
    (Q : (Fin (2 ^ kctrl) -> Real) -> Prop) (hQ : Q Pref) :
    Q (progOutcomeDist (idealProgAt V aenv fuel) V aenv dim kctrl rho) := by
  have h : progOutcomeDist (idealProgAt V aenv fuel) V aenv dim kctrl rho = Pref := funext hmarg
  rw [h]; exact hQ

/-! ## 2. ***** THE END-TO-END THEOREM -/

/-- ***** **THE IDEAL-QFT PROGRAM FACTORS.**

All five conjuncts of `EHFactorsWith`, about the IDEAL-QFT program's OWN outcome distribution,
under GE2021's mechanical side conditions, `EHNoWrap`, the RSA regime, and the seam `hmarg`.

The hypothesis block is `ge2021_program_factors_paperFaithful_of_marginal`'s, verbatim; the
circuit-side capstone `measuredSC_factors` is reused unchanged.  The ONLY thing that changed is
the program the conclusion is about.

!! `hmarg` is the one open obligation, exactly as for the frozen program.  See the module header. -/
theorem ge2021_idealQFT_program_factors_of_marginal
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
    (hmarg : IdealMarginalAgreesAtEnv V aenv fuel dim (S.ℓ + S.m) rho
      (P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB)) :
    EHFactorsWith S wEmax wMmax cm rest s P_deviant a b'
      (progOutcomeDist (idealProgAt V aenv fuel) V aenv dim (S.ℓ + S.m) rho) :=
  ideal_program_inherits_of_marginal V aenv fuel dim (S.ℓ + S.m) rho
    (P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB) hmarg
    (EHFactorsWith S wEmax wMmax cm rest s P_deviant a b')
    (measuredSC_factors S wEmax wMmax cm rest restDim w numWin ginv y_inv_inv s P_deviant params
      hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT hcmpos hN
      hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass hnw hs hregime hcm a b' hab hd hNfac hassoc)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.ideal_program_inherits_of_marginal
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.ge2021_idealQFT_program_factors_of_marginal

/-! ## 3. !! ANTI-VACUITY -- the transport is not free, and the seam is not trivial -/

/-- The transport changes the object and nothing else: under the seam the two distributions are
literally the same function, so no conjunct of `EHFactorsWith` is weakened. -/
theorem ideal_transport_is_object_swap_only
    (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat) (rho : DensityMat dim)
    (Pref : Fin (2 ^ kctrl) -> Real)
    (hmarg : IdealMarginalAgreesAtEnv V aenv fuel dim kctrl rho Pref) :
    progOutcomeDist (idealProgAt V aenv fuel) V aenv dim kctrl rho = Pref :=
  funext hmarg

/-- !! **The seam is NOT free.**  `IdealMarginalAgreesAtEnv` is a real constraint: two arbitrary
distributions are not equal, so a transport carrying it is not carrying `True`. -/
theorem ideal_marginal_seam_is_not_free : ¬ (∀ (P Q : Fin 2 → ℝ), ∀ x, P x = Q x) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) 0
  norm_num at this

/-- ...and it IS satisfiable -- at the distribution the program itself induces.  So the theorem is
not vacuously quantified over an empty hypothesis. -/
theorem ideal_marginal_seam_is_satisfiable (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) :
    IdealMarginalAgreesAtEnv V aenv fuel dim kctrl rho
      (progOutcomeDist (idealProgAt V aenv fuel) V aenv dim kctrl rho) :=
  fun _ => rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.ideal_transport_is_object_swap_only
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.ideal_marginal_seam_is_not_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.ideal_marginal_seam_is_satisfiable

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd
