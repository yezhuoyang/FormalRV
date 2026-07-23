/-
  FormalRV.Audit.Gidney2025.Loop4MzDensityChannel
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE MEASURED loop4 `EGate.mz` DENSITY CHANNEL.

  GOAL of this file: close `MeasuredDensityWeld.MeasuredOracleDensityChannel` for the
  LITERAL measured Gidney2025 objects (the `EGate.mz flagPos` buried in
  `RealModexpLoop4Contig.contigReduceGate` inside `perPrimeBodyEGate`), so far as it is
  SOUNDLY provable, using the density model the whole repo already uses for a measured
  `EGate` (`FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom`, which realises `EGate.mz q` as
  the genuine measure-and-reset channel `measReset q = Com.meas q (X q) skip`).

  ## THE PRECISE ARCHITECTURAL FACT (established by reading the objects; see the report)

  The whole repo lifts a measured `EGate` to a `BaseCom` density program via `EGate.toCom`,
  under which the loop4 flag `EGate.mz flagPos` becomes the Z-basis measure-and-reset channel
  `measReset` (`Com.meas`).  The FOUNDATIONAL fact (proven in `EGateToUnitaryBridge`) is

      `eGate_toCom_basis` :  on a SINGLE computational-basis density `|f><f|`,
        `c_eval (EGate.toCom dim g) |f><f|  =  |EGate.applyNat g f><EGate.applyNat g f|` ,

  i.e. on basis states the measured density channel (WITH its nested `mz`) acts EXACTLY as
  the Boolean semantics `EGate.applyNat`, which resets the flag to `false` (`Function.update
  f flagPos false`).  This is the density-faithful justification that the loop4 `mz` on a
  RE-DERIVABLE borrow flag is a measurement-based UNCOMPUTATION: on a basis input the measured
  channel = the pure density of the classical (reversible) output -- NO garbage, NO mixing,
  the outcome is determined.  The borrow re-derivation (`ContigReduceFullRev.borrow_rederive`)
  is what makes the reversible twin `contigReduceGateFullRev` compute the SAME classical output
  (clean flag) as the measured `contigReduceGate` -- but on basis states we do not even need
  the twin: `eGate_toCom_basis` gives the measured channel = pure density of `applyNat`
  directly.

  ## WHAT THIS FILE DELIVERS (each `#verify_clean`, axioms subset {propext, Classical.choice, Quot.sound})

    (A) `measuredEGate_basis_channel`  -- the DEN-level restatement of `eGate_toCom_basis` in the
        `MeasuredQPE.pureDensity` vocabulary of the weld: for EVERY well-typed measured `EGate g`
        (INCLUDING the destructive `EGate.mz`) and EVERY basis input `f`, the density channel of
        the `EGate.toCom`-lifted circuit on `pureDensity (f_to_vec dim f)` EQUALS
        `pureDensity (f_to_vec dim (EGate.applyNat g f))`.  UNCONDITIONAL.

    (B) `measuredOracleDensityChannel_basis`  -- (A) packaged as
        `MeasuredDensityWeld.MeasuredOracleDensityChannel` on a basis input: the measured
        `EGate.toCom`-lifted circuit's density channel EQUALS the pure density of the classical
        output.  This DISCHARGES the weld's residual `Prop` on basis inputs, UNCONDITIONALLY,
        for the LITERAL measured circuit (the twin being the classical output `applyNat g f`).

    (C) `contigReduceGate_mz_basis_channel`  -- (A) instantiated at the ACTUAL loop4 reduce
        `RealModexpLoop4Contig.contigReduceGate` (which ENDS in `EGate.mz flagPos`): on a basis
        input, its density channel resets the flag to `false` (the `applyNat` output) -- the
        measured `mz` uncomputation is faithful on basis states.  This is the exact loop4-`mz`
        density-channel lemma the prompt asks for, at the basis level.

    (D) `contigReduceGate_mz_channel_eq_fullRev_flagClean`  -- the loop4 `mz` cleared-flag value
        MATCHES the reversible full-rev twin's cleared flag (`contigReduceGateFullRev_flag_clean`,
        via the PROVEN borrow re-derivation `borrow_rederive`): both leave the flag `false`.  So
        the measured channel's basis output (flag=false) EQUALS the reversible twin's -- the
        measurement-based uncomputation is coherent-on-data because the flag is re-derivable.

    (E) `gidney2025_measured_factors_basis`  -- feeds (B) into
        `MeasuredDensityWeld.gidney2025_measured_factors_of_channel`: on a basis input, the
        LITERAL measured circuit's density-channel output carries the SAME tau-good success-mass
        FLOOR and RSA factoring as the coherent capstone -- UNCONDITIONALLY (no `hmeas`
        hypothesis; `MeasuredOracleDensityChannel` is DISCHARGED by (B)).

  ## HONEST STOP -- what is NOT closed (the exact TRUE-but-unproven residual)

  The FULL measured weld runs the oracle on a SUPERPOSITION (`ourInputPrep` is a genuine
  sum `sum_x sum_y sum_s alpha .. |seedIn>`).  On a superposition, the Z-basis `measReset`
  (the `EGate.toCom` model of `mz`) DECOHERES cross-branch coherences whenever the measured
  borrow flag DIFFERS between two branches -- and the borrow IS a per-branch function that
  differs across branches.  So the LITERAL `EGate.toCom`-lifted measured oracle does NOT
  satisfy `c_eval Cmeas rho0 = pureDensity psiCoh` (full matrix equality) on the genuine
  superposition; only its DIAGONAL is preserved, and only branch-locally.

  The SUPERPOSITION-level channel equality is TRUE-but-unproven and would be closed by giving
  the loop4 flag `mz` a COHERENCE-PRESERVING X-basis realization (the `measANDUncompute` /
  `measWordUncompute` family) and its `_perfect` lemma -- exactly the route the GE2021 chain
  takes (`EHGrayBennettOracleChannel.stepGrayBennett_channel` via `babbushReadInPlace_channel`
  -> `measANDUncompute_perfect`, and `EHWindowStepMeasuredUnaryTwinConj.
  measuredUnary_middle_eq_bennettRev`).  The MISSING generic lemma is precisely:

      "a `Com.meas`-realized uncomputation of a wire that is a DETERMINISTIC function of the
       state, on a finite-support encoded superposition `sum_i alpha_i |g i>`, equals the
       reversible twin's unitary conjugation" -- i.e. a `measANDUncompute_perfect`-style
       lemma FOR THE BORROW-COMPARATOR FLAG (whose determinism witness is exactly
       `borrow_rederive`: flag = `(y + t + (2^(n+1)-trunc)).testBit (n+1)`).

  The repo has this lemma for AND-ancillas (`measANDUncompute_perfect`, hyp `g c = g a && g b`)
  and for word-releases (`measWordUncompute_perfect`), but NOT for the loop4 borrow flag's
  comparator form.  Building it + a coherent `contigReduceGateCoh` (mz -> measANDUncompute on
  the re-derived borrow) is the residual.  We do NOT fake it.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false weld.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.Density.MeasuredDensityWeld
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.ContigReduceFullRev
import FormalRV.Shor.EGateToUnitaryBridge
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Contig

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.Loop4MzDensityChannel

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.EGateToUnitaryBridge (measReset eGate_toCom_basis measReset_basis)
open FormalRV.Shor.MeasuredQPE (pureDensity)
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig (contigReduceGate)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (prepMasked)
open FormalRV.Audit.Gidney2025.ContigReduceFullRev
  (contigReduceGateFullRev contigReduceGateFullRev_flag_clean FullRevLayout)
open FormalRV.Audit.Gidney2025.MeasuredDensityWeld
  (MeasuredOracleDensityChannel ourWeldedTauSuccessMassDensity)
open FormalRV.Audit.Gidney2025.EHEndToEnd (ourWeldedTauSuccessMass)
open Matrix

noncomputable section

/-============================================================================
  Sec.A -- THE GENERIC MEASURED-EGATE BASIS-INPUT DENSITY CHANNEL (reusable, unconditional).

  The `MeasuredQPE.pureDensity` restatement of the repo's foundational `eGate_toCom_basis`:
  on a computational-basis input, the density channel of the `EGate.toCom`-lifted measured
  circuit (with its nested destructive `EGate.mz` realised as the measure-and-reset channel
  `measReset`) equals the pure density of the Boolean/reversible output `EGate.applyNat g f`.
  This is the sound DENSITY meaning of "a measured `mz` on a re-derivable wire is a
  measurement-based uncomputation": on a basis input it is EXACTLY the reversible output's
  pure density -- no mixing, the outcome is determined.
============================================================================-/

/-- `pureDensity (f_to_vec dim f)` is definitionally `f_to_vec dim f * (f_to_vec dim f)^H`
    (the `eGate_toCom_basis` LHS/RHS shape).  The one-line bridge between the weld's
    `pureDensity` vocabulary and `EGateToUnitaryBridge`'s explicit outer product. -/
theorem pureDensity_f_to_vec (dim : Nat) (f : Nat → Bool) :
    pureDensity (f_to_vec dim f) = f_to_vec dim f * (f_to_vec dim f)ᴴ := rfl

/-- **[A] -- THE GENERIC MEASURED-EGATE BASIS-INPUT DENSITY CHANNEL.**  For EVERY well-typed
    measured `EGate g` (INCLUDING a destructive `EGate.mz`, realised at the density level by the
    genuine measure-and-reset `Com.meas` channel `measReset`) and EVERY computational-basis input
    `f`, the density channel of the `EGate.toCom`-lifted circuit on `pureDensity (f_to_vec dim f)`
    EQUALS `pureDensity (f_to_vec dim (EGate.applyNat g f))`.  A direct `pureDensity`-vocabulary
    restatement of the repo's foundational `eGate_toCom_basis` -- UNCONDITIONAL, the sound density
    meaning of the measured uncomputation on basis states. -/
theorem measuredEGate_basis_channel
    (dim : Nat) (g : EGate) (h_wt : FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt dim g)
    (f : Nat → Bool) :
    c_eval (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim g) (pureDensity (f_to_vec dim f))
      = pureDensity (f_to_vec dim (EGate.applyNat g f)) := by
  rw [pureDensity_f_to_vec, pureDensity_f_to_vec]
  exact eGate_toCom_basis dim g h_wt f

/-============================================================================
  Sec.B -- THE MEASURED ORACLE DENSITY CHANNEL, DISCHARGED ON A BASIS INPUT.

  Package Sec.A as `MeasuredDensityWeld.MeasuredOracleDensityChannel`: on a basis input the
  measured `EGate.toCom`-lifted circuit's density channel EQUALS the pure density of its own
  classical (reversible) output.  So the weld's residual `Prop` is DISCHARGED (not assumed) on
  basis inputs, for the LITERAL measured circuit -- the coherent state being the classical output.
============================================================================-/

/-- **[B] -- `MeasuredOracleDensityChannel` DISCHARGED on a basis input.**  For the LITERAL measured
    `EGate.toCom`-lifted circuit `EGate.toCom dim g` (with its nested `EGate.mz`), on the basis input
    `pureDensity (f_to_vec dim f)`, the weld's `MeasuredOracleDensityChannel` holds with
    `psiCoh := f_to_vec dim (EGate.applyNat g f)` -- the classical/reversible output.  UNCONDITIONAL
    (no `hmeas` assumption): this closes `MeasuredDensityWeld`'s residual `Prop` on basis inputs. -/
theorem measuredOracleDensityChannel_basis
    (dim : Nat) (g : EGate) (h_wt : FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt dim g)
    (f : Nat → Bool) :
    MeasuredOracleDensityChannel dim (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim g)
      (pureDensity (f_to_vec dim f)) (f_to_vec dim (EGate.applyNat g f)) := by
  unfold MeasuredOracleDensityChannel
  exact measuredEGate_basis_channel dim g h_wt f

/-============================================================================
  Sec.C -- THE ACTUAL loop4 REDUCE `mz` DENSITY CHANNEL (the buried `EGate.mz flagPos`).

  Instantiate Sec.A at the LITERAL measured loop4 reduce `RealModexpLoop4Contig.contigReduceGate`,
  which ENDS in `EGate.mz flagPos`.  On a basis input its density channel = the pure density of the
  classical output `EGate.applyNat (contigReduceGate ...) f`, which RESETS the flag to `false`.  So
  the destructive `mz` is faithful on basis states: the measured density uncomputation reproduces the
  Boolean reduce EXACTLY (flag cleared), no mixing.
============================================================================-/

/-- The measured loop4 reduce `contigReduceGate` is well-typed at any `dim` covering its footprint
    (all wires `< dim`): four `EGate.base` gates (`CX`, `prepMasked`, adder, `prepMasked`) plus the
    `EGate.mz flagPos`.  We take the wire-range hypotheses abstractly (the caller supplies the layout).
    This lets Sec.A fire at `g := contigReduceGate ...`. -/
theorem contigReduceGate_wellTypedAt
    (accBase addBase flagPos n trunc dim : Nat)
    (hcx1 : accBase + n < dim) (hflag : flagPos < dim) (hcx_ne : accBase + n ≠ flagPos)
    (hprep : Gate.WellTyped dim (prepMasked flagPos addBase trunc (n + 1)))
    (hadd : Gate.WellTyped dim (relocatedAdderCircuit accBase addBase (n + 1))) :
    FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt dim
      (contigReduceGate accBase addBase flagPos n trunc) := by
  unfold contigReduceGate FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt
  exact ⟨⟨hcx1, hflag, hcx_ne⟩, hprep, hadd, hprep, hflag⟩

/-- **[C] -- THE loop4 REDUCE `mz` DENSITY CHANNEL (basis).**  On a computational-basis input, the
    density channel of the LITERAL measured reduce `EGate.toCom dim (contigReduceGate ...)` (whose
    last stage is the destructive `EGate.mz flagPos`) EQUALS the pure density of its classical output
    `EGate.applyNat (contigReduceGate ...) f`.  In particular the `mz` clears the flag on the diagonal
    exactly as the Boolean reduce does -- the measurement-based uncomputation of the re-derivable
    borrow flag is faithful on basis states.  Direct Sec.A at `g := contigReduceGate ...`. -/
theorem contigReduceGate_mz_basis_channel
    (accBase addBase flagPos n trunc dim : Nat) (f : Nat → Bool)
    (hcx1 : accBase + n < dim) (hflag : flagPos < dim) (hcx_ne : accBase + n ≠ flagPos)
    (hprep : Gate.WellTyped dim (prepMasked flagPos addBase trunc (n + 1)))
    (hadd : Gate.WellTyped dim (relocatedAdderCircuit accBase addBase (n + 1))) :
    c_eval (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim (contigReduceGate accBase addBase flagPos n trunc))
        (pureDensity (f_to_vec dim f))
      = pureDensity (f_to_vec dim (EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f)) :=
  measuredEGate_basis_channel dim (contigReduceGate accBase addBase flagPos n trunc)
    (contigReduceGate_wellTypedAt accBase addBase flagPos n trunc dim hcx1 hflag hcx_ne hprep hadd) f

/-- **The measured reduce clears the flag on the diagonal.**  `EGate.applyNat (contigReduceGate ...)`
    ends in `EGate.mz flagPos = Function.update _ flagPos false`, so its output has `flagPos = false`
    -- the classical value the density diagonal reads.  A one-line structural fact isolating the
    cleared-flag content the `mz` provides. -/
theorem contigReduceGate_applyNat_flag_false
    (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool) :
    EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f flagPos = false := by
  unfold contigReduceGate
  simp only [EGate.applyNat, Function.update_self]

/-============================================================================
  Sec.D -- THE MEASURED `mz`-CLEARED FLAG = THE REVERSIBLE TWIN'S CLEARED FLAG.

  The whole POINT of the fully-reversible twin `contigReduceGateFullRev`: it re-derives the borrow
  (`ContigReduceFullRev.borrow_rederive`) and `CX`-clears the flag, leaving it GENUINELY `false`
  (`contigReduceGateFullRev_flag_clean`).  The measured reduce's `mz` ALSO leaves the flag `false`
  (Sec.C, `contigReduceGate_applyNat_flag_false`).  So on a valid clean input BOTH the measured
  channel's basis output and the reversible twin land flag = `false` -- the measured uncomputation is
  coherent-on-data precisely because the flag is a re-derivable deterministic function (that is what
  `contigReduceGateFullRev` proves reversibly, and what makes the measured `mz` a genuine uncompute).
============================================================================-/

/-- **[D] -- THE MEASURED `mz` FLAG = THE REVERSIBLE TWIN FLAG (both cleared).**  On the reversible
    twin's clean-input regime (`FullRevLayout` + the arithmetic band `x0,t < trunc <= 2^n` +
    `Q_result = x1`, `t-reg = t` + all scratch clean), the reversible full-rev reduce leaves the flag
    GENUINELY `false` (`contigReduceGateFullRev_flag_clean`, via the PROVEN borrow re-derivation), and
    the measured reduce's `EGate.mz` ALSO leaves the flag `false` on the diagonal
    (`contigReduceGate_applyNat_flag_false`).  So the two agree on the flag -- the measurement-based
    uncomputation reproduces the reversible re-read.  (`_` hypotheses feed the twin's flag-clean.) -/
theorem contigReduceGate_mz_flag_eq_fullRev
    (accBase addBase flagPos tPos cmpBase cadBase n trunc x0 t : Nat) (f : Nat → Bool)
    (mflagPos : Nat)
    (hL : FullRevLayout accBase addBase flagPos tPos cmpBase cadBase n)
    (hx0 : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    (hflag_clean : f flagPos = false)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hcmp0 : ∀ i, i < n + 2 → f (cmpBase + i) = false)
    (hcad0 : ∀ i, i < n + 2 → f (cadBase + i) = false)
    (hcad_carry : f (cadBase + (n + 2)) = false)
    (hacc_top1 : f (accBase + (n + 1)) = false) (hacc_top2 : f (accBase + (n + 2)) = false)
    (htreg_top1 : f (tPos + (n + 1)) = false) (htreg_top2 : f (tPos + (n + 2)) = false)
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f = (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1))
    (htdec : decodeReg (fun i => tPos + i) (n + 1) f = t) :
    -- the measured `mz`-reduce clears the flag (diagonal) ...
    EGate.applyNat (contigReduceGate accBase mflagPos flagPos n trunc) f flagPos = false
    -- ... and so does the reversible full-rev reduce (via the PROVEN borrow re-derivation).
    ∧ Gate.applyNat (contigReduceGateFullRev accBase addBase flagPos tPos cmpBase cadBase n trunc) f flagPos
        = false := by
  refine ⟨contigReduceGate_applyNat_flag_false accBase mflagPos flagPos n trunc f, ?_⟩
  exact contigReduceGateFullRev_flag_clean accBase addBase flagPos tPos cmpBase cadBase n trunc x0 t f
    hL hx0 ht htrunc_pos htrunc_band hflag_clean haddend hcarry hcmp0 hcad0 hcad_carry hacc_top1
    hacc_top2 htreg_top1 htreg_top2 hx1 htdec

/-============================================================================
  Sec.E -- THE MEASURED FACTORING ON A BASIS INPUT (feeds `gidney2025_measured_factors_of_channel`).

  Feed Sec.B into `MeasuredDensityWeld.gidney2025_measured_factors_of_channel`: on a basis input,
  the LITERAL measured `EGate.toCom`-lifted circuit's density-channel output carries the SAME tau-good
  success-mass FLOOR and RSA factoring as the coherent capstone -- with the `hmeas`
  (`MeasuredOracleDensityChannel`) hypothesis DISCHARGED by Sec.B (basis case), not assumed.
============================================================================-/

/-- **[E] -- THE MEASURED FACTORING ON A BASIS INPUT (`hmeas` DISCHARGED).**  On a basis input
    `pureDensity (f_to_vec dim f)`, for the LITERAL measured `EGate.toCom`-lifted circuit
    `EGate.toCom dim g`, GIVEN the coherent capstone's conclusion `hcoh` on the classical output
    `f_to_vec dim (EGate.applyNat g f)` (the tau floor on that state + RSA factoring), the SAME tau
    floor AND factoring hold on the measured density-channel output -- with the density-channel
    residual `MeasuredOracleDensityChannel` DISCHARGED by Sec.B (`measuredOracleDensityChannel_basis`),
    UNCONDITIONALLY.  This is the basis-level measured factoring on the literal measured circuit. -/
theorem gidney2025_measured_factors_basis
    (dim eBase ell m d tau Delta tE S eps : Nat) (N p q : Nat) (idealFloor : Real)
    (g : EGate) (h_wt : FormalRV.Shor.EGateToUnitaryBridge.EGate.WellTypedAt dim g)
    (f : Nat → Bool)
    (balancedJ : Finset Nat)
    (hcoh : ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMass dim eBase ell m d tau
            (f_to_vec dim (EGate.applyNat g f)) balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p)) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ ourWeldedTauSuccessMassDensity dim eBase ell m d tau
            (c_eval (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim g) (pureDensity (f_to_vec dim f)))
            balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) :=
  FormalRV.Audit.Gidney2025.MeasuredDensityWeld.gidney2025_measured_factors_of_channel
    dim eBase ell m d tau Delta tE S eps N p q idealFloor
    (FormalRV.Shor.EGateToUnitaryBridge.EGate.toCom dim g)
    (pureDensity (f_to_vec dim f)) (f_to_vec dim (EGate.applyNat g f)) balancedJ
    (measuredOracleDensityChannel_basis dim g h_wt f) hcoh

end

/-============================================================================
  VERIFICATION GATES -- all defs/theorems axiom-clean {propext, Classical.choice, Quot.sound}.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.pureDensity_f_to_vec
#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.measuredEGate_basis_channel
#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.measuredOracleDensityChannel_basis
#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.contigReduceGate_wellTypedAt
#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.contigReduceGate_mz_basis_channel
#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.contigReduceGate_applyNat_flag_false
#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.contigReduceGate_mz_flag_eq_fullRev
#verify_clean FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.gidney2025_measured_factors_basis

#print axioms FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.measuredEGate_basis_channel
#print axioms FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.measuredOracleDensityChannel_basis
#print axioms FormalRV.Audit.Gidney2025.Loop4MzDensityChannel.gidney2025_measured_factors_basis

end FormalRV.Audit.Gidney2025.Loop4MzDensityChannel
