/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.FrozenChannelSeam
  ════════════════════════════════════════════════════════════
  ★★★★★ **THE SEAM, INSTANTIATED AT THE FROZEN PROGRAM'S OWN CHANNEL — and one obligation lighter.**

  `Seam/RouteBCapstone.ge2021_program_record_band_success` is stated at an ARBITRARY `c : BaseCom Dm`.
  That is what makes it a suffices-theorem rather than a statement about the GE2021 program: nothing
  in it mentions `ge2021FullShorInst`, so `lowers` — discharged at every configuration by
  `Seam/ProgramLowers` — is not load-bearing anywhere on Route B.

  This module fixes that, and removes a side condition while doing so.

  ## §1 — THE CHANNEL IS A NAMED OBJECT

  `ge2021_program_lowers` gives `.isSome = true` at every `dim`/`aenv`/`env`/`off`.  §1 turns that
  into a `def`: `ge2021FrozenChannel`, the frozen program's actual `BaseCom`.  A named channel, not
  an existential — every statement below is then about ONE object rather than about "some `C` with
  `toBaseCom … = some C`", and `toBaseCom!`'s `.getD Com.cskip` trap never enters the vocabulary.

  ## §2 — `hPnn` IS DISCHARGED, NOT ASSUMED

  Both approximate-seam theorems (`RecordBandSeamApprox.goodMass_ge_of_bandAgreesOffBad` and
  `…recordBandGoodMass_of_bandAgreesOffBad`) carry a side condition `hPnn : ∀ x, 0 ≤ P x` on the
  PROGRAM's band distribution.  Until now nothing could supply it: `BandMarginal` §6 proves
  non-negativity only for a `PosSemidef` matrix, and no theorem said a `BaseCom` produces one.
  `ProgramAdapters/BaseComPositivity.c_eval_posSemidef` now does, unconditionally, so §2 discharges
  `hPnn` for every lowered program on every physical input — the frozen one included.

  ⇒ §3's seam therefore owes only THREE things: the agreement off a bad set, the reference's floor,
  and the reference's bad-set mass.  The fourth is gone.

  ## ⚠ SCOPE, stated before the theorems

  This does NOT discharge the seam and does NOT prove the frozen program correct.  What remains open
  is exactly `BandAgreesOffBad` (the program's band distribution agrees with the recycled reference
  off a controlled bad set) and `hper` (the physics).  Both are named obligations, carried explicitly
  as hypotheses; §5's controls prove they are load-bearing rather than decorative.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.BaseComPositivity
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeamApprox
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RouteBCapstone
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ProgramLowers
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComPositivity (partialMeasDensityAt_c_eval_nonneg)
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam
  (progBandDist RecordBandGoodMass ge2021RecordBandLo ge2021RecordBandWidth)
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox
  (BandAgreesOffBad recordBandGoodMass_of_bandAgreesOffBad)
open FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers (ge2021_program_lowers)

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

/-! ## §1. ★★★★★ THE FROZEN PROGRAM'S CHANNEL, AS A NAMED OBJECT -/

/-- **★★★★★ THE FROZEN GE2021 PROGRAM'S DENSITY CHANNEL.**

`Seam/ProgramLowers.ge2021_program_lowers` proves the lowering is `some` at EVERY `dim`, `aenv`,
`env` and `off`, so the `Option.get` is total — this `def` needs no hypothesis of its own.

⇒ Everything downstream is a statement about THIS object, so `lowers` becomes load-bearing rather
than an isolated certificate. -/
def ge2021FrozenChannel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) : BaseCom dim :=
  (FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.toBaseCom aenv dim env off).get
    (ge2021_program_lowers dim aenv env off)

/-- **The channel IS the lowering** — `toBaseCom … = some (ge2021FrozenChannel …)`.

Stated so a consumer holding the `Option` can rewrite to the named object, and so §1 is provably not
a different circuit wearing the frozen program's name. -/
theorem ge2021FrozenChannel_spec (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.toBaseCom aenv dim env off
      = some (ge2021FrozenChannel dim aenv env off) :=
  (Option.some_get (ge2021_program_lowers dim aenv env off)).symm

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.ge2021FrozenChannel_spec

/-! ## §2. ★★★★★ `hPnn`, DISCHARGED

The seam's non-negativity side condition, for an arbitrary lowered program and then for the frozen
one.  `progBandDist c lo k hfit rho = partialMeasDensityAt … (c_eval c rho)` definitionally, so this
is `BaseComPositivity` §2 read at the seam's vocabulary. -/

/-- **★★★★★ A LOWERED PROGRAM'S BAND DISTRIBUTION IS NON-NEGATIVE**, on any physical input.

⇒ This is `RecordBandSeamApprox`'s `hPnn`, at every program, band offset and band width. -/
theorem progBandDist_nonneg {D : Nat} (c : BaseCom D) (lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (hrho : rho.PosSemidef) (x : Fin (2 ^ k)) :
    0 ≤ progBandDist c lo k hfit rho x :=
  partialMeasDensityAt_c_eval_nonneg lo k hfit x c rho hrho

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.progBandDist_nonneg

/-- …and in particular for the FROZEN program on its record band. -/
theorem ge2021_progBandDist_nonneg (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hfit : 500 + 6 ≤ dim) (rho : DensityMat dim) (hrho : rho.PosSemidef) (x : Fin (2 ^ 6)) :
    0 ≤ progBandDist (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho x :=
  progBandDist_nonneg _ 500 6 hfit rho hrho x

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.ge2021_progBandDist_nonneg

/-! ## §3. ★★★★★ THE SEAM AT THE FROZEN CHANNEL, WITH ONE FEWER OBLIGATION -/

/-- **★★★★★ THE APPROXIMATE SEAM, DISCHARGED AT THE FROZEN PROGRAM'S OWN CHANNEL.**

Given only
* `hagree` — the frozen program's record-band distribution agrees with a reference `Q` off `Bad`;
* `hQ` — `Q` clears the floor `r` on `Good`;
* `hbad` — `Q`'s mass on `Good ∩ Bad` is at most `δ`;

the frozen program satisfies `RecordBandGoodMass` at `r − δ`.

⚠ The non-negativity side condition that `recordBandGoodMass_of_bandAgreesOffBad` demands is
supplied here from §2 rather than assumed, so it does not appear in this statement. -/
theorem ge2021_recordBandGoodMass_of_agreesOffBad
    (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hfit : 500 + 6 ≤ dim) (rho : DensityMat dim) (hrho : rho.PosSemidef)
    (Good Bad : Finset (Fin (2 ^ 6))) (Q : Fin (2 ^ 6) → ℝ)
    (hagree : BandAgreesOffBad
      (progBandDist (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho) Q Bad)
    (r δ : ℝ) (hQ : r ≤ ∑ x ∈ Good, Q x)
    (hbad : ∑ x ∈ Good.filter (· ∈ Bad), Q x ≤ δ) :
    RecordBandGoodMass (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho Good (r - δ) :=
  recordBandGoodMass_of_bandAgreesOffBad _ 500 6 hfit rho Good Bad Q hagree
    (fun x => ge2021_progBandDist_nonneg dim aenv env off hfit rho hrho x) r δ hQ hbad

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.ge2021_recordBandGoodMass_of_agreesOffBad

/-! ## §4. ★★★★★ THE CAPSTONE, ON THE FROZEN PROGRAM

`RouteBCapstone.ge2021_program_record_band_success` at `c := ge2021FrozenChannel`.  The band
constants are `RecordBandSeam.ge2021_record_band_values`' `⟨rfl, rfl⟩` numbers, so the statement is
aimed at the wires the exponent records actually occupy. -/

/-- **★★★★★★ ROUTE B, ON THE FROZEN GE2021 PROGRAM'S OWN CHANNEL.**

`1/8 − ehWindowError ≤` the frozen program's good-outcome mass on its record band `[500, 506)`.

Open hypotheses, in full and with nothing hidden:
1. `EHNoWrap S` and five well-formedness facts — the number-theoretic side;
2. `hper` — THE PHYSICS (the recycled circuit's per-control Born mass is the EH fibre mass);
3. `hagree` / `hQ` / `hbad` — THE SEAM, in its approximate form.

⚠ What is NOT a hypothesis any more: the arbitrary channel `c` (it is now the frozen program's), and
the non-negativity of its band distribution (§2 proves it).  No coherent-QFT object appears in any
hypothesis or in the conclusion. -/
theorem ge2021_frozen_program_record_band_success
    (S : FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.EHWeldSetting)
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (hnw : FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.EHNoWrap S)
    (hwEmax : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (hbits : FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul
      wEmax wMmax (cm + rest) = S.bits)
    (hdvd : 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.kctrl S wEmax)
      ∣ 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
        wEmax wMmax cm rest nWin))
    (hper : ∀ x ∈ FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.goodPairControls S
        (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW
          (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf (S.ℓ + S.m) wEmax)
          (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.numWindows (S.ℓ + S.m) wEmax))
        (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW
          (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf S.ℓ wEmax)
          (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.numWindows S.ℓ wEmax)),
      FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.recycledControlMass
          S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x
        = FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.fibreControlMass S
            (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW
              (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf (S.ℓ + S.m) wEmax)
              (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.numWindows (S.ℓ + S.m) wEmax))
            (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW
              (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf S.ℓ wEmax)
              (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.numWindows S.ℓ wEmax))
            (FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.eBaseDefaultVMul
              wEmax wMmax (cm + rest)) x)
    -- the frozen program's configuration
    (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hfit : 500 + 6 ≤ dim) (rho : DensityMat dim) (hrho : rho.PosSemidef)
    (Good Bad : Finset (Fin (2 ^ 6))) (Q : Fin (2 ^ 6) → ℝ)
    -- the seam, in its approximate form
    (hagree : BandAgreesOffBad
      (progBandDist (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho) Q Bad)
    (δ : ℝ)
    (hQ : FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.recycledRealGoodMass
        S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd + δ ≤ ∑ x ∈ Good, Q x)
    (hbad : ∑ x ∈ Good.filter (· ∈ Bad), Q x ≤ δ) :
    (1 / 8 : ℝ)
      - FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.ehWindowError S wEmax wMmax cm rest
      ≤ ∑ x ∈ Good, progBandDist (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho x := by
  have hseam := ge2021_recordBandGoodMass_of_agreesOffBad dim aenv env off hfit rho hrho
    Good Bad Q hagree
    (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.recycledRealGoodMass
      S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd + δ) δ hQ hbad
  -- `(m + δ) − δ = m`, so the seam lands exactly at the recycled circuit's good mass
  rw [add_sub_cancel_right] at hseam
  exact FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone.ge2021_program_record_band_success
    S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hnw hwEmax hwEM hb1 hwMmax hbits hdvd hper
    (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho Good hseam

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.ge2021_frozen_program_record_band_success

/-! ## §5. ⚠ CONTROLS -/

/-- ⚠★★★★ **THE BAND CONSTANTS ARE THE FROZEN ENVIRONMENT'S**, not chosen to make §4 typecheck.

`500` and `6` are `ge2021RecordBandLo` / `ge2021RecordBandWidth` evaluated at `fullEnvG`, which
`RecordBandSeam.ge2021_record_band_values` pins by `rfl`.  Restated here so that re-aiming the seam
at a different band would break THIS module too, not only its source. -/
theorem band_constants_are_the_frozen_ones :
    ge2021RecordBandLo = 500 ∧ ge2021RecordBandWidth = 6 :=
  FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021_record_band_values

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.band_constants_are_the_frozen_ones

/-- ⚠★★★★★ **THE INPUT-POSITIVITY HYPOTHESIS IS LOAD-BEARING IN §3.**

Drop `hrho` and §2's non-negativity fails, so `recordBandGoodMass_of_bandAgreesOffBad`'s `hPnn`
cannot be supplied: `RecordBandSeamApprox.the_loss_cannot_be_dropped` already shows the transfer is
false without a non-negative program distribution, and `BaseComPositivity`'s
`input_positivity_is_load_bearing` exhibits a `BaseCom` and a non-`PosSemidef` input whose output is
not `PosSemidef` either.

⇒ `hrho` is a physical-input assumption that §3 genuinely spends, not a hypothesis carried for
symmetry.  Stated as the conjunction actually used, so it is attributable to this module. -/
theorem input_positivity_is_spent :
    (∃ (c : BaseCom 1) (ρ : DensityMat 1), ¬ ρ.PosSemidef ∧ ¬ (BaseCom.c_eval c ρ).PosSemidef)
    ∧ ¬ (∀ (P Q : Fin (2 ^ 1) → ℝ) (Good Bad : Finset (Fin (2 ^ 1))),
        BandAgreesOffBad P Q Bad → (∀ x, 0 ≤ P x) →
          (1 : ℝ) ≤ ∑ x ∈ Good, Q x → (1 : ℝ) ≤ ∑ x ∈ Good, P x) :=
  ⟨FormalRV.Shor.ProgramAdapters.BaseComPositivity.input_positivity_is_load_bearing,
   FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox.the_loss_cannot_be_dropped⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.input_positivity_is_spent

/-- ⚠★★★★★ **THE SEAM IS STILL OPEN, AND `hagree` IS WHERE IT LIVES.**

§4 removes the arbitrary channel and the non-negativity condition.  It does NOT remove `hagree`, and
must not be read as if it had: with an unconstrained reference `Q` the hypotheses `hQ`/`hbad` say
nothing about the program at all.  Concretely, agreement off a bad set is not automatic — two
distributions can agree nowhere. -/
theorem agreement_is_not_automatic :
    ¬ (∀ (P Q : Fin (2 ^ 1) → ℝ), BandAgreesOffBad P Q (∅ : Finset (Fin (2 ^ 1)))) := by
  intro h
  have h1 := h (fun _ => 0) (fun _ => 1) ⟨0, by norm_num⟩ (by simp)
  norm_num at h1

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam.agreement_is_not_automatic

end

end FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam
