/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.SeamDisagreement
  ═══════════════════════════════════════════════════════════
  ★★★★★ **THE SEAM'S AGREEMENT HYPOTHESIS IS ELIMINABLE — the whole seam is ONE SCALAR.**

  ## The problem this removes

  `Seam/RecordBandSeamApprox` states the seam as

      BandAgreesOffBad P Q Bad  ∧  (∑ x ∈ Good ∩ Bad, Q x ≤ δ)   ⟹   r − δ ≤ ∑ x ∈ Good, P x

  and `Seam/FrozenChannelSeam` discharges the non-negativity side condition, leaving `hagree` as an
  open obligation of the frozen program.  But `hagree` is `∃`-shaped in practice — a caller must
  produce a set `Bad` AND prove pointwise equality off it — and `ApproxPrepGoodSet` proves that the
  one tool that looked like it could supply such a set (a `pmDist`/deviation bound) provably cannot,
  at any strength.

  ## The observation

  Take `Bad` to be the DISAGREEMENT SET itself.  Then `BandAgreesOffBad` holds by construction, and
  **all** the content lands in one scalar: the reference's mass on the good outcomes where the two
  distributions actually differ.

  That is not a trick that hides the problem — §2 proves the resulting bound **UNCONDITIONALLY**,
  with no agreement hypothesis anywhere in its statement:

      (∑ x ∈ Good, Q x) − disagreementMass P Q Good  ≤  ∑ x ∈ Good, P x        (given `0 ≤ P`)

  The proof is a two-way `Finset` split: on the part of `Good` where `P = Q` the masses are equal, and
  on the rest `P ≥ 0`.  Nothing else is used.

  ⇒ **The seam is now a single named quantity to bound**, not a hypothesis to invent.  §5 restates the
  frozen-program capstone with `hagree` deleted from its hypotheses.

  ## ⚠ WHAT THIS DOES AND DOES NOT DO — read before quoting

  It does NOT bound `disagreementMass`.  It proves that bounding it is the ONLY thing left on the
  seam side, and that the bound obtained is SHARP (§3: no smaller loss is valid, exhibited).  A
  reduction to one scalar is progress precisely because the scalar is a physical quantity — the Born
  mass the welded oracle's truncation and carried seed move onto good outcomes — rather than an
  existential over sets.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.FrozenChannelSeam
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam (progBandDist RecordBandGoodMass)
open FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeamApprox (BandAgreesOffBad)
open FormalRV.Shor.ProgramAdapters.GE2021FrozenChannelSeam
  (ge2021FrozenChannel ge2021_progBandDist_nonneg)

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

/-! ## §1. THE ONE SCALAR -/

open Classical in
/-- **The DISAGREEMENT MASS** — the reference's Born mass on the good outcomes where the program's
    band distribution and the reference actually differ.

⇒ This is the entire remaining seam obligation.  It is a quantity, not a hypothesis about a set. -/
def disagreementMass {k : Nat} (P Q : Fin (2 ^ k) → ℝ) (Good : Finset (Fin (2 ^ k))) : ℝ :=
  ∑ x ∈ Good.filter (fun x => P x ≠ Q x), Q x

/-! ## §2. ★★★★★ THE UNCONDITIONAL TRANSFER -/

/-- **★★★★★★ THE GOOD-MASS BOUND TRANSFERS WITH NO AGREEMENT HYPOTHESIS AT ALL.**

For every pair of distributions with `P` non-negative,

    (∑ x ∈ Good, Q x) − disagreementMass P Q Good  ≤  ∑ x ∈ Good, P x .

Split `Good` by whether `P x = Q x`.  On the agreeing part the two sums are literally equal; on the
disagreeing part `P ≥ 0`, and the reference's mass there is exactly `disagreementMass`.

⇒ The seam no longer needs a bad set to be exhibited.  Compare
`RecordBandSeamApprox.goodMass_ge_of_bandAgreesOffBad`, which needs `Bad` and `hagree`; §3 shows this
one subsumes it. -/
theorem goodMass_ge_sub_disagreement {k : Nat} (P Q : Fin (2 ^ k) → ℝ)
    (Good : Finset (Fin (2 ^ k))) (hPnn : ∀ x, 0 ≤ P x) :
    (∑ x ∈ Good, Q x) - disagreementMass P Q Good ≤ ∑ x ∈ Good, P x := by
  classical
  have hsplitP := Finset.sum_filter_add_sum_filter_not Good (fun x => P x ≠ Q x) P
  have hsplitQ := Finset.sum_filter_add_sum_filter_not Good (fun x => P x ≠ Q x) Q
  -- where they do NOT disagree, they agree — pointwise, hence summand-wise
  have hagree : ∑ x ∈ Good.filter (fun x => ¬ (P x ≠ Q x)), P x
      = ∑ x ∈ Good.filter (fun x => ¬ (P x ≠ Q x)), Q x :=
    Finset.sum_congr rfl (fun x hx => not_not.mp (Finset.mem_filter.mp hx).2)
  have hPd : 0 ≤ ∑ x ∈ Good.filter (fun x => P x ≠ Q x), P x :=
    Finset.sum_nonneg (fun x _ => hPnn x)
  show (∑ x ∈ Good, Q x) - (∑ x ∈ Good.filter (fun x => P x ≠ Q x), Q x)
      ≤ ∑ x ∈ Good, P x
  linarith

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.goodMass_ge_sub_disagreement

/-- **…and with a floor on the reference and a bound on the disagreement, the explicit `r − δ`.** -/
theorem goodMass_ge_of_disagreement_le {k : Nat} (P Q : Fin (2 ^ k) → ℝ)
    (Good : Finset (Fin (2 ^ k))) (hPnn : ∀ x, 0 ≤ P x) (r δ : ℝ)
    (hQ : r ≤ ∑ x ∈ Good, Q x) (hdis : disagreementMass P Q Good ≤ δ) :
    r - δ ≤ ∑ x ∈ Good, P x := by
  have := goodMass_ge_sub_disagreement P Q Good hPnn
  linarith

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.goodMass_ge_of_disagreement_le

/-! ## §3. IT SUBSUMES THE BAD-SET FORM, AND THE LOSS IS SHARP -/

/-- **★★★★ THE DISAGREEMENT SET IS A LEGITIMATE BAD SET** — `BandAgreesOffBad` holds at it by
    construction.

⇒ Every consumer written against `RecordBandSeamApprox`'s interface can be fed by §2 without
inventing a set: take `Bad := the disagreement set`. -/
theorem bandAgreesOffBad_at_disagreement_set {k : Nat} (P Q : Fin (2 ^ k) → ℝ) :
    BandAgreesOffBad P Q (Finset.univ.filter (fun x => P x ≠ Q x)) := by
  classical
  intro x hx
  by_contra hne
  exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.bandAgreesOffBad_at_disagreement_set

/-- ⚠★★★★★ **THE LOSS IS SHARP — it cannot be replaced by anything smaller.**

Witness: `P = 0`, `Q = 1`, `Good = univ`.  Every outcome disagrees, so `disagreementMass = ∑ Good Q`
and the bound reads `∑ Q − ∑ Q ≤ 0`, met with EQUALITY.  So no strictly smaller loss is valid in
general.

⇒ §2 is not a weak sufficient condition that could be improved by a cleverer argument; the
disagreement mass is exactly what the seam costs. -/
theorem disagreement_loss_is_attained :
    ∃ (P Q : Fin (2 ^ 1) → ℝ) (Good : Finset (Fin (2 ^ 1))),
      (∀ x, 0 ≤ P x)
      ∧ (∑ x ∈ Good, Q x) - disagreementMass P Q Good = ∑ x ∈ Good, P x := by
  classical
  refine ⟨(fun _ => 0), (fun _ => 1), Finset.univ, fun _ => le_refl 0, ?_⟩
  have hfil : (Finset.univ.filter (fun x : Fin (2 ^ 1) => (0 : ℝ) ≠ (1 : ℝ)))
      = (Finset.univ : Finset (Fin (2 ^ 1))) :=
    Finset.filter_true_of_mem (fun _ _ => by norm_num)
  unfold disagreementMass
  rw [hfil]
  simp

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.disagreement_loss_is_attained

/-! ## §4. ★★★★★ AT THE FROZEN PROGRAM — `hPnn` DISCHARGED, `hagree` GONE -/

/-- **★★★★★ THE SEAM AT THE FROZEN GE2021 PROGRAM, AS ONE SCALAR BOUND.**

`RecordBandGoodMass` at the frozen program's own channel, from
* `hQ` — the reference clears the floor `r` on `Good`;
* `hdis` — the disagreement mass is at most `δ`.

No agreement hypothesis, and no non-negativity hypothesis: the first is eliminated by §2, the second
is discharged by `FrozenChannelSeam.ge2021_progBandDist_nonneg` (hence by `c_eval_posSemidef`). -/
theorem ge2021_recordBandGoodMass_of_disagreement_le
    (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hfit : 500 + 6 ≤ dim) (rho : DensityMat dim) (hrho : rho.PosSemidef)
    (Good : Finset (Fin (2 ^ 6))) (Q : Fin (2 ^ 6) → ℝ) (r δ : ℝ)
    (hQ : r ≤ ∑ x ∈ Good, Q x)
    (hdis : disagreementMass (progBandDist (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho)
      Q Good ≤ δ) :
    RecordBandGoodMass (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho Good (r - δ) :=
  goodMass_ge_of_disagreement_le _ Q Good
    (fun x => ge2021_progBandDist_nonneg dim aenv env off hfit rho hrho x) r δ hQ hdis

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.ge2021_recordBandGoodMass_of_disagreement_le

/-! ## §5. ★★★★★★ THE CAPSTONE, WITH THE AGREEMENT HYPOTHESIS DELETED -/

/-- **★★★★★★ ROUTE B ON THE FROZEN PROGRAM — seam side reduced to ONE SCALAR.**

Identical to `FrozenChannelSeam.ge2021_frozen_program_record_band_success` except that its `Bad` and
`hagree` are gone: the only seam input is `hdis`, a bound on the disagreement mass.

Remaining open inputs, complete list: `EHNoWrap` + five well-formedness facts (the number theory),
`hper` (the physics), `hQ` (the reference's floor) and `hdis` (the disagreement mass). -/
theorem ge2021_frozen_program_success_of_disagreement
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
    (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hfit : 500 + 6 ≤ dim) (rho : DensityMat dim) (hrho : rho.PosSemidef)
    (Good : Finset (Fin (2 ^ 6))) (Q : Fin (2 ^ 6) → ℝ) (δ : ℝ)
    (hQ : FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.recycledRealGoodMass
        S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd + δ ≤ ∑ x ∈ Good, Q x)
    (hdis : disagreementMass (progBandDist (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho)
      Q Good ≤ δ) :
    (1 / 8 : ℝ)
      - FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.ehWindowError S wEmax wMmax cm rest
      ≤ ∑ x ∈ Good, progBandDist (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho x := by
  have hseam := ge2021_recordBandGoodMass_of_disagreement_le dim aenv env off hfit rho hrho Good Q
    (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.recycledRealGoodMass
      S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd + δ) δ hQ hdis
  rw [add_sub_cancel_right] at hseam
  exact FormalRV.Shor.ProgramAdapters.GE2021RouteBCapstone.ge2021_program_record_band_success
    S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hnw hwEmax hwEM hb1 hwMmax hbits hdvd hper
    (ge2021FrozenChannel dim aenv env off) 500 6 hfit rho Good hseam

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.ge2021_frozen_program_success_of_disagreement

/-! ## §6. ⚠ CONTROLS -/

/-- ⚠★★★★★ **THE DISAGREEMENT MASS IS NOT AUTOMATICALLY SMALL** — it can be the entire good mass.

Witness: the program puts zero everywhere while the reference puts `1` on each good outcome.

⇒ `hdis` is a genuine obligation, not bookkeeping; §5 is a REDUCTION of the seam to one scalar, not a
discharge of it.  Stated so nobody quotes §5 as "the seam is closed". -/
theorem disagreementMass_can_be_the_whole_good_mass :
    ∃ (P Q : Fin (2 ^ 1) → ℝ) (Good : Finset (Fin (2 ^ 1))),
      disagreementMass P Q Good = ∑ x ∈ Good, Q x := by
  classical
  refine ⟨(fun _ => 0), (fun _ => 1), Finset.univ, ?_⟩
  have hfil : (Finset.univ.filter (fun x : Fin (2 ^ 1) => (0 : ℝ) ≠ (1 : ℝ)))
      = (Finset.univ : Finset (Fin (2 ^ 1))) :=
    Finset.filter_true_of_mem (fun _ _ => by norm_num)
  unfold disagreementMass
  rw [hfil]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.disagreementMass_can_be_the_whole_good_mass

/-- ★★★ **AND IT VANISHES EXACTLY WHEN THE TWO AGREE ON `Good`** — so §2 degenerates to equality of
    good masses in the exact case, and nothing regresses. -/
theorem disagreementMass_eq_zero_of_agree {k : Nat} (P Q : Fin (2 ^ k) → ℝ)
    (Good : Finset (Fin (2 ^ k))) (h : ∀ x ∈ Good, P x = Q x) :
    disagreementMass P Q Good = 0 := by
  classical
  unfold disagreementMass
  have hempty : Good.filter (fun x => P x ≠ Q x) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun {x} hx => by simpa using h x hx)
  rw [hempty, Finset.sum_empty]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement.disagreementMass_eq_zero_of_agree

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamDisagreement
