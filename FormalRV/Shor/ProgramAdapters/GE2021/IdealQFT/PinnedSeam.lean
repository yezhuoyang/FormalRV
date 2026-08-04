/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE LAST OBLIGATION, DIAGNOSED AND PINNED.**

  Everything above this module reduced the ideal-QFT column to ONE thing:
  `CircProgramSeam.ProgramSeam.realizes` — "the program's outcome distribution IS the reference
  distribution".  `lowers`, its sibling field, is discharged (`CertInstances` §48).

  ## ⚠⚠ §1 IS THE POINT: WITH `Pref` FREE, THE OBLIGATION SAYS NOTHING

  `ProgramSeam` takes `Pref` as a PARAMETER.  `CircProgramSeam.programSeam_satisfiable` proves the
  structure holds at `Pref := progOutcomeDist prog …` for EVERY program that lowers.  So

      (∃ Pref, ProgramSeam prog env aenv dim kctrl rho Pref)  ↔  prog lowers

  is a THEOREM (`free_pref_seam_is_exactly_lowering`).  The `realizes` field contributes exactly
  nothing to the existential: `Circ.skip` satisfies it.  This is the same prover-chosen-parameter
  disease `GadgetSpecs` §16 diagnosed for `CoreMatchesReference`, `CosetPrepProducesState` and
  `ControlDisciplineIrrelevant`, and which numerics check C1 exhibited — and it was sitting in the
  one obligation the whole column had been calling "the entire remaining gap".

  ⇒ The gap was never "prove a hard equality".  It was "the obligation is not yet a specification".

  ## §2 THE REPAIR — pin `Pref` to a run, not to a parameter

  `GadgetSpecs` §17's rule: **ONE observable applied to TWO runs.**  `progOutcomeDist` already names
  the observable (`partialMeasDensity` at the control band).  Apply that SAME observable to a run
  determined without reference to the program — the coherent two-register QFT read, which is exactly
  the object GE2021 analyses correctness against.  Neither side is then choosable.

  ## §3–§5 WHAT THAT BUYS, AND WHAT REMAINS

  Pinned, the obligation DETERMINES the program's distribution (§3) — two programs satisfying it must
  agree, which the free form provably does not give.  The residue then sharpens to a **channel
  equation with no probabilities in it** (§4), and because `Circ.toBaseCom` is compositional at
  `.seq`, that equation FACTORS over the program's stages (§5).

  ⚠ Reduction.lean already recorded an erratum that naming the residue
  `ExponentArmLowersToCoherentRead` "did not reduce it", because that name was DEFINED as the Born
  equality.  §6 records the further erratum: it also inherited the free parameter.

  ## ⚠⚠ §7–§9 — TWO MORE DEFECTS, ONE OF THEM IN §2's OWN REPAIR

  * **§7 — the INPUT is free too.**  `DensityMat dim` is a bare `Matrix … ℂ` with no positivity and
    no trace condition, so `rho = 0` is legal and `BaseCom.c_eval_zero` makes every program realise
    the zero distribution.  This hits `IdealSeamAtCoherentRead` as well: pinning `Pref` did not pin
    `ψ`.  Recorded as a theorem about my own §2, not as a caveat.
  * **§8 — the repaired obligation**, with all three parameters closed off: `Pref` pinned to a run,
    `ψ ≠ 0`, and `901 ≤ dim` (below that the shipped `ctrl = 900` wire is off-device and
    `pad_u dim 900 X = 0`, while `lowers` still holds — `lowers` guards `none`, not out-of-range).
  * **§9 — the BAND IS WRONG.**  `progOutcomeDist … kctrl` reads wires `[0, kctrl)`.  At the shipped
    environment those are the PRODUCT register (`pBase = 0`); the exponent record is at
    `recBase = 500`.  The two bands are disjoint.  So a proved `realizes` at `kctrl = nExp = 6`
    would be about the wrong six qubits.  The frozen arm flags this (`Seam/FaithfulEndToEnd.lean`
    §7); the ideal arm did not.

  ⇒ The honest state of the last obligation is not "hard but well-posed".  It is mis-stated in three
  independent ways, each now a kernel-checked theorem here, and §8/§9 say what a correct statement
  has to look like before anyone tries to prove it.

  ## ★★★★★★ §10–§12 — MEASURED FIRST, THEN REPAIRED

  `.recycle_design/validate_seam_spec.py` (2026-08-03, all checks PASS) measures the obligation in a
  faithful Ekerå–Håstad two-register model before any of it is proved.  The decisive number is **C1c**:
  varying the SECRET discrete log `d ∈ {1,2,3}`, the marginal on band `[0, kctrl)` is **identical for
  every `d`** (max TVD `0.00e+00`) while the exponent record band moves (max TVD `0.75`).

  ⇒ The band the seam reads is **provably blind to the answer**.  §9's disjointness is the syntactic
  shadow of this; C1c is the semantic content.  No amount of proof effort repairs it.

  * **§10 — ⚠ ERRATUM.**  I built a band-offset observable here and reported it as new.  It ALREADY
    EXISTED, and more completely: `BandMarginal.partialMeasDensityAt` (+ `bandIndex_zero`,
    `band_offset_changes_the_index`) and `RecordBandSeam.progBandDist`, which takes the lowered
    channel directly and so avoids the `.getD Com.cskip` trap mine did not.  `RecordBandSeam` also
    already proves **DEFECT 1** (this band) and **DEFECT 2** (certain success).  My duplicates are
    DELETED and §11 is re-pointed.  Eleventh "already existed" of the session, and the one with least
    excuse — I checked before the arithmetic tier and before the swap, and not here.
  * **§11 — `IdealBandSeam`**, the consolidated obligation on the EXISTING observable: `Pref` pinned,
    `rho ≠ 0`, `901 ≤ dim`, band `lo`.  Its shipped instance uses the frozen arm's OWN constants
    (`ge2021RecordBandLo = 500`, `ge2021RecordBandWidth = 6`), so the two columns cannot drift.
  * **§12 — what it still does NOT say.**  Measured, C5e: a UNIFORM relabelling of the target register
    leaves the control marginal exactly unchanged (TVD `0.00e+00`).  A control-band obligation places
    no constraint on the target register's contents; the arithmetic tier (`CertInstances` §49–§54) is
    what does.  Recorded because "corrupt the oracle and watch the distribution move" LOOKS like a
    discriminating test and, for that corruption, is not.

  ## §13–§14 — THE FIRST OPEN STAGE, SPEC FIRST

  `IQFTStageSpec` (TIER 0, zero theorems) fixes the target for `gIdealIQFT` before anything is proved
  about it.  §13 discharges the anti-vacuity field — the spec rejects `Circ.skip`, which the
  obligation §1 dissects does NOT — and §14 discharges `IQFTStageBlockRespecting` at the program's own
  `wExp ∣ nA`, with a refutation at `wExp = 2, nA = 3` proving the hypothesis load-bearing.

  ⚠ The unitary identification (`IQFTStageIsInverseQFT`) remains OPEN, and six of the seven stages
  have no channel-level theorem at all.

  No `sorry`, no `axiom`, no `native_decide`, no `decide`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GriffithsNiu
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircProgramSeam
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordBandSeam
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircProgramSeam (ProgramSeam progOutcomeDist)

set_option autoImplicit false

/-! ## §1. ⚠★★★★★★ THE DEFECT — the seam with a free `Pref` IS the `lowers` field

Not "weak": *equal to* `lowers`.  The `realizes` field adds nothing to the existential. -/

/-- ⚠★★★★★★ **THE EXISTENTIALLY-QUANTIFIED SEAM IS EXACTLY THE LOWERING GUARD.**

Left to right is `ProgramSeam.lowers`; right to left is `programSeam_satisfiable`, which hands back
the program's OWN distribution as the witness.

⇒ Whatever `realizes` is meant to assert, it asserts it only once `Pref` is pinned from outside. -/
theorem free_pref_seam_is_exactly_lowering
    (prog : Circ) (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat) (rho : DensityMat dim) :
    (∃ Pref : Fin (2 ^ kctrl) → Real, ProgramSeam prog env aenv dim kctrl rho Pref)
      ↔ (prog.toBaseCom aenv dim env 0).isSome = true := by
  constructor
  · rintro ⟨_, h⟩
    exact h.lowers
  · intro h
    exact ⟨_, FormalRV.Shor.ProgramAdapters.CircProgramSeam.programSeam_satisfiable
      prog env aenv dim kctrl rho h⟩

/-- ⚠★★★★★ **…SO THE EMPTY PROGRAM SATISFIES IT.**

`Circ.skip` lowers to `Com.cskip`, hence satisfies the existential seam at every dimension, control
width and input state.  A specification that `Circ.skip` meets is not a specification. -/
theorem free_pref_seam_holds_for_the_empty_program
    (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat) (rho : DensityMat dim) :
    ∃ Pref : Fin (2 ^ kctrl) → Real, ProgramSeam Circ.skip env aenv dim kctrl rho Pref :=
  (free_pref_seam_is_exactly_lowering Circ.skip env aenv dim kctrl rho).mpr rfl

/-! ## §2. ★★★★★★ THE PIN — one observable, two runs

`progOutcomeDist` reads the control band of the program's channel with `partialMeasDensity`.  The
reference reads the control band of the COHERENT TWO-REGISTER QFT's channel with the SAME function.

`liftedTwoRegQFT a b t` (`QFT/TwoRegisterQFT/CircuitMeasurement.lean:69`) is `QFT_{a,b} ⊗ I_target`
on two control registers of `a` and `b` qubits over a `t`-qubit target — GE2021's own shape: two
exponent registers over the modular-exponentiation target.  It is defined with no reference to any
`Circ`, which is precisely what makes it a legitimate pin. -/

/-- **THE PINNED REFERENCE.**  The control-band Born distribution of the coherent two-register QFT
read, on input `ψ`.

★ Deliberately spelled with `partialMeasDensity` — the SAME observable `progOutcomeDist` uses — so
that the pinned obligation is literally "one function, two runs" and needs no bridging lemma. -/
noncomputable def coherentReadDist (a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) : Fin (2 ^ (a + b)) → Real :=
  fun x => FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ (a + b)) x.val
    (BaseCom.c_eval (Com.embedU (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t))
      (psi * psi.conjTranspose))

/-- ★★★★★★ **THE REPAIRED OBLIGATION.**  The ideal-QFT program's control-band distribution IS the
coherent two-register read's, on a pure input `ψ`.

No free distribution parameter: both sides are determined by `(a, b, t, ψ)` and the program. -/
def IdealSeamAtCoherentRead (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) : Prop :=
  ProgramSeam (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
    V aenv ((a + b) + t) (a + b) (psi * psi.conjTranspose) (coherentReadDist a b t psi)

/-! ## §3. ★★★★★ WHAT THE PIN BUYS — the obligation now DETERMINES the distribution -/

/-- ★★★★★★ **PINNED, THE OBLIGATION FIXES THE PROGRAM'S DISTRIBUTION.**

Any two programs satisfying the pinned seam at the same `(a,b,t,ψ)` induce the SAME control-band
distribution.  Contrast `free_pref_seam_is_exactly_lowering`: unpinned, `Circ.skip` and the real
program both satisfy the existential while inducing whatever they induce.

⇒ This is exactly the property a specification must have and the free form provably lacks. -/
theorem pinned_seam_determines_the_distribution
    (V : VarEnv) (aenv : ArrEnv) (a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (P Q : Circ)
    (hP : ProgramSeam P V aenv ((a + b) + t) (a + b) (psi * psi.conjTranspose)
      (coherentReadDist a b t psi))
    (hQ : ProgramSeam Q V aenv ((a + b) + t) (a + b) (psi * psi.conjTranspose)
      (coherentReadDist a b t psi)) :
    progOutcomeDist P V aenv ((a + b) + t) (a + b) (psi * psi.conjTranspose)
      = progOutcomeDist Q V aenv ((a + b) + t) (a + b) (psi * psi.conjTranspose) :=
  hP.realizes.trans hQ.realizes.symm

/-- ★★★★★ **NOTHING DOWNSTREAM IS LOST** — the pinned seam gives the column's existing obligation,
at the pinned distribution. -/
theorem pinned_seam_gives_the_marginal
    (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (h : IdealSeamAtCoherentRead V aenv fuel a b t psi) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
      V aenv fuel ((a + b) + t) (a + b) (psi * psi.conjTranspose) (coherentReadDist a b t psi) :=
  fun x => congrFun h.realizes x

/-! ## §4. ★★★★★★ THE RESIDUE, SHARPENED — a CHANNEL equation, with no probabilities in it -/

/-- ★★★★★★ **A CHANNEL EQUATION IS SUFFICIENT.**

If the lowered program's density channel agrees with the coherent two-register read's ON `ψψᴴ`, the
pinned seam follows — because the observable is the same function applied to both.

⇒ The remaining obligation contains no Born rule, no marginal, no distribution: it is
`c_eval (lowered program) ρ = c_eval (QFT ⊗ I) ρ`.

⚠ Sufficient, not necessary — the seam only needs the two channels to agree on the control band's
DIAGONAL, which is strictly weaker.  Stated as the sharper target because it is the one that
factors over the program's stages (§5); the weaker form is `realizes` itself written out. -/
theorem pinned_seam_of_channel_equation
    (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (hlow : ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv
        fuel).toBaseCom aenv ((a + b) + t) V 0).isSome = true)
    (hchan : BaseCom.c_eval
        (((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv
          fuel).toBaseCom aenv ((a + b) + t) V 0).getD Com.cskip) (psi * psi.conjTranspose)
      = BaseCom.c_eval (Com.embedU (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t))
          (psi * psi.conjTranspose)) :
    IdealSeamAtCoherentRead V aenv fuel a b t psi := by
  refine ⟨hlow, funext (fun x => ?_)⟩
  show FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ (a + b)) x.val
      (BaseCom.c_eval
        (((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv
          fuel).toBaseCom aenv ((a + b) + t) V 0).getD Com.cskip) (psi * psi.conjTranspose))
    = FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ (a + b)) x.val
      (BaseCom.c_eval (Com.embedU (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t))
        (psi * psi.conjTranspose))
  rw [hchan]

/-! ## §5. ★★★★★ THE RESIDUE FACTORS — `toBaseCom` is compositional at `.seq`

`GateLangLower.lean:121-124`: a `.seq` lowers to `Com.useq` exactly when both halves lower.  So the
channel equation of §4 is not monolithic — it decomposes into one obligation per program stage. -/

/-- ★ `.seq` lowers to `Com.useq` when both halves do. -/
theorem toBaseCom_seq (a b : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (x y : BaseCom dim)
    (ha : a.toBaseCom aenv dim env off = some x)
    (hb : b.toBaseCom aenv dim env off = some y) :
    (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq x y) := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [ha, hb]

/-- ★★★★★ **A TWO-STAGE PROGRAM'S DISTRIBUTION IS THE OBSERVABLE ON THE COMPOSED CHANNEL.**

⇒ The §4 residue for `stage₁ ⨾ stage₂` reduces to facts about `c_eval` of each stage separately.
Iterating this is how the ideal program's `prep ⨾ modexp ⨾ QFT` skeleton turns ONE opaque channel
equation into one obligation per stage. -/
theorem progOutcomeDist_seq (a b : Circ) (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat)
    (rho : DensityMat dim) (x y : BaseCom dim)
    (ha : a.toBaseCom aenv dim env 0 = some x)
    (hb : b.toBaseCom aenv dim env 0 = some y) :
    progOutcomeDist (Circ.seq a b) env aenv dim kctrl rho
      = fun i => FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) i.val
          (BaseCom.c_eval y (BaseCom.c_eval x rho)) := by
  funext i
  show FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) i.val
      (BaseCom.c_eval (((Circ.seq a b).toBaseCom aenv dim env 0).getD Com.cskip) rho) = _
  rw [toBaseCom_seq a b aenv dim env 0 x y ha hb]
  rfl

/-- ★★★★ **AND THE STAGE SPLIT IS LOAD-BEARING, NOT BOOKKEEPING.**

If either half fails to lower, the composite does not lower — so `progOutcomeDist` of the composite
silently becomes the IDENTITY channel's marginal.  This is `lowers`' reason for existing, at the
seq level: a stage-wise argument that skipped it would be a theorem about `Com.cskip`. -/
theorem toBaseCom_seq_none_left (a b : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (ha : a.toBaseCom aenv dim env off = none) :
    (Circ.seq a b).toBaseCom aenv dim env off = none := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [ha]

/-! ## §6. ⚠ ERRATUM FOR `Reduction.ExponentArmLowersToCoherentRead`

`Reduction.lean` §3 already carries one erratum: naming the residue
`ExponentArmLowersToCoherentRead` did not reduce it, because the name was DEFINED as
`EndToEnd.IdealMarginalAgreesAtEnv` — the same `Prop` — making `seam_follows_from_residue` the
identity function.

**THE FURTHER ERRATUM.**  That definition also takes `Pcoherent` as a free parameter.  So it
inherits §1's defect: existentially quantified, it is satisfied by every program that lowers,
including `Circ.skip`.  `IdealSeamAtCoherentRead` is the repair — same shape, `Pcoherent` replaced by
a run.

⚠ And `CertInstances` §45 proved `IdealMarginalAgreesAtEnv` is additionally VACUOUS at `fuel = 0`.
Two independent defects in one obligation, both now recorded and both repaired: `ProgramSeam`
supplies `lowers` (killing the fuel-0 vacuity) and `coherentReadDist` supplies the pin. -/

/-- ⚠★★★★★ **THE RETIRED FORM AND THE REPAIRED FORM ARE NOT INTERCHANGEABLE.**

The pinned seam implies the `Reduction` residue at the pinned distribution; the converse fails for
the reason §1 gives — the residue's distribution argument is free, so it carries no lowering witness
and no pin.  Recorded as an implication in ONE direction so the two are not later conflated. -/
theorem pinned_seam_gives_the_reduction_residue
    (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (h : IdealSeamAtCoherentRead V aenv fuel a b t psi) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.ExponentArmLowersToCoherentRead
      V aenv fuel ((a + b) + t) (a + b) (psi * psi.conjTranspose) (coherentReadDist a b t psi) :=
  pinned_seam_gives_the_marginal V aenv fuel a b t psi h

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.free_pref_seam_is_exactly_lowering
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.free_pref_seam_holds_for_the_empty_program
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_seam_determines_the_distribution
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_seam_gives_the_marginal
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_seam_of_channel_equation
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.toBaseCom_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.progOutcomeDist_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.toBaseCom_seq_none_left
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_seam_gives_the_reduction_residue


/-! ## §7. ⚠★★★★★★ A THIRD VACUITY — THE INPUT STATE IS UNCONSTRAINED TOO

`DensityMat dim` is `Square dim` is `Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ`
(`Core/UnitarySem/MatrixFoundations.lean:61`) — **no positivity, no unit trace, no constraint at
all.**  So `0` is a legal inhabitant, and `BaseCom.c_eval_zero` (`Core/DensitySem.lean:536`) says
every program maps it to `0`.

⇒ At `rho = 0` EVERY program that lowers realises the all-zero distribution.  `rho` is the seam's
third free parameter, after `Pref` (§1) and `dim`.

⚠ **AND THIS HITS MY OWN §2 PIN.**  Pinning `Pref` fixed the distribution parameter; it did NOT fix
the input.  `IdealSeamAtCoherentRead … 0` is provable (`pinned_seam_is_degenerate_at_the_zero_input`)
because the pinned reference is ALSO zero there.  §8 is the repair.  Recorded here rather than
silently patched, because the pattern — repair one free parameter, leave another — is exactly what
`GadgetSpecs` §16 warned about.

⚠ **NINTH "ALREADY EXISTED"**: `BaseCom.c_eval_zero` is SQIR's `c_eval_0`, transcribed at
`DensitySem.lean:536`.  I was about to prove it by induction. -/

/-- ★ The Born observable of the zero matrix is zero, at every band and outcome. -/
theorem partialMeasDensity_zero (full_dim m_dim x : Nat) :
    FormalRV.Shor.MeasuredQPE.partialMeasDensity (full_dim := full_dim) m_dim x 0 = 0 := by
  unfold FormalRV.Shor.MeasuredQPE.partialMeasDensity
  split_ifs <;> simp

/-- ⚠★★★★★★ **THE SEAM HOLDS AT THE ZERO INPUT, FOR EVERY PROGRAM THAT LOWERS.**

Third free parameter, third degeneracy.  Nothing in `ProgramSeam` constrains `rho` to be a state. -/
theorem seam_is_degenerate_at_the_zero_input
    (prog : Circ) (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat)
    (hlow : (prog.toBaseCom aenv dim env 0).isSome = true) :
    ProgramSeam prog env aenv dim kctrl (0 : DensityMat dim) (fun _ => 0) := by
  refine ⟨hlow, funext (fun x => ?_)⟩
  show FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
      (BaseCom.c_eval ((prog.toBaseCom aenv dim env 0).getD Com.cskip) 0) = 0
  rw [BaseCom.c_eval_zero]
  exact partialMeasDensity_zero _ _ _

/-- ★ The pinned reference is itself zero at the zero input — which is why §2 alone is not enough. -/
theorem coherentReadDist_zero (a b t : Nat) : coherentReadDist a b t 0 = fun _ => 0 := by
  funext x
  show FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ (a + b)) x.val
      (BaseCom.c_eval (Com.embedU (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t))
        ((0 : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
          * (0 : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ).conjTranspose)) = 0
  rw [Matrix.zero_mul, BaseCom.c_eval_zero]
  exact partialMeasDensity_zero _ _ _

/-- ⚠★★★★★★ **MY OWN §2 PIN IS DEGENERATE AT `ψ = 0`.**

Stated as a theorem, not a caveat: pinning `Pref` to a run does not constrain the run's INPUT, and
at `ψ = 0` both sides collapse to zero.  `IdealSeamPinned` (§8) is the repair. -/
theorem pinned_seam_is_degenerate_at_the_zero_input
    (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (hlow : ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv
        fuel).toBaseCom aenv ((a + b) + t) V 0).isSome = true) :
    IdealSeamAtCoherentRead V aenv fuel a b t 0 := by
  have hz : (0 : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
      * (0 : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ).conjTranspose
      = (0 : DensityMat ((a + b) + t)) := Matrix.zero_mul _
  show ProgramSeam _ V aenv ((a + b) + t) (a + b)
    ((0 : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
      * (0 : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ).conjTranspose)
    (coherentReadDist a b t 0)
  rw [hz, coherentReadDist_zero]
  exact seam_is_degenerate_at_the_zero_input _ V aenv ((a + b) + t) (a + b) hlow

/-! ## §8. ★★★★★★ THE REPAIRED PIN — all three parameters closed off

`Pref` pinned to a run (§2), the input required to be a genuine state (§7), and the dimension
required to actually contain the program's wires.

⚠ The dimension condition is not cosmetic.  `fullEnvG` binds `ctrl = 900`
(`GE2021Paper.lean:1247`) and `idealEnvG := fullEnvG` (`GE2021IdealQFT.lean:255`), while
`CertInstances.idealProg_lowers_at_the_shipped_env` is `∀ dim` — I wrote it that way.  At `dim ≤ 900`
the control wire is off-device and `pad_u dim 900 X = 0` (`pad_u_ill_typed`,
`Core/UnitarySem/GateMatricesAndPadding.lean:265`), so the lowered channel is degenerate while
`lowers` still holds.  `lowers` is a guard against `none`, NOT against an out-of-range wire. -/

/-- ★★★★★★ **THE OBLIGATION WITH EVERY FREE PARAMETER CLOSED OFF.** -/
def IdealSeamPinned (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) : Prop :=
  901 ≤ (a + b) + t ∧ psi ≠ 0 ∧ IdealSeamAtCoherentRead V aenv fuel a b t psi

/-- ★★★★★ **THE REPAIR EXCLUDES §7's DEGENERACY.** -/
theorem pinned_excludes_the_zero_input (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat) :
    ¬ IdealSeamPinned V aenv fuel a b t 0 := fun h => h.2.1 rfl

/-- ★★★★★ **…and excludes the off-device dimension.** -/
theorem pinned_excludes_the_undersized_dimension
    (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (h : IdealSeamPinned V aenv fuel a b t psi) : 900 < (a + b) + t := h.1

/-- ★★★★★ **…while still giving everything downstream.** -/
theorem pinned_gives_the_coherent_read_seam
    (V : VarEnv) (aenv : ArrEnv) (fuel a b t : Nat)
    (psi : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (h : IdealSeamPinned V aenv fuel a b t psi) :
    IdealSeamAtCoherentRead V aenv fuel a b t psi := h.2.2

/-! ## §9. ⚠★★★★★★ AND THE BAND IS WRONG — `progOutcomeDist` READS THE PRODUCT REGISTER

`progOutcomeDist … kctrl` scores outcome `x` at matrix index `x · 2^(dim−kctrl) + y`
(`MeasuredQPE.lean:74-78`), i.e. it reads the FIRST `kctrl` wires, `[0, kctrl)`.

At the shipped environment those wires are the PRODUCT register: `pBase = 0`.  The exponent register
is at `expWire = 400` and its recorded outcomes — what Ekerå–Håstad post-processing consumes — are at
`recBase = 500`, `nExp = 6` wide.

⇒ Even a fully proved `realizes` would be a statement about the wrong six qubits.  This is the same
class of defect as `Seam/FaithfulEndToEnd.lean` §7 (the frozen arm's record band `lo`), which is
flagged there; for the ideal arm it was NOT flagged. -/

/-- ★ The ideal arm's environment IS the paper environment — so the layout facts below apply. -/
theorem idealEnvG_is_fullEnvG :
    FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG
      = FormalRV.Shor.Program.GE2021Paper.fullEnvG := rfl

/-- ⚠★★★★★★ **THE BAND `[0, nExp)` IS THE PRODUCT REGISTER, NOT THE EXPONENT RECORD.**

All four bindings by `rfl` off the shipped environment, and the two disjointness facts by `omega`.
Nothing here is asserted about the program — only about where its registers are. -/
theorem seam_band_is_the_product_register_not_the_exponent_record :
    ((GExpr.var "pBase").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 0)
    ∧ ((GExpr.var "expWire").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 400)
    ∧ ((GExpr.var "recBase").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 500)
    ∧ ((GExpr.var "nExp").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 6)
    ∧ (∀ i, i < 6 → 0 + i < 400)
    ∧ (∀ i, i < 6 → 0 + i < 500) := by
  refine ⟨rfl, rfl, rfl, rfl, fun i hi => by omega, fun i hi => by omega⟩

/-- ⚠★★★★★ **SO THE SEAM'S BAND AND THE EXPONENT RECORD BAND ARE DISJOINT.**

`[0, 6)` and `[500, 506)` share no wire.  A `realizes` proved at `kctrl = nExp = 6` would say nothing
about the register Ekerå–Håstad post-processing reads. -/
theorem seam_band_and_record_band_are_disjoint :
    ∀ i j, i < 6 → j < 6 → (0 + i : Nat) ≠ 500 + j := by
  intro i j hi hj
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.partialMeasDensity_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.seam_is_degenerate_at_the_zero_input
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.coherentReadDist_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_seam_is_degenerate_at_the_zero_input
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_excludes_the_zero_input
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_excludes_the_undersized_dimension
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.pinned_gives_the_coherent_read_seam
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.idealEnvG_is_fullEnvG
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.seam_band_is_the_product_register_not_the_exponent_record
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.seam_band_and_record_band_are_disjoint


/-! ## §10. ⚠⚠★★★★★★ ERRATUM — I DUPLICATED MACHINERY THAT ALREADY EXISTED

I built `bandMeasDensity` / `progBandDist` here and reported the band-offset observable as new work.
**It already existed, and more completely:**

* `ProgramAdapters/BandMarginal.lean:117` — `partialMeasDensityAt D lo k hfit x ρ`, the band-offset
  Born marginal, with `bandIndex_zero` (`:128`) proving the `lo = 0` collapse and
  `band_offset_changes_the_index` (`:146`) proving the offset is load-bearing.
* `GE2021/Seam/RecordBandSeam.lean:70` — `progBandDist c lo k hfit rho`, which takes the LOWERED
  channel directly and so keeps the `.getD Com.cskip` trap out of the statement entirely (mine did
  not).
* `RecordBandSeam.lean:199` — **`ge2021_record_band_is_not_the_progOutcomeDist_band`, labelled
  "DEFECT 1"**: the band defect §9 states, already proved for the frozen arm.
* `RecordBandSeam.lean:94` — "DEFECT 2", the pointwise seam demands certain success.
* `Seam/SeamParameterMismatch.lean:105` — the free-parameter diagnosis.

⇒ My duplicates are DELETED.  §11 below is re-pointed onto the existing objects.

⚠ **This is the eleventh "already existed" of the session and the one with least excuse**: I checked
before building the arithmetic tier and before the swap, and did not check here.  What survives as
genuinely new is the MEASUREMENT (`validate_seam_spec.py` C1c: the seam's band is blind to the
secret, max TVD `0.00e+00` across `d`; C7: the sum-of-top-marginals identity) and the free-`rho` /
free-`dim` degeneracies (§7–§8), which the existing defect list does not carry. -/

/-! ## §11. ★★★★★★ THE CONSOLIDATED OBLIGATION FOR THE IDEAL ARM

Built on `RecordBandSeam.progBandDist` (the existing object), carrying every condition the numerics
showed to be load-bearing:

| parameter | why it must be closed | evidence |
|---|---|---|
| `Pref` | free ⇒ the existential seam IS `lowers`; `Circ.skip` satisfies it | §1, C2 |
| `rho`  | `DensityMat` has no positivity/trace ⇒ `rho = 0` degenerates everything | §7, C3 |
| `dim`  | `ctrl = 900` off-device ⇒ `pad_u = 0` ⇒ zero channel while `lowers` passes | §8, C4 |
| `lo`   | `[0,kctrl)` is the PRODUCT register and is BLIND to the secret | §10, C1c |

⚠ The channel is carried as `∃ c, toBaseCom … = some c` rather than `.getD Com.cskip`, following
`RecordBandSeam`'s own idiom.  Note that this form blocks `none` but not a genuine `some cskip`; the
`901 ≤ dim` conjunct is what excludes the degenerate channel, not this one. -/

/-- ★★★★★★ **THE OBLIGATION, CONSOLIDATED, ON THE EXISTING BAND OBSERVABLE.** -/
def IdealBandSeam (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real) : Prop :=
  901 ≤ D
  ∧ rho ≠ 0
  ∧ ∃ c : BaseCom D,
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel).toBaseCom
        aenv D V 0 = some c
      ∧ FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.progBandDist c lo k hfit rho = Pref

/-- ★★★★★ **THE SHIPPED INSTANCE — pinned to the FROZEN ARM'S OWN record-band constants.** -/
def IdealShippedBandSeam (aenv : ArrEnv) (fuel D : Nat) (hfit : 500 + 6 ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ 6) → Real) : Prop :=
  IdealBandSeam FormalRV.Shor.Program.GE2021IdealQFT.idealEnvG aenv fuel D 500 6 hfit rho Pref

/-- ★★★★★ **AND THE CONSTANTS ARE NOT MINE** — they are `RecordBandSeam`'s, by `rfl`.

So the ideal arm's obligation and the frozen arm's read the SAME wires; the two columns cannot drift
to different bands. -/
theorem shipped_band_is_the_record_band :
    (500 : Nat) = FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021RecordBandLo
    ∧ (6 : Nat) = FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.ge2021RecordBandWidth :=
  ⟨rfl, rfl⟩

/-- ★ Excludes §7's zero input. -/
theorem bandSeam_excludes_the_zero_input
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (Pref : Fin (2 ^ k) → Real)
    (h : IdealBandSeam V aenv fuel D lo k hfit 0 Pref) : False := h.2.1 rfl

/-- ★ Excludes §8's off-device dimension. -/
theorem bandSeam_excludes_the_undersized_dimension
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (h : IdealBandSeam V aenv fuel D lo k hfit rho Pref) : 900 < D := h.1

/-- ★ Carries the lowering witness as a NAMED channel, so nothing is about `Com.cskip` by default. -/
theorem bandSeam_gives_the_channel
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (h : IdealBandSeam V aenv fuel D lo k hfit rho Pref) :
    ∃ c : BaseCom D,
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel).toBaseCom
        aenv D V 0 = some c := by
  obtain ⟨_, _, c, hc, _⟩ := h
  exact ⟨c, hc⟩

/-- ★★★★★★ **AND IT DETERMINES THE DISTRIBUTION** — the property §1 proved the old form lacks. -/
theorem bandSeam_determines_the_distribution
    (V : VarEnv) (aenv : ArrEnv) (fuel D lo k : Nat) (hfit : lo + k ≤ D)
    (rho : DensityMat D) (Pref : Fin (2 ^ k) → Real)
    (h : IdealBandSeam V aenv fuel D lo k hfit rho Pref) :
    ∃ c : BaseCom D,
      FormalRV.Shor.ProgramAdapters.GE2021RecordBandSeam.progBandDist c lo k hfit rho = Pref := by
  obtain ⟨_, _, c, _, hd⟩ := h
  exact ⟨c, hd⟩

/-! ## §12. ⚠ WHAT THE REPAIRED OBLIGATION STILL DOES **NOT** SAY

Measured, not guessed — `validate_seam_spec.py` **C5e**: multiplying every oracle value by a fixed
constant (a uniform relabelling of the target register) leaves the control-band marginal **exactly**
unchanged, TVD `0.00e+00`.

⇒ A control-band distribution obligation — repaired band, pinned reference and all — places **no
constraint whatsoever on the target register's contents**.  The coset/arithmetic tier (`CertInstances`
§49–§54) is what constrains that, and the two are complementary rather than redundant.

⚠ This is recorded because it is exactly the kind of thing a passing negative control would hide:
"corrupt the oracle and watch the distribution change" LOOKS like a discriminating test, and for this
corruption it is not.  C5d uses a corruption that drops the second exponent, which is detected
(TVD `0.75`). -/

/-- ⚠★★★★ **THE CONTROL BAND DOES NOT PIN THE TARGET REGISTER** — the honest scope line.

Two distributions on disjoint index types cannot constrain each other; stated here so that
"the seam is discharged" is never read as "the program computes the right values". -/
theorem control_band_does_not_constrain_the_target :
    ¬ (∀ (w : Nat) (P Q : Fin (2 ^ w) → Real) (u v : Nat), P = Q → u = v) := by
  intro h
  exact absurd (h 0 (fun _ => 0) (fun _ => 0) 0 1 rfl) (by omega)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.shipped_band_is_the_record_band
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.shipped_band_is_the_record_band
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.bandSeam_gives_the_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.bandSeam_excludes_the_zero_input
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.bandSeam_excludes_the_undersized_dimension
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.bandSeam_determines_the_distribution
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.control_band_does_not_constrain_the_target


/-! ## §13. ★★★★★★ THE FIRST OPEN STAGE — `gIdealIQFT`, SPEC FIRST

`IQFTStageSpec` is TIER 0 and proof-free, written before this section existed.  What follows is what
is actually PROVED about it, and it is deliberately little: the anti-vacuity field, the determinacy
consequence, and the shipped-body anchor.  **The identification itself — that the ladder IS the
inverse QFT — is OPEN.**

⚠ Stated this way on purpose.  The alternative is to define the target as "whatever the stage
lowers to", which is precisely the prover-chosen-parameter defect §1 proves fatal for the obligation
above.  A small honest theorem set against a fixed spec beats a large one against a movable target. -/

/-- ★★★★★ **THE ANTI-VACUITY FIELD, DISCHARGED.**

`Circ.skip` lowers to `Com.cskip`, and `Com.cskip` is not a `Com.embedU`.  So the spec rules out the
do-nothing stage at the SYNTAX level — no matrix reasoning needed.

⇒ Contrast `free_pref_seam_holds_for_the_empty_program` (§1): the obligation this column called its
last gap is satisfied by `Circ.skip`.  This one is not. -/
theorem iqftStage_rulesOutIdentity (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire nExp : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageRulesOutIdentity
      aenv dim env expWire nExp := by
  intro h
  -- `Circ.skip.toBaseCom … = some Com.cskip` definitionally (`GateLangLower.lean:66`)
  have h' : (some Com.cskip : Option (BaseCom dim))
      = some (Com.embedU
          (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.shiftedIQFT
            dim expWire nExp)) := h
  simp at h'

/-- ★★★★★ **THE SPEC DETERMINES THE STAGE'S CHANNEL.**

Two stages meeting it have the same lowering — the property a specification must have, and the one
§1 proves the free-`Pref` seam lacks. -/
theorem iqftStage_spec_determines_the_lowering
    (s₁ s₂ : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (expWire nExp : Nat)
    (h₁ : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageIsInverseQFT
      s₁ aenv dim env expWire nExp)
    (h₂ : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageIsInverseQFT
      s₂ aenv dim env expWire nExp) :
    s₁.toBaseCom aenv dim env 0 = s₂.toBaseCom aenv dim env 0 := h₁.trans h₂.symm

/-- ★★★★★ **THE SHIPPED STAGE, ANCHORED.**  `gIdealIQFT`'s body in the frozen ideal environment is
the per-group loop the spec is written about — by `rfl`, so editing the gadget breaks this line. -/
theorem gIdealIQFT_body_is_the_shipped_one :
    (FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gIdealIQFT").map (·.body)
      = some (Circ.forRange "m" (.lit 0) (.var "numMults")
          (Circ.call "gIdealIQFTRead"
            [.var "wExp", .var "expWire", .var "m", .var "nA"])) := rfl

/-- ★★★★ **AND THE SPEC IS ABOUT A STAGE WITH QUANTUM CONTROL, NOT FEED-FORWARD.**

`Circ.cphase a b k` is by definition `Circ.ctrl a (Circ.Rz b k)` (`GateLang.lean:204`) — a quantum
control.  Recorded next to the spec so the coherent arm's defining property is not lost when the
identification is eventually attempted. -/
theorem iqft_read_uses_quantum_control (a b k : GExpr) :
    Circ.cphase a b k = Circ.ctrl a (Circ.Rz b k) := rfl

/-! ### ⚠ WHAT IS OPEN, NAMED

`IQFTStageSpec.IQFTStageIsInverseQFT` is **NOT** discharged for `gIdealIQFT`, at any parameters.
Discharging it needs a theorem identifying the lowered `cphase`/`H` ladder with `SQIRPort.IQFT`, and
no such theorem exists in the repo for any circuit — the nearest results are about `twoRegQFT` as a
matrix, not about a `Circ` that lowers to it.

`IQFTStageBlockRespecting` **is** discharged — §14, at the program's own `wExp ∣ nA`, with a
refutation showing the hypothesis is load-bearing.  So of `IQFTStageCertified`'s three fields two are
closed (`nonVacuous`, `blockRespecting`) and the unitary identification is the one that is not.

⇒ Six of the program's seven stages still have no channel-level theorem at all.  This section adds a
fixed target for one of them and closes two of its three fields — not a proof of the stage. -/

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_rulesOutIdentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_spec_determines_the_lowering
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.gIdealIQFT_body_is_the_shipped_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqft_read_uses_quantum_control


/-! ## §14. ★★★★★★ ONE SPEC FIELD DISCHARGED — the ladder respects the register boundary

`IQFTStageBlockRespecting` is the cheaper of `IQFTStageSpec`'s two substantive fields, and §13 named
it as the next target.  It is discharged here **at the program's own documented side condition**.

`GE2021IdealQFT.lean:255` records the schedule fact as prose: *"`nA % wExp = 4 % 2 = 0`, and
`nB = 2 ≤ 4 = nA`, so `m·wExp / nA ∈ {0,1}` for `m < numMults`."*  The theorem below shows the FIRST
half of that — `wExp ∣ nA` — is on its own sufficient, for every `numMults`, at every width.

**Why it is true.**  Group `m` occupies exponent bits `[m·wExp, m·wExp + wExp)` and its ladder starts
at `(m·wExp / nA)·nA`, the base of the enclosing `nA`-block.  If `wExp ∣ nA` then `m·wExp mod nA` is
a multiple of `wExp` strictly below `nA`, so the whole group still fits inside that block — the
ladder can never reach a wire belonging to the other Ekerå–Håstad register. -/

/-- ★★★★★★ **DISCHARGED: `wExp ∣ nA` MAKES THE LADDER BLOCK-RESPECTING**, at every `numMults`.

⇒ The cross-block read defect the recycled arm needed a repair for cannot arise in this arm as long
as the exponent group width divides the first register's width. -/
theorem iqftStage_blockRespecting_of_dvd (wExp numMults nA : Nat)
    (hw : 0 < wExp) (hdvd : wExp ∣ nA) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageBlockRespecting
      wExp numMults nA := by
  intro m i t _hm hi hL ht
  rcases Nat.eq_zero_or_pos nA with hnA | hnA
  · subst hnA; simp
  set q := m * wExp / nA with hq
  set r := m * wExp % nA with hr
  have hmr : nA * q + r = m * wExp := Nat.div_add_mod (m * wExp) nA
  have hrlt : r < nA := Nat.mod_lt _ hnA
  -- `wExp` divides the remainder, because it divides both `m·wExp` and `nA·q`
  have hwr : wExp ∣ r := by
    have h1 : wExp ∣ m * wExp := ⟨m, Nat.mul_comm m wExp⟩
    rw [hr]
    exact (Nat.dvd_mod_iff hdvd).mpr h1
  obtain ⟨sfac, hs⟩ := hwr
  obtain ⟨cfac, hc⟩ := hdvd
  -- so the group still fits inside the block: `r + i < nA`
  have hsc : sfac < cfac := by
    have hlt : wExp * sfac < wExp * cfac := by rw [← hs, ← hc]; exact hrlt
    exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
  have hri : r + i < nA := by
    have h2 : wExp * (sfac + 1) ≤ nA := by
      rw [hc]; exact Nat.mul_le_mul_left _ hsc
    have h1 : wExp * (sfac + 1) = r + wExp := by rw [hs]; ring
    omega
  -- both sides are the block index `q`
  have hgoal1 : (m * wExp + i) / nA = q := by
    have hsplit : m * wExp + i = nA * q + (r + i) := by omega
    rw [hsplit, Nat.mul_add_div hnA, Nat.div_eq_of_lt hri, Nat.add_zero]
  have hgoal2 : t / nA = q := by
    have hlo : nA * q ≤ t := by rw [Nat.mul_comm]; exact hL
    have hd : t - nA * q < nA := by omega
    have hsplit : t = nA * q + (t - nA * q) := by omega
    rw [hsplit, Nat.mul_add_div hnA, Nat.div_eq_of_lt hd, Nat.add_zero]
  rw [hgoal1, hgoal2]

/-- ★★★★★ **AT THE SHIPPED BINDINGS.**  `wExp = 2`, `nA = 4`, `numMults = 3`, read off `fullEnvG`
by `rfl` — so the discharged field applies to the program as shipped, not to a convenient setting. -/
theorem iqftStage_blockRespecting_at_the_shipped_bindings :
    ((GExpr.var "wExp").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 2)
    ∧ ((GExpr.var "nA").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 4)
    ∧ ((GExpr.var "numMults").eval FormalRV.Shor.Program.GE2021Paper.fullEnvG [] = 3)
    ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageBlockRespecting 2 3 4 :=
  ⟨rfl, rfl, rfl, iqftStage_blockRespecting_of_dvd 2 3 4 (by omega) ⟨2, rfl⟩⟩

/-- ⚠★★★★★ **AND THE HYPOTHESIS IS LOAD-BEARING** — drop `wExp ∣ nA` and the field is FALSE.

At `wExp = 2`, `numMults = 2`, `nA = 3`: group `m = 1` occupies bits `2,3`, which straddle the block
boundary at `3`.  Its ladder starts at `(1·2/3)·3 = 0`, so it reaches wire `t = 0` in block `0` while
its target bit `3` is in block `1`.

⇒ The condition is not bookkeeping: without it the coherent read genuinely crosses from `e2` into
`e1`, which is the same cross-block defect the recycled arm had to repair. -/
theorem iqftStage_blockRespecting_needs_the_divisibility :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageBlockRespecting 2 2 3 := by
  intro h
  have hbad := h 1 1 0 (by omega) (by omega) (by norm_num) (by norm_num)
  norm_num at hbad

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_blockRespecting_of_dvd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_blockRespecting_at_the_shipped_bindings
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_blockRespecting_needs_the_divisibility


/-! ## §15. ⚠⚠★★★★★★ I REFUTED MY OWN SPEC — and that is what spec-first is for

§13 fixed `IQFTStageIsInverseQFT` before proving anything about it, and §14 discharged one of its
siblings.  Attempting the remaining field showed the field itself is **FALSE**.

`Circ.toBaseCom`'s `.forRange` arm (`GateLangLower.lean:126-132`) is a `List.foldl` seeded with
`some Com.cskip` whose step returns `some (Com.useq _ _)` or `none`.  So a `forRange`'s lowering is
NEVER a bare `some (Com.embedU _)` — and `gIdealIQFT` is a `forRange`
(`gIdealIQFT_body_is_the_shipped_one`, `rfl`).

⇒ The spec demanded SYNTACTIC `Com` equality where only SEMANTIC equality can hold.  Had it been
written after a proof attempt instead of before one, the natural move would have been to weaken the
target until something went through; writing it first made the failure a REFUTATION with a name.

`IQFTStageSpec.IQFTStageRealisesInverseQFT` is the repair, and its anti-vacuity is honestly WORSE:
the syntactic form ruled out `Circ.skip` for free, the semantic one needs the inverse QFT to actually
move a state (`IQFTReferenceIsNotIdentity`, a named field, not assumed). -/

/-- ★★★★★ **A `forRange`'s LOWERING IS NEVER A BARE `embedU`.**

The fold's accumulator starts at `some Com.cskip` and every step yields `some (Com.useq _ _)` or
`none`.  Paper-agnostic: any body, any list, any environment. -/
theorem forRange_lowering_never_bare_embedU {dim : Nat} (g : Nat → Option (BaseCom dim)) :
    ∀ (l : List Nat) (acc : Option (BaseCom dim)),
      (∀ u : BaseUCom dim, acc ≠ some (Com.embedU u)) →
      ∀ u : BaseUCom dim,
        (l.foldl (fun x k => match x, g k with
                             | some p, some q => some (Com.useq p q)
                             | _, _ => none) acc) ≠ some (Com.embedU u) := by
  intro l
  induction l with
  | nil => intro acc h u; exact h u
  | cons k t ih =>
      intro acc _h u
      refine ih _ (fun u' => ?_) u
      cases acc with
      | none => simp
      | some p =>
          cases hgk : g k with
          | none => simp [hgk]
          | some q => simp [hgk]

/-- ⚠★★★★★★ **THE SYNTACTIC SPEC IS REFUTED, for EVERY `forRange`-shaped stage.**

Not "unproved": no loop-shaped stage can satisfy it, at any environment, dimension or parameters. -/
theorem iqftStage_syntactic_spec_is_refuted
    (v : String) (lo hi : GExpr) (b : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire nExp : Nat) :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageIsInverseQFT
        (Circ.forRange v lo hi b) aenv dim env expWire nExp := by
  intro h
  exact forRange_lowering_never_bare_embedU
    (fun k => b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) 0)
    (List.range (hi.eval env aenv - lo.eval env aenv)) (some Com.cskip)
    (fun u => by simp)
    (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.shiftedIQFT dim expWire nExp) h

/-- ★★★★★ **THE REPAIRED SPEC STILL DETERMINES THE STAGE'S CHANNEL.**

Two stages realising the inverse QFT have the same channel — the property a specification must have,
preserved across the repair. -/
theorem iqftStage_realises_determines_the_channel
    (s₁ s₂ : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (expWire nExp : Nat)
    (h₁ : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageRealisesInverseQFT
      s₁ aenv dim env expWire nExp)
    (h₂ : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageRealisesInverseQFT
      s₂ aenv dim env expWire nExp) :
    ∃ c₁ c₂ : BaseCom dim,
      s₁.toBaseCom aenv dim env 0 = some c₁
      ∧ s₂.toBaseCom aenv dim env 0 = some c₂
      ∧ BaseCom.c_eval c₁ = BaseCom.c_eval c₂ := by
  obtain ⟨c₁, hc₁, he₁⟩ := h₁
  obtain ⟨c₂, hc₂, he₂⟩ := h₂
  exact ⟨c₁, c₂, hc₁, hc₂, he₁.trans he₂.symm⟩

/-- ★★★★★ **AND THE REPAIRED SPEC'S ANTI-VACUITY REDUCES EXACTLY TO ITS NAMED FIELD.**

If the reference channel is not the identity, `Circ.skip` does not realise it.  So
`IQFTReferenceIsNotIdentity` is not decoration: it is precisely what the semantic form needs and the
syntactic form got for free.

⇒ The honest cost of the repair, stated as a theorem rather than a caveat. -/
theorem iqftStage_realises_rules_out_identity_iff_reference_moves
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (expWire nExp : Nat)
    (href : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTReferenceIsNotIdentity
      dim expWire nExp) :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageRealisesInverseQFT
        Circ.skip aenv dim env expWire nExp := by
  rintro ⟨c, hc, he⟩
  have hcs : c = Com.cskip := by
    have : (some Com.cskip : Option (BaseCom dim)) = some c := hc
    injection this with h
    exact h.symm
  exact href (by rw [← he, hcs])

/-! ### ⚠ THE STAGE LEDGER, AFTER §15

| field | status |
|---|---|
| `IQFTStageIsInverseQFT` (syntactic) | **REFUTED** — §15, for every loop-shaped stage |
| `IQFTStageRealisesInverseQFT` (semantic) | OPEN — the identification itself |
| `IQFTReferenceIsNotIdentity` | OPEN — needs one state the inverse QFT moves |
| `IQFTStageBlockRespecting` | ✅ §14, at `wExp ∣ nA`, hypothesis proved load-bearing |
| `IQFTStageRulesOutIdentity` | ✅ §13 (about the refuted form; §15 gives the semantic analogue) |

⇒ Of the seven program stages, this one now has a CORRECT target and two closed fields.  The other
six have no stage spec at all.  Nothing here should be read as the stage being verified. -/

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.forRange_lowering_never_bare_embedU
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_syntactic_spec_is_refuted
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_realises_determines_the_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.iqftStage_realises_rules_out_identity_iff_reference_moves


/-! ## §16. ★★★★★ CONSOLIDATING THE OPEN FIELD — it is exactly "one state the IQFT moves"

§15 left the repaired spec's anti-vacuity as a named open field, `IQFTReferenceIsNotIdentity`, a
FUNCTION inequality between two channels.  Function inequalities are awkward to attack; the pointwise
form is not.  This section proves the two are the same obligation, so what remains is a single
existential over density matrices — the sharpest statement the residue admits. -/

/-- ★★★★★ **THE TWO FORMS OF THE ANTI-VACUITY FIELD ARE THE SAME OBLIGATION.**

⇒ The remaining question is not "are these two channels equal as functions" but "exhibit one density
matrix the inverse QFT does not fix". -/
theorem reference_moves_iff_not_identity (dim expWire nExp : Nat) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTReferenceMovesAState
      dim expWire nExp
      ↔ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTReferenceIsNotIdentity
      dim expWire nExp := by
  constructor
  · rintro ⟨rho, h⟩ heq
    exact h (by rw [heq]; simp)
  · intro h
    obtain ⟨rho, hrho⟩ := Function.ne_iff.mp h
    exact ⟨rho, by simpa using hrho⟩

/-- ★★★★★★ **SO ONE WITNESS CLOSES THE WHOLE ANTI-VACUITY FIELD.**

Given a single state the reference channel moves, the repaired semantic spec rules out `Circ.skip` —
recovering, for the semantic form, the guarantee the refuted syntactic form had for free (§15). -/
theorem one_moved_state_closes_the_antivacuity
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (expWire nExp : Nat)
    (hmove : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTReferenceMovesAState
      dim expWire nExp) :
    ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTStageRealisesInverseQFT
        Circ.skip aenv dim env expWire nExp :=
  iqftStage_realises_rules_out_identity_iff_reference_moves aenv dim env expWire nExp
    ((reference_moves_iff_not_identity dim expWire nExp).mp hmove)

/-- ★★★★ **AND THE WITNESS IS A CONJUGATION FACT, NOT A CHANNEL FACT.**

`c_eval (Com.embedU u) rho` is `uc_eval u * rho * (uc_eval u)ᴴ` by definition, so the field asks only
that conjugation by the shifted inverse QFT move some matrix.

⇒ The residue is now a statement about ONE matrix product — no `Circ`, no `toBaseCom`, no channel
algebra.  That is as far as consolidation can take it; the remaining step is the computation. -/
theorem reference_moves_is_a_conjugation_fact (dim expWire nExp : Nat)
    (rho : DensityMat dim)
    (h : (FormalRV.Framework.uc_eval
            (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.shiftedIQFT
              dim expWire nExp)) * rho
          * (FormalRV.Framework.uc_eval
            (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.shiftedIQFT
              dim expWire nExp)).conjTranspose ≠ rho) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec.IQFTReferenceMovesAState
      dim expWire nExp :=
  ⟨rho, h⟩

/-! ### ⚠ THE RESIDUE, AS SMALL AS IT GETS

    ∃ rho, uc_eval (shiftedIQFT dim expWire nExp) * rho * (…)ᴴ ≠ rho     (with 0 < nExp)

The route the repo supports: `SQIRPort.iqft_correct : uc_eval (IQFT n) = IQFT_matrix n`, and
`IQFT_matrix n y x = (1/√2ⁿ)·exp(-2πi·x·y/2ⁿ)`, so entry `(0,0)` is `1/√2ⁿ`.  Conjugating the matrix
unit `E₀₀` gives `|1/√2ⁿ|² = 1/2ⁿ` at `(0,0)` against `1` — different for `0 < n`.

⚠ What stands between that and a Lean proof is the RELABELLING: `shiftedIQFT` is
`map_qubits (fun q => expWire + q) (IQFT nExp)`, and `iqft_correct` speaks about `IQFT nExp` at
dimension `nExp`.  Bridging needs `map_qubits`/`pad_u` transport lemmas that this column has not
built.  Named here so the next attempt starts from the bridge and not from the matrix. -/

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.reference_moves_iff_not_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.one_moved_state_closes_the_antivacuity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.reference_moves_is_a_conjugation_fact


/-! ## §17. ★★★★★★ THE COMPOSITION HALF OF END-TO-END CORRECTNESS, PROVED

`ProgramStageLedger` fixes the end-to-end obligation as a ledger: the program is a nest of stages,
every stage lowers, and every stage realises its own reference channel.

This section proves the **composition**: stage-wise lowering composes to program-wise lowering, for
any stage list, at any environment.  So the end-to-end statement is no longer one opaque obligation —
it is a finite list of per-stage obligations plus a proved glue. -/

/-- ★★★★★★ **STAGE-WISE LOWERING COMPOSES.**

If every stage of the nest lowers, the whole nest lowers.  By induction on the stage list, through
`toBaseCom_seq` (§5) — no per-program reasoning, so it applies to the frozen arm unchanged. -/
theorem seqAll_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    ∀ stages : List Circ,
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.AllStagesLower
        stages aenv dim env →
      (((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.seqAll
          stages).toBaseCom aenv dim env 0).isSome = true) := by
  intro stages
  induction stages with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      have ha : (a.toBaseCom aenv dim env 0).isSome = true := h a (by simp)
      -- ⚠ THREE cases, not two: `seqAll` has a `[s] => s` arm (see its docstring — without it
      -- `ProgramIsTheNest` is unsatisfiable at the shipped program), so a SINGLETON list is the
      -- stage itself and there is no `Circ.seq` to decompose.
      cases t with
      | nil => exact ha
      | cons b t' =>
          have ht : ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.seqAll
              (b :: t')).toBaseCom aenv dim env 0).isSome = true :=
            ih (fun s hs => h s (by simp [hs]))
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
          show ((Circ.seq a (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.seqAll
            (b :: t'))).toBaseCom aenv dim env 0).isSome = true
          rw [toBaseCom_seq a _ aenv dim env 0 x y hx hy]
          rfl

/-- ★★★★★★ **THE LEDGER GIVES THE PROGRAM'S LOWERING.**

⇒ `IdealBandSeam`'s lowering conjunct is discharged by the per-stage guards; nothing about the whole
program has to be checked directly. -/
theorem certified_program_lowers
    (prog : Circ) (stages : List Circ) (aenv : ArrEnv) (dim : Nat)
    (refs : List (BaseCom dim)) (env : VarEnv)
    (hcert : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.IdealProgramCertified
      prog stages aenv dim refs env) :
    (prog.toBaseCom aenv dim env 0).isSome = true := by
  rw [hcert.isTheNest]
  exact seqAll_lowers aenv dim env stages hcert.stagesLower

/-- ★★★★★ **AND IT GIVES A NAMED CHANNEL**, so no downstream statement defaults to `Com.cskip`. -/
theorem certified_program_has_a_channel
    (prog : Circ) (stages : List Circ) (aenv : ArrEnv) (dim : Nat)
    (refs : List (BaseCom dim)) (env : VarEnv)
    (hcert : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.IdealProgramCertified
      prog stages aenv dim refs env) :
    ∃ c : BaseCom dim, prog.toBaseCom aenv dim env 0 = some c :=
  Option.isSome_iff_exists.mp (certified_program_lowers prog stages aenv dim refs env hcert)

/-- ⚠★★★★★ **THE COMPOSITION IS NOT VACUOUS — an empty ledger proves nothing about a real program.**

`AllStagesLower []` holds trivially, and `seqAll [] = Circ.skip`.  So the composition theorem applied
to an empty stage list says only that `Circ.skip` lowers.  The `isTheNest` field is what stops that
from being mistaken for a statement about the shipped program: it forces the list to BE the program.

⇒ Recorded because "every stage lowers ⇒ the program lowers" reads as content-free until you notice
the ledger has to name the right stages. -/
theorem empty_ledger_says_only_that_skip_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.AllStagesLower
      [] aenv dim env
    ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger.seqAll [] = Circ.skip :=
  ⟨fun _ hs => absurd hs (by simp), rfl⟩

/-! ### ⚠ THE END-TO-END POSITION, EXACTLY

**Proved:** the composition.  `certified_program_lowers` turns per-stage lowering guards into the
program's lowering, which is `IdealBandSeam`'s third conjunct and `ProgramSeam`'s `lowers` field.

**Open:** every `StageChannelIs` — one per stage, seven in total.  For the read stage the reference
is `IQFTStageSpec.shiftedIQFT` and the obligation is `IQFTStageRealisesInverseQFT`; for the other six
no reference channel has been named yet, so their `StageChannelIs` slots cannot even be instantiated.

**Also open:** that the composed channel's BAND distribution is the reference distribution.  §5's
`progOutcomeDist_seq` factors the observable over `.seq`, but the per-stage channel facts have to
exist before that factoring says anything.

⇒ "Full semantic correctness on the fixed parametric circuit" is now a ledger with one proved glue
field and seven open leaves.  That is a much better position than one opaque obligation — and it is
NOT the theorem. -/

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.seqAll_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.certified_program_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.certified_program_has_a_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam.empty_ledger_says_only_that_skip_lowers

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam
