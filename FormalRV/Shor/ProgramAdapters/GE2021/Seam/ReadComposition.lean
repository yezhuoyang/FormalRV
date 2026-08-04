/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadComposition
  ══════════════════════════════════════════════════════════
  ★★★★★ **THE COMPOSITION TO `P_meas_SC` — the program's read band marginal, in the exact shape the
  paper-faithful semi-classical Born statistic is DEFINED by.**

  `EHMeasuredUnarySemiClassical.P_meas_SC` is, for good `x`,

      partialMeasDensity (2 ^ (regA + regB)) (pairIdx … x)
        (c_eval (scTwoRegIQFT regA regB t) (pureDensity (colReindex hassoc (phiPreQFT …))))

  — a `partialMeasDensity` of `scTwoRegIQFT` on the pre-QFT state.  This module carries the FROZEN
  PROGRAM's read-band marginal into exactly that expression, using only theorems that already exist:

  ```
    program read's record-band marginal
      =(1) ReadMatchesPrototype                      ← named premise; SUBSTANTIALLY OPEN.
                                                        ReadFrameTransport supplies R1 + the explicit
                                                        total lowering, not the identification.
    recTwoRegFaithful's recycled record marginal
      =(2) recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob      [CLOSED, predates this work]
      =(3) scTwoRegIQFT_marginal_eq_lifted                      [CLOSED, predates this work]
    ∑-over-fibre of `c_eval (scTwoRegIQFT a b t) (pureDensity protoVec)`
      =(4) partialMeasDensity_eq_fibre_sum                      [CLOSED, predates this work]
    partialMeasDensity … (c_eval (scTwoRegIQFT a b t) (pureDensity protoVec))   ← `P_meas_SC`'s body
  ```

  (2)+(3) are `ReadInstantiation.protoMarginal_eq_scTwoReg`.  §1 adds (4), §2 composes.

  ## ⚠ WHAT IS AND IS NOT CLOSED HERE — stated plainly

  * **Closed:** the composition itself.  Given `ReadMatchesPrototype` and the identification of the
    program's pre-QFT vector with the prototype's `protoVec`, the program's read marginal IS
    `P_meas_SC`'s body.  Both premises are NAMED, not hidden in a `sorry`.
  * **Closed elsewhere, PARTLY — read `ReadFrameTransport`'s own corrected ledger before relying on
    this line.**  That module proves the frozen read gadget lowers TOTALLY and in an explicit closed
    form, and that its channel is a fold of `ladderStageRecAt` — a parameterised family which
    specialises to the prototype's `recycledLadderStageRec` at wire `0` (`rfl`).  R1 (the recording
    gate's double `meas`) is genuine new content.  ⚠ But **no theorem identifies the PROGRAM's
    parameter instance with any PROTOTYPE instance** — ✅ that gap is now CLOSED by
    `Seam/ReadPrototypeIdentification.readStageAt_is_shifted_prototype` (the program's stage IS
    `shiftCom M` of `recycledLadderStageRec`, at constructed parameters).  ⚠ Still open for premise
    (1): R2(b), the stage ORDER (program ascending vs prototype countdown, i.e. the `σ` relabelling),
    and the lift from this SYNTACTIC circuit identity to the BAND-MARGINAL statement
    `ReadMatchesPrototype` actually makes.
  * **NOT closed here:** the STATE half — that the program's own pre-QFT vector is `protoVec`.  That
    is parts (A) structure and (B) oracle of `RecordMarginalSplit`, not the read.  It is named
    `PreQFTStateMatches` in §2 and nothing in this file should be read as discharging it.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadFrameTransport
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnarySemiClassical
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamReadComposition

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.SQIRPort (partial_meas_index)
open FormalRV.Shor.MeasuredQPE (partialMeasDensity pureDensity)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (scTwoRegIQFT)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical (partialMeasDensity_eq_fibre_sum)
open FormalRV.Shor.ProgramAdapters.BandMarginal (partialMeasDensityAt)
open FormalRV.Shor.ProgramAdapters.GE2021SeamRead
  (protoMarginal protoVec protoMarginal_eq_scTwoReg ReadMatchesPrototype)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE FIBRE SUM IS `partialMeasDensity`

`protoMarginal_eq_scTwoReg` ends in an explicit `∑ y, (ρ (partial_meas_index …) (…)).re`.
`P_meas_SC` is written with `partialMeasDensity`.  `partialMeasDensity_eq_fibre_sum` is exactly the
bridge, and it already exists — §1 only instantiates it at `scTwoRegIQFT`'s output. -/

/-- **The prototype's marginal, as a `partialMeasDensity` of `scTwoRegIQFT`.**

Chains `protoMarginal_eq_scTwoReg` (which is (2)+(3)) with `partialMeasDensity_eq_fibre_sum` (4).
The right-hand side is now literally the expression `P_meas_SC` is defined by, with the pre-QFT state
left as `protoVec`. -/
theorem protoMarginal_eq_partialMeasDensity (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (s : Nat) (hs : s < 2 ^ (a + b)) (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    protoMarginal a b t pkA pkB ψw s hs h_dvd
      = partialMeasDensity (2 ^ (a + b)) s
          (c_eval (scTwoRegIQFT a b t) (pureDensity (protoVec a b t pkA pkB ψw))) := by
  rw [protoMarginal_eq_scTwoReg a b t ha hb pkA pkB hwtA hwtB ψw s hs h_dvd,
      partialMeasDensity_eq_fibre_sum (fd := 2 ^ ((a + b) + t)) (2 ^ (a + b)) s h_dvd hs]
  rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamReadComposition.protoMarginal_eq_partialMeasDensity

/-! ## §2. ★★★★★ THE COMPOSITION

Two named premises, one conclusion.  `ReadMatchesPrototype` is `ReadInstantiation`'s link (1);
`PreQFTStateMatches` is the state identification that parts (A)+(B) of the seam owe. -/

/-- **The state half of the seam, named.**  The prototype's pre-QFT input vector IS the program's.

⚠ This is parts (A) structure + (B) oracle of `RecordMarginalSplit`, NOT the read.  Nothing in this
module discharges it; it is a hypothesis everywhere it appears. -/
def PreQFTStateMatches (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (φ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) : Prop :=
  protoVec a b t pkA pkB ψw = φ

/-- **★★★★★ THE PROGRAM'S READ BAND MARGINAL IS `P_meas_SC`'s BODY.**

For every band outcome `x`, the frozen program's record-band marginal after the read — read off the
band `[lo, lo+k)` and relabelled by `σ` — equals

    partialMeasDensity (2 ^ (a+b)) (idx x) (c_eval (scTwoRegIQFT a b t) (pureDensity φ)),

which is exactly the expression `EHMeasuredUnarySemiClassical.P_meas_SC` is defined by (at
`a = regA`, `b = regB`, `φ = colReindex hassoc (phiPreQFT …)`, `idx x = pairIdx … x`).

The two premises are the whole remaining content: the READ frame transport `h1` — ⚠ SUBSTANTIALLY
OPEN; `ReadFrameTransport` supplies R1 and the explicit total lowering but NOT the identification of
the program's stage instance with a prototype instance — and the STATE identification `h2` (parts A+B
of the seam).  Everything between them — recycling
⟶ coherent QFT ⟶ flat semi-classical ⟶ `partialMeasDensity` — is carried by theorems that predate
this work. -/
theorem readBandMarginal_eq_P_meas_SC_body {D : Nat} (post : BaseCom D) (lo k : Nat)
    (hfit : lo + k ≤ D) (target : DensityMat D) (σ : Fin (2 ^ k) → Fin (2 ^ k))
    (a b t : Nat) (ha : 0 < a) (hb : 0 < b) (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t))
    (idx : Fin (2 ^ k) → Nat) (hidx : ∀ x, idx x < 2 ^ (a + b))
    (φ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (h1 : ReadMatchesPrototype post lo k hfit target σ a b t pkA pkB ψw h_dvd idx hidx)
    (h2 : PreQFTStateMatches a b t pkA pkB ψw φ) :
    ∀ x : Fin (2 ^ k),
      partialMeasDensityAt D lo k hfit (σ x) (c_eval post target)
        = partialMeasDensity (2 ^ (a + b)) (idx x)
            (c_eval (scTwoRegIQFT a b t) (pureDensity φ)) := by
  intro x
  rw [h1 x,
      protoMarginal_eq_partialMeasDensity a b t ha hb pkA pkB hwtA hwtB ψw (idx x) (hidx x) h_dvd,
      h2]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamReadComposition.readBandMarginal_eq_P_meas_SC_body

/-! ## §3. CONTROLS — AND AN HONEST ACCOUNT OF WHAT THEY DO NOT SHOW

⚠ Corrected 2026-08-01 after an adversarial audit.  For §2 to mean anything its premises must be
satisfiable; the controls below do NOT establish that.  `preQFTStateMatches_inhabited` is real but
trivial (`rfl` at `φ := protoVec`).  The other two are a contraposed `congrArg` and a functional
triviality, both previously mislabelled as "load-bearing" evidence.  **The satisfiability of
`ReadMatchesPrototype` for the frozen program remains OPEN** and no control in this repo bears on
it. -/

/-- ⚠ **`PreQFTStateMatches` IS SATISFIABLE** — at `φ := protoVec …` it holds by `rfl`, so §2 is not
    an empty implication.

    ⚠ Shape only: this is NOT a claim that the frozen program's pre-QFT vector is `protoVec`.  That
    is precisely what parts (A)+(B) owe. -/
theorem preQFTStateMatches_inhabited (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    PreQFTStateMatches a b t pkA pkB ψw (protoVec a b t pkA pkB ψw) := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamReadComposition.preQFTStateMatches_inhabited

/-- ⚠ **CONTRAPOSED `congrArg`, NOT EVIDENCE THAT `h2` CONSTRAINS ANYTHING.**

    The previous docstring claimed "if the two vectors differ, the two right-hand sides differ".
    That is the CONVERSE of what is proved, and it is FALSE: `pureDensity φ = φφᴴ` is blind to a
    global phase, so `φ` and `−φ` differ while both right-hand sides coincide.  An audit flagged
    this and it is correct.

    What is proved is only: unequal right-hand sides force unequal states.  That is vacuity-
    compatible — it holds even if the marginal were constant in `φ` — so it is NOT a non-vacuity
    control.  Kept, correctly labelled, because it is the direction `readBandMarginal_eq_P_meas_SC_body`
    actually uses. -/
theorem h2_is_contraposed_congrArg (a b t : Nat)
    (φ ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (s : Nat)
    (hne : partialMeasDensity (2 ^ (a + b)) s
              (c_eval (scTwoRegIQFT a b t) (pureDensity φ))
            ≠ partialMeasDensity (2 ^ (a + b)) s
              (c_eval (scTwoRegIQFT a b t) (pureDensity ψ))) :
    φ ≠ ψ := by
  intro h
  exact hne (by rw [h])

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadComposition.h2_is_contraposed_congrArg

/-- ⚠ **A FUNCTIONAL-UNIQUENESS TRIVIALITY, NOT A CONTROL ABOUT THIS FILE'S OBJECTS.**

    Its previous docstring claimed it showed `h1` is load-bearing.  It does not: it is a propositional
    fact about two arbitrary functions `f`, `g`, and an audit correctly identified it as the
    guard-oracle anti-pattern (conclusion = hypothesis composed with hypothesis).  It also carried a
    dead binder, now removed.

    ⚠ The satisfiability of `h1` (`ReadMatchesPrototype`) is genuinely OPEN.  The only control that
    exists for it anywhere is `ReadInstantiation.frameTransport_shape_is_inhabited`, which is
    `∀ x, f x = f x` and establishes nothing about it either.  Naming that, rather than dressing it
    up. -/
theorem readMarginal_determines_its_own_values {D : Nat} (lo k : Nat) (hfit : lo + k ≤ D)
    (σ : Fin (2 ^ k) → Fin (2 ^ k)) (f g : Fin (2 ^ k) → ℝ)
    (post : BaseCom D) (ρ₁ : DensityMat D)
    (hpost : ∀ x, partialMeasDensityAt D lo k hfit (σ x) (c_eval post ρ₁) = f x)
    (hne : ∃ x, f x ≠ g x) :
    ¬ (∀ x, partialMeasDensityAt D lo k hfit (σ x) (c_eval post ρ₁) = g x) := by
  obtain ⟨x, hx⟩ := hne
  intro hall
  exact hx ((hpost x).symm.trans (hall x))

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadComposition.readMarginal_determines_its_own_values

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamReadComposition
