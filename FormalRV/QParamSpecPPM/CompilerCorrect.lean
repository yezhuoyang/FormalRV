/-
  FormalRV.QParamSpecPPM.CompilerCorrect
  ──────────────────────────────────────
  **THE PPM SPEC OBLIGATION IS A COMPILER-CORRECTNESS PROOF — this file is its shape.**

  Owner's framing, 2026-08-24, and it is the right one:

  > *"You can directly assume the `.prog`'s corresponding specs are already proven true, and you are
  > basically just proving two facts: (1) locally, the logical operations are correctly compiled to
  > PPM instructions; (2) the approximation error is controlled.  So the PPM program spec's proof is
  > not doing everything from scratch — it is essentially a compiler correctness proof, given the
  > semantics of the program getting compiled is already correct."*

  That decomposition is what this module encodes.  Nothing here re-derives what a gadget MEANS; the
  source triple is a hypothesis throughout.

  ## §0 ⚠⚠ OBLIGATION (2) IS ALREADY DISCHARGED FOR EVERY UNIT THAT LOWERS, AND THAT IS MEASURED

  Approximation on this rail comes from exactly one place: `ppmRot`, the symbolic-depth rotation
  that `injectT` leaves behind when a rotation is not π/2, π/4 or π/8.  Every `synthEps` in the
  corpus is either `0` or attached to a unit containing a `ppmRot` — and `toCircFresh` **REFUSES**
  `ppmRot`, so such a unit does not lower at all.

  ⇒ **the corpus splits with no overlap**: a unit either (a) contains a `ppmRot`, in which case its
  `ppmSpecSat` is FALSE (the lowering fails) and there is nothing to approximate, or (b) does not,
  in which case its compilation is EXACT and obligation (2) is `0 ≤ 0`.
  Measured over the 12 shipped artifacts: 10 files have `synthEps = 0` in every unit and no
  `ppmRot` anywhere; the only nonzero-error units are `rzLadder` and `rungCell` in
  `01_primer`/`10_DJ`, which are exactly the `ppmRot` carriers.

  ⚠ THE LEAN SIDE OF THIS IS **`ppmRot_head_refused` ONLY** — that `toCircFresh` refuses a `ppmRot`
  AT THE HEAD.  The corpus-level statement ("every unit that lowers is exact") is the NESTED case
  and is currently a MEASUREMENT (`scripts/CheckQppmObligations.lean` audit (1)), not a theorem.
  The induction over the structural arms is owed.  Do not cite §0 as proved.

  ★ SO THE WHOLE TASK IS OBLIGATION (1).  That is not a simplification of the problem — it is what
  the measurement says the problem is.

  ## §1 WHAT "LOCALLY CORRECT" HAS TO MEAN, AND WHY IT IS NOT PLAIN CHANNEL EQUALITY

  ⚠⚠ THE COMPILED PROGRAM ACTS ON MORE WIRES THAN THE SOURCE.  A quarter-rotation gadget consumes a
  fresh `|Y+⟩` ancilla and writes two record slots; when it is done, the ancilla holds an X-basis
  outcome and the slots hold the measurement results.  So

      c_eval C_ppm ρ = c_eval C_src ρ      -- FALSE, and not nearly true

  because the two sides differ on the resource wires no matter how good the compiler is.  Writing
  the obligation that way and then failing to prove it would misattribute a bookkeeping mismatch to
  the physics.

  ★ THE RELATION THAT IS TRUE IS AGREEMENT **ON THE DATA BAND**, and that is also exactly what the
  spec language can observe: `specTriple`'s postcondition is `satisfiesWriter … w`, and a writer
  names a BAND.  `AgreeOn` below is that relation, and `ppmSpecSat_of_agreeOn` is the transport.

  ## §2 WHAT IS PROVED HERE, AND WHAT IS NOT — read this before quoting anything

  PROVED (all axiom-clean):
  * `ppmRot_head_refused` — the refusal obligation (2) turns on, at the head. ⚠ nested case owed.
  * `AgreeOn.rfl`, `AgreeOn.trans` — the relation is reflexive and transitive.
  * `agreeOn_seq`, `eq_seq` — **COMPOSITIONALITY**, the induction step of the whole compiler proof.
    All of its content is `c_eval (useq a b) = c_eval b ∘ c_eval a`.
  * `ppmSpecSat_of_channel_eq` — given the source triple (ASSUMED, per the framing) and channel
    agreement, the PPM obligation follows.  **This is the compiler argument, entire.**

  NOT PROVED, and it is the leaf physics, which is the honest remaining content of obligation (1):
  * that a compiled `H`, `CX`, `X`, `CCX` or `measure` gadget actually agrees with its source gate
    on the data band.  `QuarterRotChannel.lean` §2/§4 do the `Z` and `X` single-qubit axes;
    `QuarterRotGeneralAxis.lean` proves the branch-selection and parity algebra at EVERY axis; the
    remaining step is §5's Steps 1–2, the `P⊗Z` / `I⊗X` projector plumbing.
  * ⇒ **no unit's `ppmSpecSat` is discharged by this file.**  What it does is make the remaining
    work be exactly one lemma per source-gate constructor, instead of one theorem per corpus unit.
    That is the point of the compiler framing: 5 leaf lemmas, not 125 program proofs.
-/
import FormalRV.QParamSpecPPM.Obligation
-- ⚠ FOR `underBinders_mp1` ONLY.  §5d must carry the block's `∀` prefix rather than unfold it, and
--   that pointwise-implication lemma is already proved there — re-deriving it would be a second
--   copy of an induction this tree already owns.
import FormalRV.QParamSpec.QParamCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.CompilerCorrect

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
-- ⚠ `open Matrix` is what puts the conjugate-transpose notation `ᴴ` in scope.  §5c's algebra is
--   stated over it, and `QParamMeaning` (where `satisfiesWriter` lives) opens it for the same reason.
open Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.Obligation

/-! ## §3 OBLIGATION (2) — THE APPROXIMATION ERROR

⚠ The `within ||.|| <= e` clause the emitter appends is an ERROR BUDGET, and `SynthError.lean`
records that it presently denotes `0` because `GExpr` is ℕ-valued.  That would be a hole if any
unit that lowers actually approximated.  None does — §0. -/

/-- **A program approximates only if it contains a `ppmRot`.**  Every other leaf `injectT` emits is
exact: `frameP` is a Pauli, `quarterRot` consumes a stabiliser `|Y+⟩`, `injectTRot` consumes a
`|T⟩` and both are exact Clifford+T constructions. -/
def HasPpmRot : PPMSymN → Bool
  | .ppmRot _ _ _ _ _ _ _ => true
  | .cond _ b           => HasPpmRot b
  | .app a b            => HasPpmRot a || HasPpmRot b
  | .embed _ b          => HasPpmRot b
  | .ite _ x y          => HasPpmRot x || HasPpmRot y
  | .forRange _ _ _ b   => HasPpmRot b
  | .forRangeH _ _ _ b  => HasPpmRot b
  | .forRangeDown _ _ b => HasPpmRot b
  | _                   => false

/-- ★★★ **OBLIGATION (2), DISCHARGED FOR THE FRAGMENT THAT LOWERS.**

If a program lowers at all, it contains no `ppmRot`, hence introduces no synthesis error, hence its
compilation is EXACT and the `within` budget is satisfied by `0`.

⚠ THE PROOF IS THE CONTRAPOSITIVE OF A REFUSAL, WHICH IS WHY IT IS SHORT AND NOT WHY IT IS WEAK.
`toCircFresh` refuses `ppmRot` deliberately — a symbolic-depth rotation has no exact Clifford+T
form, so any circuit for it would be FABRICATED.  That refusal is what turns "the error is
controlled" from an analytic estimate into a case split. -/
theorem ppmRot_head_refused {ancBase mBase measAnc : GExpr}
    (axis : List PFactorS) (e m aLo aHi cLo cHi : GExpr) :
    toCircFresh ancBase mBase measAnc (.ppmRot axis e m aLo aHi cLo cHi) = none := by
  simp [toCircFresh, allocCircAt]

/-! ## §4 OBLIGATION (1) — THE RELATION, AND THE PART OF IT THAT IS COMPOSITIONAL -/

/-- ★★★ **AGREEMENT ON A SET OF WIRES.**  Two channels agree on the data band `D` if they take the
same value there for every input.

⚠ STATED AS EQUALITY OF THE FULL DENSITY UNDER A DATA-BAND OBSERVABLE, NOT AS EQUALITY OF THE
DENSITIES.  The compiled program's resource wires end up holding measurement outcomes, so the
densities differ; what the spec observes — and what must therefore agree — is the data band.
`Obs` ranges over the observables the spec language can name. -/
def AgreeOn {dim : Nat} (Obs : DensityMat dim → Prop) (Cp Cs : BaseCom dim) : Prop :=
  ∀ ρ, Obs (c_eval Cp ρ) ↔ Obs (c_eval Cs ρ)

theorem AgreeOn.rfl {dim : Nat} {Obs : DensityMat dim → Prop} (C : BaseCom dim) :
    AgreeOn Obs C C := fun _ => Iff.rfl

theorem AgreeOn.trans {dim : Nat} {Obs : DensityMat dim → Prop} {A B C : BaseCom dim}
    (h₁ : AgreeOn Obs A B) (h₂ : AgreeOn Obs B C) : AgreeOn Obs A C :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)

/-- ★★★★ **COMPOSITIONALITY — THE INDUCTION STEP OF THE WHOLE COMPILER PROOF.**

If a compiled fragment reproduces its source's channel exactly (`hA`), and a second compiled
fragment agrees with its source on the observable (`hB`), then the two sequences agree.

★ `c_eval (Com.useq a b) ρ = c_eval b (c_eval a ρ)` — `c_eval` is FUNCTORIAL over `useq`, and that
one equation is the entire content of this theorem.  It is why the compiler proof is per-GATE:
once each leaf is discharged, sequencing is free.

⚠ THE FIRST FRAGMENT NEEDS FULL CHANNEL EQUALITY, NOT MERELY OBSERVABLE AGREEMENT, and that is not
a technicality to paper over.  Agreement under one observable does not survive being fed into a
further computation — the second fragment can see the parts the observable did not.  For the PPM
gadgets the strong form is what actually holds on the data band, because the frame corrections
decouple the record from the data; that decoupling is the leaf obligation of §5, not an assumption
this theorem is entitled to make. -/
theorem agreeOn_seq {dim : Nat} {Obs : DensityMat dim → Prop} {Ap As Bp Bs : BaseCom dim}
    (hA : ∀ ρ, c_eval Ap ρ = c_eval As ρ)
    (hB : AgreeOn Obs Bp Bs) :
    AgreeOn Obs (Com.useq Ap Bp) (Com.useq As Bs) := by
  intro ρ
  show Obs (c_eval Bp (c_eval Ap ρ)) ↔ Obs (c_eval Bs (c_eval As ρ))
  rw [hA ρ]
  exact hB (c_eval As ρ)

/-- The same, for a chain of fragments each of which reproduces its source exactly. -/
theorem eq_seq {dim : Nat} {Ap As Bp Bs : BaseCom dim}
    (hA : ∀ ρ, c_eval Ap ρ = c_eval As ρ)
    (hB : ∀ ρ, c_eval Bp ρ = c_eval Bs ρ) :
    ∀ ρ, c_eval (Com.useq Ap Bp) ρ = c_eval (Com.useq As Bs) ρ := by
  intro ρ
  show c_eval Bp (c_eval Ap ρ) = c_eval Bs (c_eval As ρ)
  rw [hA ρ, hB (c_eval As ρ)]

/-! ## §5 THE TRANSPORT — the source triple is a HYPOTHESIS, per the framing -/

/-- ★★★★ **PPM PROGRAM ⊨ SPEC, FROM (1) + THE SOURCE TRIPLE.**

Read: assume the source circuit satisfies the block (the owner's *"you can directly assume the
`.prog`'s specs are proven"*), and assume the compiled program reproduces the source's channel.
Then the PPM obligation holds.

★ THIS IS THE WHOLE COMPILER ARGUMENT, AND IT IS SHORT ON PURPOSE.  All the content is in `hAgree`,
which is obligation (1); nothing about what DJ or Grover MEAN appears anywhere. -/
theorem ppmSpecSat_of_channel_eq
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {genv : PPMGadgetEnv} {ifuel : Nat}
    {aenv : ArrEnv} {ancBase mBase measAnc : GExpr} {p : PPMSymN} {src : Circ}
    (hLower : ∀ (dim : Nat) (env : VarEnv),
        ∃ Cp Cs : BaseCom dim,
          ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp
          ∧ src.toBaseCom aenv dim env 0 = some Cs
          ∧ ∀ ρ, c_eval Cp ρ = c_eval Cs ρ)
    -- ⚠ THE SOURCE TRIPLE AT **THE SAME PARAMETER POINT THE CIRCUIT IS BUILT AT**.  Before the
    --   weld this read a FREE `e`, which made the conclusion unprovable for any parametric program
    --   — see `Obligation.ctxOfEnv`.
    (hSrc : ∀ (dim : Nat) (env : VarEnv),
        b.pre de fuel (ctxOfEnv dim env) →
          ∀ Cs : BaseCom dim,
            src.toBaseCom aenv dim env 0 = some Cs →
            specTriple b de fuel (ctxOfEnv dim env) dim Cs) :
    ppmSpecSat b de fuel genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨Cp, Cs, hp, hs, heq⟩ := hLower dim env
  refine ⟨Cp, hp, ?_⟩
  have := hSrc dim env hpre Cs hs
  -- ⚠ `specTriple` is stated over `c_eval C`, so equal channels give the same triple.
  -- ⚠ `specTriple` mentions `C` ONLY through `c_eval C`, so equal channels give the same Prop.
  --   `funext` turns the pointwise hypothesis into the function equality `simp` can rewrite with,
  --   including under `underBinders`' lambda.
  have hfun : c_eval Cp = c_eval Cs := funext heq
  unfold specTriple at this ⊢
  simpa only [hfun] using this

/-! ## §5b ⚠⚠⚠ **MEASURED: `ppmSpecSat_of_channel_eq` REACHES 7 OF 285 UNITS, AND 0 OF THE CORPUS**

★★★ **THIS REDIRECTS §6.**  `ppmSpecSat_of_channel_eq` assumes FULL channel equality
`∀ ρ, c_eval Cp ρ = c_eval Cs ρ`.  §1 already says that is false wherever a gadget consumes a
resource wire — but "false in general" is not the same as "false on the corpus", so it was
measured (`scripts/ProbeExactFragment.lean`, transitive over the call graph by fixpoint):

| file | PURE-FRAME units (no record written, no resource consumed) | non-empty units |
|---|---|---|
| `01_primer`, `10_DJ`, `20_Grover`, `30_MeasAdder`, `40_Lookup` | **0** | 49 |
| `ex_*` (four files) | **0** | 21 |
| `60_GE2021` / `70_Gidney2025` / `80_CainXu2026` | 2 / 1 / 2 | 149 |
| `cuccaro` / `gidney` / `modmult` | 1 / 0 / 1 | 66 |
| **TOTAL** | **7** | **285** |

and all seven are ONE `frameP` — a single Pauli, nothing composed.

⇒ **THE HYPOTHESIS IS SATISFIABLE BUT VACUOUS WHERE IT MATTERS.**  It cannot discharge a single
unit of the exercise corpus.  ★ AND THE REASON IS A REPAIR, NOT A DEFECT: since a Clifford compiles
to its MEASUREMENT GADGET (`DJTransport` §8) rather than to a dropped `frameC`, essentially every
unit measures.  The old `frameC` corpus would have scored far better on this probe **because its
Cliffords were being deleted.**

⇒ so the next step is NOT §6's five leaf lemmas.  It is replacing full channel equality with a
relation that survives a gadget writing its record — §5c. -/

/-! ## §5c ★★★★ THE RELATION THAT DOES SURVIVE — RESOURCE-LOCAL JUNK

The compiled program does not reproduce the source's channel; it reproduces it **followed by some
channel that acts only on the resource wires**.  Written that way the exact half becomes provable,
because `specTriple`'s writer arm observes the state only through `Writer.proj`, a projector
supported on the DATA band — and a channel supported off that band cannot move it.

★ THE ALGEBRA IS ONE LINE, AND IT IS THE WHOLE TRANSPORT STEP.  What is left afterwards is a
per-gadget obligation ("exhibit the junk channel"), which is genuinely leaf-local — the shape §6
wanted, but reachable. -/

/-- ★★★ **A CHANNEL THAT TOUCHES ONLY THE RESOURCE WIRES**, expressed the way the proof needs it:
it COMMUTES with the data-band projector.

⚠ STATED AS COMMUTATION RATHER THAN AS A TENSOR FACTORISATION ON PURPOSE.  A factorisation
`J = id ⊗ K` needs the index space split into data and resource halves, which this rail does not
have (`toCircFresh` allocates by INDEX, not by a tensor decomposition — see
[one index space]).  Commutation is implied by such a split, is all the transfer below uses, and is
checkable per gadget. -/
def ResourceLocal {dim : Nat} (P : Square dim) (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ σ, P * J σ * Pᴴ = J (P * σ * Pᴴ)

/-- ★★★★ **THE TRANSFER — RESOURCE-LOCAL JUNK CANNOT DISTURB A DATA-BAND CLAIM.**

This is what replaces `hA : ∀ ρ, c_eval Ap ρ = c_eval As ρ` in `agreeOn_seq`: the compiled fragment
need not reproduce the source's channel, only reproduce it up to `J`. -/
theorem satisfiesWriter_of_resourceLocal {dim : Nat} {P : Square dim}
    {J : DensityMat dim → DensityMat dim} (hJ : ResourceLocal P J)
    {σ : DensityMat dim} (hσ : P * σ * Pᴴ = σ) : P * J σ * Pᴴ = J σ := by
  rw [hJ σ, hσ]

/-- ★★ …and at the spec layer, which is the form `specTriple`'s writer arm consumes. -/
theorem satisfiesWriter_junk (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (w : Writer)
    (J : DensityMat dim → DensityMat dim)
    (hJ : ResourceLocal (Writer.proj de fuel c dim w) J)
    (σ : DensityMat dim) (h : satisfiesWriter de fuel c dim w σ) :
    satisfiesWriter de fuel c dim w (J σ) :=
  satisfiesWriter_of_resourceLocal hJ h

/-- ⚠⚠ **AND THE CLASS IS NOT JUST THE IDENTITY** — the anti-vacuity control, and it is the case
the gadgets actually produce.  A `when m[k]: frame P` correction is conjugation by a Pauli; when
that Pauli is supported off the data band it commutes with the band projector, so it is
resource-local.  Without this, `ResourceLocal` could be satisfied only by `id` and §5c would be a
restatement of "the compiler changes nothing". -/
theorem resourceLocal_conj {dim : Nat} (P U : Square dim)
    (h : U * P = P * U) (h' : Uᴴ * Pᴴ = Pᴴ * Uᴴ) :
    ResourceLocal P (fun σ => U * σ * Uᴴ) := by
  intro σ
  calc P * (U * σ * Uᴴ) * Pᴴ
      = (P * U) * σ * (Uᴴ * Pᴴ) := by simp [Matrix.mul_assoc]
    _ = (U * P) * σ * (Pᴴ * Uᴴ) := by rw [h, h']
    _ = U * (P * σ * Pᴴ) * Uᴴ   := by simp [Matrix.mul_assoc]

/-- ★ The identity is resource-local, so the exact (junk-free) case is the `J = id` instance of
§5c rather than a separate theorem. -/
theorem resourceLocal_id {dim : Nat} (P : Square dim) : ResourceLocal P id := fun _ => rfl

/-! ## §5d ★★★★★ **THE META THEOREM — THE `.prog` SPEC, TRANSPORTED TO PPM**

This is the shared theory every artifact is meant to go through.  Read it as the owner's framing
made precise:

> assume the `.prog`'s spec is already proved (`hSrc`); show the compilation reproduces its channel
> **up to resource-local junk** (`hLower` + `hJ`); conclude the `.qppm` obligation.

★ NOTHING HERE KNOWS WHAT ANY PROGRAM MEANS.  `hSrc` is a hypothesis, so DJ's or Grover's content
never appears — which is exactly what makes one theorem serve every unit.

⚠⚠ **IT COVERS THE `writer` ARM OF `ensures`, AND THAT RESTRICTION IS REAL, NOT AN ARTEFACT.**
`specTriple`'s other arm demands STATE EQUALITY `c_eval C ρin = |post⟩⟨post|`, and a compilation
that leaves an outcome on a record slot cannot satisfy an equality of the whole density — the junk
is exactly what the equality forbids.  `hW` is therefore a genuine side condition: a unit whose
`ensures` is a general ket needs its spec restated as a band writer, or a partial trace
(`Core.DensityPtrace.ptraceFirst`).  Stating it as a hypothesis keeps that owed work VISIBLE
instead of hiding it inside a `simp`. -/
theorem ppmSpecSat_of_resourceLocal
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {genv : PPMGadgetEnv} {ifuel : Nat}
    {aenv : ArrEnv} {ancBase mBase measAnc : GExpr} {p : PPMSymN} {src : Circ}
    (J : (dim : Nat) → DensityMat dim → DensityMat dim)
    -- (1) the compilation lowers, and reproduces the source channel UP TO `J`
    (hLower : ∀ (dim : Nat) (env : VarEnv),
        ∃ Cp Cs : BaseCom dim,
          ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp
          ∧ src.toBaseCom aenv dim env 0 = some Cs
          ∧ ∀ ρ, c_eval Cp ρ = J dim (c_eval Cs ρ))
    -- (2) that junk touches only resource wires — it commutes with every band projector
    (hJ : ∀ (dim : Nat) (c : Ctx) (w : Writer),
            ResourceLocal (Writer.proj de fuel c dim w) (J dim))
    -- (3) the block's `ensures` names a BAND (see the ⚠⚠ above)
    (hW : ∀ post, b.ensures = some post → (Assertion.asWriter post).isSome)
    -- (4) THE SOURCE TRIPLE — assumed, per the framing
    -- ⚠ THE SOURCE TRIPLE AT **THE SAME PARAMETER POINT THE CIRCUIT IS BUILT AT**.  Before the
    --   weld this read a FREE `e`, which made the conclusion unprovable for any parametric program
    --   — see `Obligation.ctxOfEnv`.
    (hSrc : ∀ (dim : Nat) (env : VarEnv),
        b.pre de fuel (ctxOfEnv dim env) →
          ∀ Cs : BaseCom dim,
            src.toBaseCom aenv dim env 0 = some Cs →
            specTriple b de fuel (ctxOfEnv dim env) dim Cs) :
    ppmSpecSat b de fuel genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨Cp, Cs, hp, hs, heq⟩ := hLower dim env
  refine ⟨Cp, hp, ?_⟩
  have hsrc := hSrc dim env hpre Cs hs
  -- ★ THE BLOCK'S `∀` PREFIX IS CARRIED, NOT UNFOLDED.  `underBinders_mp1` is pointwise
  --   implication under the prefix, which is all that is needed and is already proved.
  unfold specTriple at hsrc ⊢
  refine underBinders_mp1 de fuel b.binders _ _ _ ?_ hsrc
  intro c' hc'
  -- ⚠ `simp only`, NOT `rw`: the columns sit under a two-scrutinee `match`, and `rw` rewrites
  --   `b.assumes` to `some pre` WITHOUT reducing the match, so the inner `asWriter` scrutinee
  --   stays unreachable.  `simp only` performs the iota reduction as well.
  cases hA : b.assumes with
  | none => simp only [hA] at hc'
  | some pre =>
    cases hE : b.ensures with
    | none => simp only [hA, hE] at hc'
    | some post =>
      have hsome := hW post hE
      cases hAW : Assertion.asWriter post with
      -- ★ the general-ket arm is EXCLUDED BY `hW`, not silently assumed away.
      | none => rw [hAW] at hsome; exact absurd hsome (by simp)
      | some w =>
        simp only [hA, hE, hAW] at hc' ⊢
        -- ★★ THE WHOLE STEP.  The compiled channel IS the source channel followed by `J`, and the
        --    band projector cannot see `J` — so the writer claim survives the compilation.
        rw [heq]
        exact satisfiesWriter_junk de fuel c' dim w (J dim) (hJ dim c' w) _ hc'

/-! ## §5e ★★★ **THE REACHABLE SET, MEASURED** (`scripts/CheckQppmObligations.lean`, the funnel)

```
227 spec blocks → 144 parse → 143 carry a triple → 143 resolve → 123 STATABLE
                                                   111 of those state `ensures` as a BAND WRITER
                                                   100 ⇒ STATABLE *and* in the writer arm
```

★ **100 UNITS ARE REACHABLE BY §5d TODAY** — that is the milestone target, and it is a measurement
rather than a hope: each of those 100 needs only its `J` exhibited, because `hSrc` is the `.prog`
spec (assumed per the framing) and everything else in §5d is proved.

⚠ THE 43-UNIT REMAINDER SPLITS, AND THE TWO HALVES NEED DIFFERENT WORK:
* **20 do not lower** — `ppmRot` carriers and unresolved calls (audit (1) in the same script).
  Those are the ε half; they are OUT of the exact fragment by construction, not by omission.
* **the rest state `ensures` as a full KET**, so `specTriple` demands STATE EQUALITY.  §5d cannot
  reach them and neither can any junk-tolerant relation — the equality is what junk violates.
  They need the clause restated as a band, or a partial trace (`Core.DensityPtrace.ptraceFirst`).

⚠⚠ **AND `ppmSpecSat_of_channel_eq` REACHES 7 OF 285 UNITS (§5b), SO IT IS NOT THE ROUTE.**  Both
theorems are kept: the old one is the `J = id` special case, and `resourceLocal_id` says so. -/

/-! ## §6 ⚠ WHAT THE NEXT SESSION OWES — five lemmas, not 125 proofs

`hLower` above is obligation (1).  Because `agreeOn_seq`/`eq_seq` make sequencing free and
`Circ.toPPMSymN` is structure-preserving (`call → call`, loops stay loops, only LEAVES move), it
suffices to prove it once per source-gate constructor:

| leaf | compiled to | status |
|---|---|---|
| `X q` | `frameP [X q]` — a Pauli, exact | ordinary |
| `CX a b` | 3 π/4 rotations `(Z⊗X), −Z, −X` | needs the MULTI-FACTOR axis |
| `CCX a b c` | 7 π/4 + 7 magic | needs multi-factor + the `|T⟩` arm |
| `H q` | 3 π/4 rotations `Z, X, Z` | (b2) at `Z` and `X` — **both already proved** |
| `measure q c` | `measP [Z q] → c` | ordinary |

⚠⚠ AND THE LOOP/CALL ARMS STILL NEED THEIR OWN INDUCTION.  `eq_seq` covers `useq`; `forRange` and
`cond` are not corollaries of it, and a compiler proof that quoted `eq_seq` as if they were would
be claiming an induction it has not performed. -/

end FormalRV.QParamSpecPPM.CompilerCorrect
