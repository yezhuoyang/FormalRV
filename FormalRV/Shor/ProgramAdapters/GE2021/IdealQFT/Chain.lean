/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★ **THE SKELETON — every stage's obligation, and how they weld into the final theorem.**

  This is the sketch before the detail: it fixes WHAT each stage must prove, in the certificate
  form that carries its own specification, and states the weld conditions between them.  Filling in
  a stage means producing its certificate; nothing here needs to be redesigned to do that.

  ## ⚠ THE STAGE SPLIT — validated numerically BEFORE it was written down

  `.recycle_design/validate_idealqft_spec_chain.py` (N=21, a=2, order r=6, n_e=6; r ∤ 2^n_e so the
  distribution genuinely spreads).  Five checks, EACH with a negative control that fails:

  | check | result | its negative control |
  |---|---|---|
  | C1 the algorithm factors as QPE-frame(permutation core) | peak mass 0.79 vs 0.094 uniform | a WRONG core ⇒ TVD 0.49 |
  | C2 coherent ≡ semi-classical read, AT CHAIN LEVEL | max diff **6.9e-17** | a wrong ladder angle ⇒ TVD 0.28 |
  | C3 the core is a basis permutation; `H` is not | ✓ / H gives 2 amplitudes | H fails, as required |
  | C4 the `holdCtrl` weld is load-bearing | TVD 0.83 | — |
  | C5 the block boundary is real content | TVD 0.31 | — |

  ⚠ An earlier draft of that script used N=15, a=2 (r=4 | 2^6).  FOUR of its five negative controls
  PASSED — the probes were blind, because a degenerate comb makes a wrong core's peaks a subset of
  the right core's and makes `|0…0⟩` itself a peak.  The instance had to be changed before any of
  the table above meant anything.  Recorded because the same trap will catch the next reader.

  ⇒ **C3 is the structural finding**: `H` maps a basis state to a superposition, so neither
  `GadgetCert` nor `PhaseCert` can express it — and measurement is not unitary at all.  The chain
  therefore covers the **unitary basis-preserving CORE**; the opening Hadamards, the closing
  Hadamards and the measurements are the **QPE FRAME**, which existing repo capstones already carry.

  ## ⚠ SPEC CORRECTIONS — three bugs found, all FIXED (not merely flagged)

  The first draft of §2 wrote each stage spec as `∀ {dim} (u : BaseUCom dim), StageCertified u …`,
  i.e. **every** unitary is certified — unsatisfiable, and it would have made the whole skeleton
  vacuous.  It was invisible until a discharge was attempted, which is exactly why the instruction
  is to START PROVING against a spec rather than to admire it.  Fixed by binding `u` as a parameter.

  **(2) `CosetStageSpec` was unsatisfiable.**  `cosetPrepFromZero` opens with `hadamards`, so it
  prepares a superposition and is not a basis permutation.  FIXED by reclassifying it to the frame
  and restating it as `CosetPrepProducesState`, a claim about the state it produces.

  **(3) `ModExpStageSpec` was unsatisfiable.**  The modexp reaches GE2021's MEASURED √-unlookup and
  QROM release (`H` and `measure` at `GidneyPrograms.lean:258-259`, `:757-761`), and the repo proves
  `unlkAt_not_basisDefined = false` by `rfl`.  It is a CHANNEL.  FIXED by splitting it at
  `LiveEnvLowering.laInst_is_seq3` into `AdderStageSpec` (the carry-runway adder — a genuine
  permutation, action already proved by `Runway/Functional.gRunwayAdd_represents`) and
  `MeasuredLegSpec` (the read/unlookup legs, on the density rail).

  ⚠ HOW (2) AND (3) SURVIVED THE NUMERICS: check C3 of `validate_idealqft_spec_chain.py` simulates a
  HAND-BUILT permutation standing in for the modexp, not the shipped gadget.  It validated the
  idealisation, not the object.  A numeric probe is only as good as the thing it simulates — the
  negative controls could not catch a wrong model.

  ## The decomposition (top-level stages PROVED in `QFTSwap.ideal_program_decomposes`)

      cosetStage ; hadamards ; holdCtrl ; idealModExp ; gIdealIQFT ; gExpAllMeasure ; readout
      └─ core ─┘  └ frame ┘   └ core ─┘   └─ core ──┘   └ split ─┘   └──── frame ─────────┘

  `gIdealIQFT` SPLITS: its per-bit `cphase` fold is diagonal (core), its per-bit `H` is frame.  They
  interleave — the `H` on bit `g` does not commute with a `cphase` targeting `g` — so the split is
  per bit, not a clean prefix.  That is the one place the skeleton is not a simple concatenation,
  and it is called out rather than papered over.
-/
import FormalRV.Shor.ProgramAdapters.PhaseCert
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.HadamardChannel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain

open FormalRV.Framework
open FormalRV.Shor.ProgramAdapters.SignedBasis
  (PMap PhaseCert PhasedBasisAction ChainWelds foldChain comp_matches)

set_option autoImplicit false

/-! ## §1. WHAT IT MEANS FOR A STAGE TO BE DONE -/

/-- **THE STAGE OBLIGATION.**  A stage is certified when its unitary ACTS BY a phased map whose
certificate carries exactly the stated specification.

`Pre`, `Rel` and `Phase` appear as EQUATIONS on the certificate's fields, not as parameters of a
proof — so reading this obligation tells you what will have been proved, before it is proved. -/
def StageCertified {dim : Nat} (u : BaseUCom dim)
    (Pre : (Nat → Bool) → Prop) (Rel : (Nat → Bool) → (Nat → Bool) → Prop)
    (Phase : (Nat → Bool) → Real → Prop) : Prop :=
  ∃ C : PhaseCert, PhasedBasisAction u C.map ∧ C.Pre = Pre ∧ C.Rel = Rel ∧ C.Phase = Phase

/-- A certified stage yields a certificate — the form the chain machinery consumes. -/
theorem cert_of_stageCertified {dim : Nat} {u : BaseUCom dim}
    {Pre : (Nat → Bool) → Prop} {Rel : (Nat → Bool) → (Nat → Bool) → Prop}
    {Phase : (Nat → Bool) → Real → Prop}
    (h : StageCertified u Pre Rel Phase) : ∃ C : PhaseCert, C.Pre = Pre ∧ C.Rel = Rel := by
  obtain ⟨C, _, hp, hr, _⟩ := h
  exact ⟨C, hp, hr⟩

/-! ## §2. ★ THE SKELETON — the core stages, in order

Each entry fixes the stage's specification.  These are the obligations to discharge; none is
discharged here.  Written as `Prop`-valued definitions so a later proof must meet THIS statement
rather than one shaped to fit it. -/

/-- **STAGE 1 — coset preparation.  ★ RECLASSIFIED TO THE FRAME.**

`cosetPrepFromZero`'s body opens with `hadamards` (`GidneyPrograms.lean:1087-1092`): it PREPARES A
SUPERPOSITION.  So it is not a basis permutation and no `PhaseCert` can hold it — the first draft's
`CosetStageSpec` was unsatisfiable.

The repair is a reclassification, not a new certificate: preparing the input state is precisely what
a QPE frame does, so coset preparation belongs with the opening Hadamards.  Its obligation is
therefore stated on the STATE it produces, not as a phased map. -/
def CosetPrepProducesState {dim : Nat} (M : BaseCom dim)
    (initial final : DensityMat dim → Prop) : Prop :=
  ∀ ρ, initial ρ → final (BaseCom.c_eval M ρ)

/-- **STAGE 2 — hold the lookup control.**  Accepts the post-coset state; guarantees the `ctrl`
wire is set; no phase.

⚠ Numerically load-bearing (C4, TVD 0.83): without it the whole modular exponentiation is the
identity and the exponent register stays uniform, so the read returns `|0…0⟩`.

⚠⚠ **SPEC REPAIR (self-audit).**  As first written this obligation was UNSATISFIABLE at the stage's
own gate.  It demanded `Rel = fun _ g => g ctrlWire = true` — the control ends SET — under a `Pre`
(`accEncodesOne`) that says nothing about the control's entry value.  But the stage's gate is
`X ctrlWire`, which FLIPS: on a state where the control is already set it CLEARS it, and
`CertInstances.holdCtrl_certified_rel_is_not_the_spec` proves the two `Rel`s differ.

The repair adds the MISSING PRECONDITION rather than weakening the guarantee: the control must start
CLEAR.  That preserves the obligation's intent ("after this stage the control is set") and makes it
true of the gate the stage actually runs.  Discharged in `CertInstances.holdCtrlStageSpec_discharged`. -/
def HoldCtrlStageSpec {dim : Nat} (u : BaseUCom dim)
    (ctrlWire : Nat) (accEncodesOne : (Nat → Bool) → Prop) : Prop :=
    StageCertified u
      (fun f => accEncodesOne f ∧ f ctrlWire = false)
      (fun _ g => g ctrlWire = true)
      (fun _ φ => φ = 0)

/-- **STAGE 3a — the carry-runway ADDER.  ★ THIS is the certifiable half of the arithmetic.**

The first draft asked for a certificate of the whole modular exponentiation.  That was
unsatisfiable: the modexp reaches `unaryQROMSegCoh` and `ge2021Unlookup`, which contain `H` and
`measure` (`GidneyPrograms.lean:258-259`, `:757-761`) — GE2021's MEASURED √-unlookup and QROM
release — and the repo proves `LookupAdd/Lowering.unlkAt_not_basisDefined = false` by `rfl` for all
arguments.  The modexp is a CHANNEL.

`gRunwayAdd` is not: its body is `forRange p (cuccaroAdder …)` (`GE2021Paper.lean:133-137`), a
genuine basis permutation with no `H` and no `measure`, and its action is ALREADY PROVED —
`Runway/Functional.gRunwayAdd_represents` identifies it with `RunwayLayout.runwayAddKAt` on every
basis state.  So this spec is satisfiable, and its discharge is a lift of an existing theorem.

⚠⚠ **SPEC REPAIR (self-audit) — THE HARD-CODED `Pre` MADE THE ARITHMETIC UNSATISFIABLE.**

As first written this obligation fixed `Pre := fun _ => True`.  `PhaseCert.value` is
`∀ f, Pre f → Rel f (map.pm f)`, so with `addsK` taken to be the adder's ARITHMETIC that demanded
the sum identity on EVERY basis state — which is false.  The repo's own arithmetic theorem
`Runway/ValueGate.segRegAt_runwayAddKAt_eq` carries `kCleanAt gSep base k f`, and `ValueGate.lean:44-49`
says why in prose: *"Without the runway precondition the honest statement would be
`(a + b) mod 2^pieceLen`; there is no third reading."*

⚠ It was also, as written, satisfiable for a TRIVIAL reason: with `addsK` free,
`CertInstances.adderStageSpec_satisfiable` closes it at the `X` gate in one line.  Both `u` and
`addsK` were prover-chosen.

The repair gives the stage a `Pre` PARAMETER, exactly as `HoldCtrlStageSpec` has `accEncodesOne` —
so the runway's cleanliness precondition can be supplied where the arithmetic needs it, instead of
being assumed away.  Same repair shape as stage 2; contrast `LadderFoldStageSpec`, which had no
repair and was retired. -/
def AdderStageSpec {dim : Nat} (u : BaseUCom dim)
    (clean : (Nat → Bool) → Prop)
    (addsK : (Nat → Bool) → (Nat → Bool) → Prop) : Prop :=
    StageCertified u clean addsK (fun _ φ => φ = 0)

/-- **STAGE 3b — the MEASURED read and unlookup legs.**

The other half of the arithmetic, on the rail it actually lives on.  A channel obligation: the leg
carries a pre-condition on density matrices to a post-condition.  `LiveEnvLowering.laInst_is_seq3`
is the factorisation that separates 3a from 3b.

⚠ Deliberately NOT a `PhaseCert`: measurement is not unitary, so demanding one here would repeat the
error this section exists to correct. -/
def MeasuredLegSpec {dim : Nat} (M : BaseCom dim)
    (pre post : DensityMat dim → Prop) : Prop :=
  ∀ ρ, pre ρ → post (BaseCom.c_eval M ρ)

/-- **STAGE 4 — the coherent ladder's DIAGONAL fold.**  Accepts anything; leaves the basis state
UNCHANGED (it is diagonal); contributes the inverse-QFT angle for its gap.

★ The `Phase` field is where this stage's whole content lives, which is exactly why `GadgetCert`
could not express it: its `sg` is a `Bool` and this angle is not `0` or `π`.

⚠⚠ **ERRATUM (self-audit) — THIS SPEC IS UNSATISFIABLE AT THE SHIPPED LADDER. DO NOT DISCHARGE IT.**
Under `Pre = fun _ => True` it demands the fold contribute `Spec.iqftAngle (gapOf f)` on EVERY basis
state.  `Reduction.iqftAngle_ne_zero` says that is never `0`; `Reduction.ladderAngleVanishesOnClear_always`
says the real ladder contributes exactly `0` on the all-clear state.
`CertInstances.ladderFoldStageSpec_conflicts_with_the_ladder` proves the conflict.

⇒ **SUPERSEDED BY `LadderFoldMatchesSchedule`** (§2k), which carries the diagonality clause the phase
claim needs and IS discharged on the shipped step family by
`CertInstances.ladderFold_matches_schedule` (§35).  This definition is kept only so the erratum has a
place to live. -/
def LadderFoldStageSpec {dim : Nat} (u : BaseUCom dim) (gapOf : (Nat → Bool) → Nat) : Prop :=
    StageCertified u
      (fun _ => True)
      (fun f g => g = f)
      (fun f θ => θ = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle (gapOf f))


/-! ## §2b. GADGET SPECS THAT MENTION THE IR

`GadgetSpecs` is TIER 0 and may not name `Circ`/`BaseCom`.  Three of the 33 gadgets have
specifications that are irreducibly about the lowered object — a Hadamard layer is a CHANNEL, and
the two Cuccaro leaves are specified by identifying their AST with the repo's already-verified
`Gate` terms.  Those specs live here.

⚠ Written BEFORE the proofs that discharge them, as always. -/

/-- **SPEC — `hadamards base n` is the Hadamard LAYER.**

Its channel is equivalent to `npar n H` at the register's offset.  A channel spec, not a
certificate: `H` is not basis-preserving.

⚠ Non-vacuity is subtle here and worth stating: the SAME gadget is the IDENTITY on the `denote`
(value) rail, because `applyNat` cannot see a Hadamard.  So a value-level spec for this gadget is
satisfied by `skip`, and only the CHANNEL-level statement has content. -/
def HadamardsChannelSpec {dim : Nat} (C : FormalRV.Framework.BaseCom dim)
    (n off base : Nat) : Prop :=
  FormalRV.Framework.BaseCom.c_equiv C
    (FormalRV.Framework.Com.embedU
      (FormalRV.Framework.BaseUCom.npar n (fun k => FormalRV.Framework.BaseUCom.H (off + (base + k)))))

/-! ★ A Cuccaro leaf's spec is IDENTIFICATION with the repo's already-verified `Gate` term —
`cuccaro_MAJ` / `cuccaro_UMA`.  That is plain equality, so it needs no named `Prop` here; it is
stated at the discharge site, where the `Gate` vocabulary is in scope. -/

/-- **SPEC — `maskedPhaseFlips` moves nothing on the value rail.**

⚠ Its ENTIRE content is the phase, which `denote` discards.  This spec is therefore deliberately
paired with `GadgetSpecs.MaskedPhaseFlipsNeedsPhaseClause`, which proves `skip` satisfies it too —
so it is recorded as NECESSARY BUT NOT SUFFICIENT, not as a correctness claim. -/
def MaskedPhaseFlipsMovesNothing {D : Type} (step : D → D) : Prop := ∀ s, step s = s


/-! ## §2c. SPECS FOR THE FIVE COMPOSITE AND MEASURED GADGETS

⚠ **WRITTEN BEFORE ANY OF THE PROOFS THAT DISCHARGE THEM**, and built on their own — the rule this
file exists to enforce.

The five are `gLaRwAtLoaded`, `gLaRunwayAt`, `ge2021Unlookup`, `powerProductRelease` and
`unaryQROMSegCoh`.  Four are COMPOSITES whose correctness is a SCHEDULE claim — which factors, in
which order — and one is the measured QRAM read, whose obligation is a channel statement.

A schedule spec is not a weak spec here.  Every one of them is the property whose violation is a
known defect class in this repo: a wrapper that loads and forgets to unload, a chain missing its
unlookup leg, an unlookup that resets before it measures, a release that re-runs the AND tree
instead of measuring it out. -/

/-- **SPEC — LOAD / ACT / UNLOAD.**  The body is the five-factor palindrome `c₁ c₂ inner c₂ c₁`.

The two loader factors appear on BOTH sides in mirrored order, which is what makes the address load
structurally self-inverse.  ⚠ Not vacuous: a five-factor chain whose 4th factor differs from its 2nd
fails this, and `palindrome_rulesOutAsymmetric` exhibits one. -/
def LoadActUnloadPalindrome (body : FormalRV.Shor.Program.GateLang.Circ) : Prop :=
  ∃ c₁ c₂ inner : FormalRV.Shor.Program.GateLang.Circ, body = FormalRV.Shor.Program.GateLang.Circ.seq c₁ (FormalRV.Shor.Program.GateLang.Circ.seq c₂ (FormalRV.Shor.Program.GateLang.Circ.seq inner (FormalRV.Shor.Program.GateLang.Circ.seq c₂ c₁)))

/-- **★ NON-VACUITY for the palindrome** — an asymmetric five-factor chain fails it. -/
def PalindromeRulesOutAsymmetric : Prop :=
  ¬ LoadActUnloadPalindrome
      (FormalRV.Shor.Program.GateLang.Circ.seq (FormalRV.Shor.Program.GateLang.Circ.X (.lit 0)) (FormalRV.Shor.Program.GateLang.Circ.seq (FormalRV.Shor.Program.GateLang.Circ.X (.lit 1))
        (FormalRV.Shor.Program.GateLang.Circ.seq FormalRV.Shor.Program.GateLang.Circ.skip (FormalRV.Shor.Program.GateLang.Circ.seq FormalRV.Shor.Program.GateLang.Circ.skip (FormalRV.Shor.Program.GateLang.Circ.X (.lit 0))))))

/-- **SPEC — THE LOOKUP-ADD IS `read ⨾ add ⨾ unlookup`**, right-nested, in that order.

⚠ The ORDER is the content.  A chain that unlookups before it adds destroys the addend; a chain
missing the unlookup leg leaves the QROM ancillas entangled with the accumulator — which is the
defect `Unlookup` exists to prevent. -/
def ThreeLegChain (body readLeg addLeg unlkLeg : FormalRV.Shor.Program.GateLang.Circ) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.seq readLeg (FormalRV.Shor.Program.GateLang.Circ.seq addLeg unlkLeg)

/-- **★ NON-VACUITY** — `FormalRV.Shor.Program.GateLang.Circ.skip` is not a three-leg chain, so the spec is not true of anything. -/
def ThreeLegChainRulesOutSkip (readLeg addLeg unlkLeg : FormalRV.Shor.Program.GateLang.Circ) : Prop :=
  ¬ ThreeLegChain FormalRV.Shor.Program.GateLang.Circ.skip readLeg addLeg unlkLeg

/-- The last factor of a right-nested `⨾` chain.  `⨾` is `infixr:25`, so this walks the spine. -/
def tailFactor : FormalRV.Shor.Program.GateLang.Circ → FormalRV.Shor.Program.GateLang.Circ
  | FormalRV.Shor.Program.GateLang.Circ.seq _ b => tailFactor b
  | c => c

/-- **SPEC — THE UNLOOKUP MEASURES FIRST AND RESETS LAST.**

Its first factor is the measure-all sweep and its LAST is the reset-all sweep.  ⚠ Both halves are
load-bearing and in this order: resetting a wire before measuring it destroys the outcome the phase
corrections are conditioned on, and measuring without the final reset leaves the window dirty for
the next iteration — the window-reset defect this repo has shipped. -/
def MeasureFirstResetLast (body measAll resetAll : FormalRV.Shor.Program.GateLang.Circ) : Prop :=
  (∃ rest, body = FormalRV.Shor.Program.GateLang.Circ.seq measAll rest) ∧ tailFactor body = resetAll

/-- **SPEC — THE RELEASE IS A SWEEP OF MEASURED UNCOMPUTES.**

Its leading factor is a descending sweep over layers of an ascending sweep over table entries, whose
CELL is `cell` — intended to be Gidney's `measStep`, i.e. measure-and-correct.

⚠ This is what distinguishes a paper-faithful release from re-running the AND tree backwards.  The
whole Toffoli saving of GE2021's unlookup is that the release costs no Toffolis, and it costs none
only because the cell is a MEASUREMENT. -/
def ReleaseIsMeasStepSweep (body cell : FormalRV.Shor.Program.GateLang.Circ) (kE : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  ∃ tail : FormalRV.Shor.Program.GateLang.Circ,
    body = FormalRV.Shor.Program.GateLang.Circ.seq
      (FormalRV.Shor.Program.GateLang.Circ.forRangeDown "i" kE
        (FormalRV.Shor.Program.GateLang.Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i")) cell)) tail

/-- **★ NON-VACUITY** — `FormalRV.Shor.Program.GateLang.Circ.skip` is not a measured-uncompute sweep. -/
def MeasStepSweepRulesOutSkip (cell : FormalRV.Shor.Program.GateLang.Circ) (kE : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  ¬ ReleaseIsMeasStepSweep FormalRV.Shor.Program.GateLang.Circ.skip cell kE

/-- **SPEC — COHERENCE TRANSPARENCY.**  The measured channel acts on `ρ` exactly as conjugation by
the reversible unitary `U` does.

⚠ This is the strongest obligation in the whole gadget set and the only one that is not a schedule
claim.  A measured QRAM read that satisfies it has DESTROYED NO COHERENCE: every cross-branch
off-diagonal of `ρ` survives with its phase.  The defective reader fails it — its ancilla carries the
address AND, so two selected branches with different address bits decohere. -/
def ChannelIsConjugationByOn {dim : Nat} (C : FormalRV.Framework.BaseCom dim)
    (U : FormalRV.Framework.BaseUCom dim)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) : Prop :=
  FormalRV.Framework.BaseCom.c_eval C ρ
    = FormalRV.Framework.uc_eval U * ρ * (FormalRV.Framework.uc_eval U).conjTranspose


/-! ## §2d. SPECS FOR THE IDEAL PROGRAM'S OWN TWO FOLDS

⚠ **WRITTEN BEFORE THE PROOFS THAT DISCHARGE THEM**, and built on their own.

`gExpAllMeasure` and `gModExpIdealLoaded` are the two gadgets that exist only in the ideal-QFT
sibling.  Their obligations are the two places the sibling DIFFERS from the frozen program, so a
spec that could not distinguish them from the frozen ones would be worthless. -/

/-- **SPEC — THE EXPONENT READOUT IS A FULL-REGISTER RECORD FOLD.**

One `mzRecord` per exponent wire, over the WHOLE register, each into its own record slot.

⚠ The content is that `tgt` MOVES with the loop variable.  A readout that wrote every wire into one
record slot would still be a fold of `mzRecord` over the whole register — and would destroy the
measurement outcomes it is supposed to keep.  `recordFold_rulesOutCollapsedTarget` rules that out. -/
def IsRecordFold (body : FormalRV.Shor.Program.GateLang.Circ) (total src tgt : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.forRange "g" (.lit 0) total (FormalRV.Shor.Program.GateLang.Circ.mzRecord src tgt)

/-- **★ NON-VACUITY** — a record fold whose target IGNORES the loop variable is a different term. -/
def RecordFoldRulesOutCollapsedTarget (total src recBase : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  ¬ IsRecordFold (FormalRV.Shor.Program.GateLang.Circ.forRange "g" (.lit 0) total (FormalRV.Shor.Program.GateLang.Circ.mzRecord src recBase))
      total src (.add recBase (.var "g"))

/-- **SPEC — THE IDEAL MODEXP IS A BARE MULTIPLICATION FOLD WITH THE EXPONENT WINDOW UNPINNED.**

Two clauses.  (1) the body is a fold of ONE call — no per-window QFT prep/read wrapper, because the
ideal arm's inverse QFT is not interleaved.  (2) the exponent-window argument, position 10, is
`.var "m"` and not a literal.

⚠ Clause (2) IS the algorithm change.  Pinning that position to `0` is exactly what makes the frozen
program recycle a single exponent slot; leaving it as `m` gives multiplication `m` its own group at
`expWire + m·wExp + i`.  A spec omitting it would be satisfied by the recycled program. -/
def IsUnpinnedMultFold (body : FormalRV.Shor.Program.GateLang.Circ) (numMults : FormalRV.Shor.Program.GateLang.GExpr) (args : List FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.forRange "m" (.lit 0) numMults (FormalRV.Shor.Program.GateLang.Circ.call "gMultiplicationRwLoaded" args MapExpr.idM)
  ∧ args[10]? = some (FormalRV.Shor.Program.GateLang.GExpr.var "m")

/-- **★ THE DISCRIMINATING CLAUSE** — the frozen modexp pins the same position to the literal `0`.

Stated as its own obligation so the discharge must exhibit BOTH sides, not just the one it likes. -/
def FrozenModexpPinsTheWindow (frozenArgs : List FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  frozenArgs[10]? = some (FormalRV.Shor.Program.GateLang.GExpr.lit 0)


/-! ## §2e. TWO MORE FOLD / SCHEDULE SPECS

⚠ Written before the proofs that discharge them, and built on their own. -/

/-- **SPEC — AN INDEXED GROUP FOLD.**  A fold over `numGroups` whose callee RECEIVES the group index
at argument position `idxPos`.

⚠ The index clause is the content, and its absence is a defect this repo has shipped: a cost skeleton
in which the loop variable reached no wire, so every iteration emitted the same circuit and the
object was a cost ledger wearing an algorithm's name.  A fold spec that omits it cannot tell the two
apart. -/
def IsIndexedGroupFold (body : FormalRV.Shor.Program.GateLang.Circ) (numGroups : FormalRV.Shor.Program.GateLang.GExpr) (callee : String)
    (args : List FormalRV.Shor.Program.GateLang.GExpr) (idxPos : Nat) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.forRange "m" (.lit 0) numGroups (FormalRV.Shor.Program.GateLang.Circ.call callee args MapExpr.idM)
  ∧ args[idxPos]? = some (FormalRV.Shor.Program.GateLang.GExpr.var "m")

/-- **★ NON-VACUITY** — a fold whose callee gets a LITERAL group index fails the index clause, and
that is exactly the degenerate object above. -/
def IndexedGroupFoldRulesOutConstantIndex (numGroups : FormalRV.Shor.Program.GateLang.GExpr) (callee : String)
    (args : List FormalRV.Shor.Program.GateLang.GExpr) (idxPos : Nat) : Prop :=
  args[idxPos]? = some (FormalRV.Shor.Program.GateLang.GExpr.lit 0) →
    ¬ IsIndexedGroupFold (FormalRV.Shor.Program.GateLang.Circ.forRange "m" (.lit 0) numGroups (FormalRV.Shor.Program.GateLang.Circ.call callee args MapExpr.idM))
        numGroups callee args idxPos

/-- **SPEC — THE RUNWAY PREP'S THREE-STAGE SCHEDULE.**

`|0…0⟩ → H-layer → ×N in place → +k`, producing the coset state `2^{-cm/2} Σ_{j<2^cm} |k + jN⟩`.
The ORDER is the content: the Hadamards must come first (they create the superposition the multiply
acts on) and the offset last (it is an unconditional translation). -/
def IsRunwayPrepSchedule (body h mul add : FormalRV.Shor.Program.GateLang.Circ) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.seq h (FormalRV.Shor.Program.GateLang.Circ.seq mul add)

/-- **★ NON-VACUITY** — `FormalRV.Shor.Program.GateLang.Circ.skip` is not a three-stage prep. -/
def RunwayPrepRulesOutSkip (h mul add : FormalRV.Shor.Program.GateLang.Circ) : Prop :=
  ¬ IsRunwayPrepSchedule FormalRV.Shor.Program.GateLang.Circ.skip h mul add

/-- **SPEC — THE PREP HANDS ITS MULTIPLY STAGE THE MODULUS AND ITS CLAIMED INVERSE.**

⚠ This is what makes the prep INHERIT `GadgetSpecs.MulInPlaceNeedsInverse N Ninv bits`.  This repo
has shipped that condition VIOLATED — `Ninv` inverse mod `2^5` while `bits = 6` — turning the
uncompute into a controlled-add of zero and leaving the accumulator entangled, with every guard
passing.  Recording WHICH arguments carry the obligation is what makes it attributable to this
gadget rather than to a distant one. -/
def PrepPassesModulusAndInverse (mulArgs : List FormalRV.Shor.Program.GateLang.GExpr) (nE ninvE : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  mulArgs[1]? = some nE ∧ mulArgs[2]? = some ninvE


/-! ## §2f. THE LAST FOUR — the multiply fold, the in-place multiply, and the two runway passes

⚠ Written before the proofs that discharge them, and built on their own.

⚠ **AND THESE ARE DELIBERATELY SCHEDULE SPECS.**  A reuse sweep established that
`gMultiplicationRwLoaded` and `gMultiplyAddRwLoaded` admit NO value or channel spec on their shipped
bodies — `PassValueLoaded.value_on_the_frozen_body_forces_zero` forces the degenerate reading.  So a
schedule spec is the honest ceiling here, and these are written to carry as much content as a
schedule claim can: each one's negation is a real defect class, not a typo. -/

/-- **SPEC — SHIFT-AND-ADD.**  Iteration `i` adds `c·2^i mod 2^bits`, controlled on source bit `i`.

Two clauses hide in the term and both matter.  The CONTROL moves with the loop (`srcBase + i`), so
each source bit gates its own partial product; and the CONSTANT is reduced mod `2^bits`, so no
partial product overflows the accumulator. -/
def IsShiftAndAddFold (body : FormalRV.Shor.Program.GateLang.Circ) (bitsE cE srcBaseE accBaseE addBaseE : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.forRange "i" (.lit 0) bitsE
    (FormalRV.Shor.Program.GateLang.Circ.call "ctrlAddConst"
      [bitsE, .mod (.mul cE (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) bitsE),
       .add srcBaseE (.var "i"), accBaseE, addBaseE] MapExpr.idM)

/-- **★ NON-VACUITY** — a fold whose control does NOT move with the loop fails it.  That degenerate
shape would gate every partial product on the same wire, i.e. multiply by `0` or by `2^bits − 1`. -/
def ShiftAndAddRulesOutFixedControl (bitsE cE accBaseE addBaseE : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  ¬ IsShiftAndAddFold
      (FormalRV.Shor.Program.GateLang.Circ.forRange "i" (.lit 0) bitsE
        (FormalRV.Shor.Program.GateLang.Circ.call "ctrlAddConst"
          [bitsE, .mod (.mul cE (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) bitsE),
           .var "srcBase", accBaseE, addBaseE] MapExpr.idM))
      bitsE cE (.var "srcBase") accBaseE addBaseE

/-- **SPEC — COMPUTE ; SWAP ; UNCOMPUTE.** -/
def IsComputeSwapUncompute (body compute swap uncompute : FormalRV.Shor.Program.GateLang.Circ) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.seq compute (FormalRV.Shor.Program.GateLang.Circ.seq swap uncompute)

/-- **SPEC — THE UNCOMPUTE STAGE NEGATES THE CLAIMED INVERSE, mod `2^bits`.**

⚠ Paired with `GadgetSpecs.MulInPlaceNeedsInverse c cinv bits`.  The two are different obligations
and BOTH are needed: this one pins the EXPRESSION the gadget builds, that one pins the numeric
condition `c·cinv ≡ 1`.  This repo has shipped the second violated — `Ninv` the inverse mod `2^5`
while `bits = 6` — which turned the uncompute into a controlled-add of zero and left the accumulator
entangled, with every guard passing. -/
def UncomputeNegatesInverse (uncomputeArgs : List FormalRV.Shor.Program.GateLang.GExpr) (bitsE cinvE : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  uncomputeArgs[1]? = some (.mod (.sub (.pow (.lit 2) bitsE) cinvE) (.pow (.lit 2) bitsE))

/-- **SPEC — THE SWAP STAGE USES STRIDE 1 ON BOTH REGISTERS.**

⚠ Not cosmetic: `accYSwapG`'s discharged swap theorem needs each register's wires pairwise DISTINCT,
and at stride `0` every wire of a register collapses onto its base.  This clause is what says the
caller supplies strides that meet the callee's side condition. -/
def SwapStageStridesAreOne (swapArgs : List FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  swapArgs[2]? = some (FormalRV.Shor.Program.GateLang.GExpr.lit 1) ∧ swapArgs[4]? = some (FormalRV.Shor.Program.GateLang.GExpr.lit 1)

/-- **SPEC — A TWO-PASS MULTIPLICATION**: the SAME callee twice, differing ONLY at the pass
argument, which is `0` then `1`.

This is GE2021's `w += p·k (mod N) ; p += w·(−k⁻¹) (mod N) ; swap(w,p)` with the swap absorbed into
the relabelling. -/
def IsTwoPassMultiplication (body : FormalRV.Shor.Program.GateLang.Circ) (callee : String) (args0 args1 : List FormalRV.Shor.Program.GateLang.GExpr)
    (passPos : Nat) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.seq (FormalRV.Shor.Program.GateLang.Circ.call callee args0 MapExpr.idM) (FormalRV.Shor.Program.GateLang.Circ.call callee args1 MapExpr.idM)
  ∧ args0[passPos]? = some (FormalRV.Shor.Program.GateLang.GExpr.lit 0) ∧ args1[passPos]? = some (FormalRV.Shor.Program.GateLang.GExpr.lit 1)

/-- **★ NON-VACUITY** — two IDENTICAL passes fail it.  That degenerate shape would run the same
scaled addition twice on the same register pair instead of trading them, so the second pass would
not uncompute the first. -/
def TwoPassRulesOutIdenticalPasses (callee : String) (args : List FormalRV.Shor.Program.GateLang.GExpr) (passPos : Nat) : Prop :=
  ¬ IsTwoPassMultiplication (FormalRV.Shor.Program.GateLang.Circ.seq (FormalRV.Shor.Program.GateLang.Circ.call callee args MapExpr.idM) (FormalRV.Shor.Program.GateLang.Circ.call callee args MapExpr.idM))
      callee args args passPos

/-- **SPEC — AN ALTERNATING SCALED ADDITION.**  A fold over the source's windows whose SOURCE and
TARGET are the two registers selected by OPPOSITE parities of the same index.

⚠ The complementarity is the content: `source ≠ target` at every `m` and `pass`, so the gadget never
adds a register to itself.  `SelectorsAreComplementary` is what makes that a semantic claim rather
than a syntactic coincidence. -/
def IsAlternatingScaledAddition (body : FormalRV.Shor.Program.GateLang.Circ) (numWinE : FormalRV.Shor.Program.GateLang.GExpr) (callee : String)
    (args : List FormalRV.Shor.Program.GateLang.GExpr) (srcPos tgtPos : Nat) (parityE lowE spanE : FormalRV.Shor.Program.GateLang.GExpr) : Prop :=
  body = FormalRV.Shor.Program.GateLang.Circ.forRange "k" (.lit 0) numWinE (FormalRV.Shor.Program.GateLang.Circ.call callee args MapExpr.idM)
  ∧ args[srcPos]? = some (.add lowE (.mul (.mod parityE (.lit 2)) spanE))
  ∧ args[tgtPos]? = some (.add lowE (.mul (.mod (.add parityE (.lit 1)) (.lit 2)) spanE))

/-- **★ THE SELECTORS ARE GENUINELY COMPLEMENTARY** — an arithmetic obligation, not a syntactic one.

⇒ Whatever `m + pass` is, the two register selectors evaluate differently, so the shipped gadget's
source and target are always the two DIFFERENT registers. -/
def SelectorsAreComplementary : Prop := ∀ t : Nat, t % 2 ≠ (t + 1) % 2


/-! ## §2g. THE EXPONENT READOUT'S CHANNEL OBLIGATION

⚠ Written before the proof that discharges it, and built on its own.

⚠ **AND THE VALUE RAIL IS PROVABLY DEAD FOR THIS GADGET, BY THE LANGUAGE'S OWN GUARD.**
`Circ.mzRecord q rec = .seq (.measure q q) (.cif q …)` and `Circ.applyNat` sends BOTH `.measure`
and `.cif` to the identity (`GateLang.lean:245-246`).  So a value spec for `gExpAllMeasure` is
satisfied by `skip`.  `Circ.classicalFree` rejects both constructors (`:574-575`), so
`applyNatDefined = false` holds by `rfl` — the negative control is the language's, not mine. -/

/-- **SPEC — A RECORDED MEASUREMENT RETURNS ITS WIRE TO `|0⟩`.**

Projecting onto `|0⟩` on wire `w` after the channel is the IDENTITY — i.e. the post-state has
no support on `w = 1`.

⚠ This is the clause that makes the readout reusable: a measurement that recorded its outcome but
left the wire dirty would corrupt every later stage sharing that qubit.  It is also the defect this
repo has shipped once — `recordResetBody` was `CNOT ; X` with NO measurement wrapper, so its `X`
fired unconditionally and SET a wire that read 0 (`GateLang.lean:218-220`). -/
def RecordCellClearsItsWire {dim : Nat} (M : FormalRV.Framework.BaseCom dim) (w : Nat) : Prop :=
  ∀ ρ : FormalRV.Framework.DensityMat dim,
    FormalRV.Framework.BaseUCom.proj w dim false * FormalRV.Framework.BaseCom.c_eval M ρ
      = FormalRV.Framework.BaseCom.c_eval M ρ


/-! ## §2h. THE MISSING RUNG — from the LADDER'S CIRCUIT to the SCHEDULE SPEC

⚠ Written before the proof that discharges it, and built on its own.

`Spec.IdealQFTReadSpec` is fully discharged (`Reduction.idealQFTReadSpec_at_shippedSchedule`), but
every one of its eight conjuncts is a statement about a `Spec.ReadSchedule` — a record of three
naturals.  NOTHING connected it to the gadget's emitted gates.

The gadget emits `Circ.cphase ctrl tgt (QFTSwap.gapAngle i t)`, i.e. an `Rz` at exponent
`m·wExp + i − t`, whose phase is `Spec.rzAngle` of that index (`GateLang.lean:153-154`: `Rz q k`
is `exp(-i·π/2^k)` on `|1⟩`).  The schedule says the required phase is `Spec.iqftAngle` of
`Spec.gapIndex`.  This obligation is that those two agree — the rung that makes the discharged
schedule spec a statement about the circuit. -/

/-- **SPEC — THE EMITTED ROTATION INDEX IS THE SCHEDULE'S GAP, AND ITS PHASE IS THE IQFT PHASE.**

Two clauses.  The first is the structural one: the number the CIRCUIT puts in the `Rz` exponent is
the number the SCHEDULE computes as the gap.  The second is the semantic consequence.

⚠ Both sides must come from their own sources — the emitted index from the gadget body, the gap
from `Spec.gapIndex` — or the obligation is `P → P`. -/
def EmittedPhaseIsIQFT (emittedIndex scheduleGap : Nat) : Prop :=
  emittedIndex = scheduleGap
  ∧ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.rzAngle emittedIndex
      = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.iqftAngle scheduleGap

/-- **★ NON-VACUITY** — the first clause is not free: a ladder emitting the gap PLUS ONE (the index
`ExpArm/Bodies.lean:53-57` alleges is required) would fail it whenever the two differ. -/
def EmittedPhaseRulesOutOffByOne (scheduleGap : Nat) : Prop :=
  ¬ EmittedPhaseIsIQFT (scheduleGap + 1) scheduleGap


/-! ## §2i. THE REST OF THE LADDER'S CIRCUIT ↔ SCHEDULE BRIDGE

⚠ Written before the proofs that discharge them, and built on their own.

§2h bridged the ANGLE.  These bridge the LOOP BOUNDS and the CONTROL DISCIPLINE — the other two
places where `Spec.IdealQFTReadSpec`'s conjuncts talk about a `ReadSchedule` and the gadget talks
about `GExpr`s.  Without them, `RespectsBlocks`, `CoversExponent` and `ControlTargetDistinct` are
discharged about three naturals and say nothing about the shipped ladder. -/

/-- **SPEC — THE LADDER'S INNER LOOP BOUNDS ARE THE SCHEDULE'S.**

The inner `forRange "t"` runs from the schedule's BLOCK BASE up to (but excluding) the schedule's
GLOBAL INDEX for the target bit.

⚠ The lower bound is the block-boundary content: starting at `blockBase m` rather than at `0` is
what makes the read TWO-BLOCK, which is check C5 of the numerics (TVD 0.31). -/
def LoopBoundsAreTheSchedules (lo hi blockBase globalIdx : Nat) : Prop :=
  lo = blockBase ∧ hi = globalIdx

/-- **SPEC — CONTROL AND TARGET ARE DISTINCT WIRES, ON THE CIRCUIT.**

The correction at step `t` is controlled by `expWire + t` and targets `expWire + hi`.  For every `t`
the loop actually visits, those are DIFFERENT wires.

⚠ This is a claim about the loop's own range, not an abstract one: it holds precisely because the
upper bound is EXCLUSIVE.  `Circ.cphase q q k` — a phase controlled by its own target — is not the
gate the ladder means, and `Spec.ControlTargetDistinct` cannot see the difference because it never
mentions a wire. -/
def CircuitControlTargetDistinct (expWire lo hi : Nat) : Prop :=
  ∀ t, lo ≤ t → t < hi → expWire + t ≠ expWire + hi

/-- **★ NON-VACUITY — THE EXCLUSIVE BOUND IS LOAD-BEARING.**

With an INCLUSIVE upper bound the property fails at `t = hi`: the correction would be controlled by
its own target. -/
def ControlTargetRulesOutInclusiveBound (expWire hi : Nat) : Prop :=
  ¬ (∀ t, t ≤ hi → expWire + t ≠ expWire + hi)

/-- **SPEC — THE OUTER FOLD COVERS EVERY MULTIPLICATION GROUP.** -/
def OuterFoldCoversGroups (circuitGroups scheduleGroups : Nat) : Prop :=
  circuitGroups = scheduleGroups


/-! ## §2j. THE LAST LADDER OBLIGATION'S NON-VACUITY

`Spec.LadderEmitsExactly` (Obligation D) is the ONE conjunct `Spec.lean` deliberately left out of
`IdealQFTReadSpec`, with the note:

> "⚠ `LadderEmitsExactly` is deliberately NOT a conjunct: it is parameterised by the CIRCUIT, so it
>  belongs at the tier that knows about circuits, not in a pure aggregate."

It is an `↔`, so it already has teeth in one direction — but the control below makes the point
explicit, and is written before the discharge. -/

/-- **★ NON-VACUITY — a circuit that emitted EVERY triple fails Obligation D.**

Completeness is two-sided: the ladder must emit a correction for every in-block earlier bit AND for
no other pair.  A spec satisfied by "emits everything" would not distinguish an inverse transform
from an arbitrary collection of phases. -/
def EmitsExactlyRulesOutEverything
    (s : FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.ReadSchedule) : Prop :=
  ¬ FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec.LadderEmitsExactly s
      (fun _ _ _ => True)


/-! ## §2k. THE RESIDUAL — the ladder's ACCUMULATED PHASE vs the schedule's sum

§2h/§2i bridged the ladder's angle INDEX, its loop BOUNDS and its control discipline.  What they did
NOT bridge is the ladder's actual accumulated PHASE: `Spec.ladderAngleSum` is a recursion on
`Spec.stepAngle`, a pure function of `bits`, and nothing tied it to what the circuit's channel does.

This is that obligation.  It has TWO clauses because the phase claim is only meaningful if the fold
is diagonal — an accumulated angle on a map that also PERMUTES basis states is not a phase at all,
and `Spec.ladderAngleSum` evaluates every step against the ORIGINAL `bits`. -/

/-- **SPEC — THE LADDER'S FOLD IS DIAGONAL, AND ITS ANGLE IS THE SCHEDULE'S SUM.**

Clause 1 is numerics check C3 made precise: the `cphase` fold is a basis PERMUTATION-FREE map.
Clause 2 is the phase itself.

⚠ Clause 1 is what licenses clause 2.  `Spec.ladderAngleSum` accumulates `stepAngle s bits …` —
every step against the SAME `bits` — whereas a fold of `PMap`s feeds each step the state the previous
one produced.  Those agree exactly when the map is the identity, so dropping clause 1 would make
clause 2 a claim about a different quantity. -/
def LadderFoldMatchesSchedule (pm : (Nat → Bool) → (Nat → Bool))
    (accumulated scheduleSum : Real) : Prop :=
  (∀ f, pm f = f) ∧ accumulated = scheduleSum

/-- **★ NON-VACUITY — a fold that MOVED a basis state fails clause 1.**

So the diagonality clause is not free, and the spec is not satisfied by an arbitrary phased map. -/
def LadderFoldRulesOutPermuting (w : Nat) (accumulated scheduleSum : Real) : Prop :=
  ¬ LadderFoldMatchesSchedule
      (fun f q => if q = w then !f q else f q) accumulated scheduleSum


/-! ## §2l. WHEN AN OBLIGATION'S PARAMETER IS PROVER-CHOSEN

⚠ Written before the proofs that use it, and built on its own.

An obligation of the form "∃ parameter, P program parameter" places NO constraint on the program:
whatever the program does, the prover picks the parameter to match.  This file already contains one
such obligation and one proof of exactly that fact (`frameReduces_is_satisfiable`, `fun _ => rfl`),
without drawing the conclusion.  §36 draws it. -/

/-- **A PREDICATE WHOSE PARAMETER THE PROVER CHOOSES.**

⚠ This is NOT a defect by itself — naming a quantity is legitimate.  It is a defect when such an
obligation is COUNTED as remaining work, because discharging it costs nothing and moves nothing. -/
def ObligationIsProverChosen {P : Type} (holds : P → Prop) : Prop := ∃ p, holds p

/-! ## §3. THE WELDS — stated, so they cannot be assumed

Each weld is `A.Matches B`: the post-condition of one stage establishes the precondition of the
next.  `PhaseCert.comp` takes it as a required argument, so a chain cannot be folded without it. -/

/-- The chain's welds, as one obligation over the certificate list. -/
def CoreChainWelds (cs : List PhaseCert) : Prop := ChainWelds cs

/-- **★★★★★ THE SKELETON THEOREM — a welded chain folds into ONE certificate.**

Given the four stage certificates and the three welds between them, the whole unitary core carries
a single certificate whose `Pre` is the first stage's and whose angle is the sum of the stages'.

⇒ Discharging the four stage obligations of §2 and the three welds of §3 yields the core's
certificate with no further design decisions.  That is what makes the remaining work fillable. -/
theorem core_chain_folds (cs : List PhaseCert) (h : CoreChainWelds cs) :
    ∃ C : PhaseCert, C = foldChain cs h := ⟨_, rfl⟩

/-- ...and at the two-stage shape the folded certificate's angle is visibly the SUM, which is the
property a ladder needs. -/
theorem core_chain_phase_adds (a b : PhaseCert) (h : ChainWelds [a, b]) (f : Nat → Bool) :
    (foldChain [a, b] h).map.ph f = a.map.ph f + b.map.ph (a.map.pm f) :=
  FormalRV.Shor.ProgramAdapters.SignedBasis.foldChain_phase_two a b h f

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.cert_of_stageCertified
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.core_chain_folds
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.core_chain_phase_adds

/-! ## §5. ★★★★★★ THE ANCHOR — a spec that cannot be discharged on a lookalike

§2's specs quantify over a free `BaseUCom`/`BaseCom`.  That is a VACUITY HOLE: every one of them
could be discharged at a convenient toy object without ever touching `ge2021IdealQFTFullShor`.
`CertInstances.holdCtrl_stage_discharged` is exactly that shape — it proves something about
`BaseUCom.X ctrlWire`, and nothing in its statement says that gate is the program's.

The fix is the same one that made `Pre`/`Rel` trustworthy: make the anchor a **FIELD**.  An
`AnchoredStage` cannot be constructed without naming a gadget of the ideal-QFT library and proving
that the AST under certification IS that gadget's body.  The proof obligation is a `rfl` against
the library, in the discipline of `ExpArm/Bodies.lean` — so a transcription that drifts fails to
elaborate rather than passing quietly. -/

/-- ★★★★★ **AN ANCHORED STAGE SPECIFICATION.**

Reading one tells you (a) WHICH gadget of the real program it is about, (b) that the AST is that
gadget's body, and (c) what will be proved of it — all without reading a proof. -/
structure AnchoredStage where
  /-- The gadget's name in the ideal-QFT library. -/
  gadget : String
  /-- The AST under certification. -/
  stage : FormalRV.Shor.Program.GateLang.Circ
  /-- ★ THE ANCHOR, AS A FIELD — this AST IS that gadget's body.  Not a convention, not a comment. -/
  anchored :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find gadget).map (·.body))
      = some stage
  /-- ★ The precondition. -/
  Pre : (Nat → Bool) → Prop
  /-- ★ The guarantee. -/
  Rel : (Nat → Bool) → (Nat → Bool) → Prop
  /-- ★ The phase guarantee. -/
  Phase : (Nat → Bool) → Real → Prop

/-- The ideal ladder's stage, ANCHORED — built from the library anchor already proved in
`Bodies.idealReadBody_is_library`, so this record is provably about the shipped gadget. -/
def ladderAnchoredStage : AnchoredStage where
  gadget := "gIdealIQFTRead"
  stage := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
  anchored := FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library
  Pre := fun _ => True
  Rel := fun f g => g = f
  Phase := fun _ θ => θ = 0

/-- ⚠★★★★★ **THE ANCHOR GENUINELY BLOCKS A LOOKALIKE.**

`Circ.skip` is not any gadget's body, so no `AnchoredStage` can be built for it under a real gadget
name.  Without this, the anchor field could be satisfiable by anything and the enforcement would be
decoration. -/
theorem skip_cannot_be_anchored_as_the_ladder :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find "gIdealIQFTRead").map
        (·.body)) ≠ some FormalRV.Shor.Program.GateLang.Circ.skip := by
  rw [FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library]
  intro hc
  exact FormalRV.Shor.Program.GateLang.Circ.noConfusion (Option.some.inj hc)

/-- ⚠ ...and an UNKNOWN gadget name cannot be anchored at all — `find` returns `none`, which is
never `some stage`.  So the `gadget` field cannot be filled with a fiction. -/
theorem unknown_gadget_cannot_be_anchored (c : FormalRV.Shor.Program.GateLang.Circ) :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find "notAGadget").map (·.body))
      ≠ some c := by
  have h : (FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find "notAGadget")
      = none := rfl
  rw [h]
  simp

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.skip_cannot_be_anchored_as_the_ladder
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.unknown_gadget_cannot_be_anchored

/-! ### ★★★★★★ THE FULL ENFORCEMENT — spec, proof, AND the circuit, all fields

`AnchoredStage` pins a spec to the program's AST.  It still leaves one gap: a certificate acts on a
`BaseUCom`/`BaseCom`, and nothing said THAT object came from the anchored AST.

`AnchoredChannel` closes it.  The channel is not a parameter — it is COMPUTED from `stage` by
`Circ.toBaseCom`, and `stage` is pinned by `anchored`.  So every field is forced:

* `gadget`  names a real gadget of the ideal-QFT library;
* `anchored` proves the AST IS that gadget's body (`rfl` against the library);
* `lowers`   proves the AST has a genuine channel (no `getD Com.cskip` fallback);
* `Spec`     states what is claimed, as a FIELD;
* `proof`    proves it — **of the computed channel**, which no lookalike can be substituted into.

⚠ `Represents` (`ProgramAdapters/Equiv.lean:45`) is deliberately NOT used as the link: it is
`∀ f, Circ.applyNat env c f = Gate.applyNat g f`, the CLASSICAL VALUE rail, and `applyNat` sends
`Rz`/`cphase` to the identity.  It cannot see a phase, so it would certify the ideal ladder as the
identity gate — true on values and useless here. -/

/-- ★★★★★★ **A SPECIFICATION THAT CARRIES ITS PROGRAM, ITS CIRCUIT, AND ITS PROOF.** -/
structure AnchoredChannel where
  /-- The gadget's name in the ideal-QFT library. -/
  gadget : String
  /-- The AST under certification. -/
  stage : FormalRV.Shor.Program.GateLang.Circ
  /-- ★ THE ANCHOR — this AST IS that gadget's body. -/
  anchored :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find gadget).map (·.body))
      = some stage
  env : FormalRV.Shor.Program.GateLang.VarEnv
  aenv : FormalRV.Shor.Program.GateLang.ArrEnv
  dim : Nat
  off : Nat
  /-- ★ The AST has a GENUINE channel — so the next field is not about `Com.cskip`. -/
  lowers : (stage.toBaseCom aenv dim env off).isSome = true
  /-- ★ THE SPECIFICATION, as a field. -/
  Spec : FormalRV.Framework.BaseCom dim → Prop
  /-- ★ THE PROOF — of the channel COMPUTED from the anchored AST.  Nothing here is free. -/
  proof : Spec ((stage.toBaseCom aenv dim env off).get lowers)
  /-- ★★★★★★ **ANTI-VACUITY, AS A FIELD.**  The spec must FAIL on the do-nothing channel.

  This blocks `Spec := fun _ => True` by construction — `¬ True` is unprovable, so such a record
  cannot exist.  It also blocks precisely the failure mode this repo has shipped before:
  `toBaseCom!`'s `.getD Com.cskip` silently yields `Com.cskip`, and a spec satisfied by `cskip` is
  a spec satisfied by a program that does nothing. -/
  nontrivial : ¬ Spec FormalRV.Framework.Com.cskip

/-! ⚠★★★★★ **A VACUOUS WITNESS OF MY OWN WAS DELETED HERE.**

An earlier draft of this section carried `ladderAnchoredChannel` with `Spec := fun M => ∃ M', M = M'`
— which is `True`.  It typechecked, it looked like progress, and it certified nothing: every channel
satisfies it, including `Com.cskip`.  The `nontrivial` field above now makes that record
UNCONSTRUCTIBLE, and the witness was removed rather than weakened into place.

⇒ Stage 4 therefore has NO anchored witness at present, and the ledger says so.  That is the correct
state: the enforcement is in place, and the honest consequence is that nothing yet meets it. -/

/-- ⚠ **The lowering field is NOT free** — an anchored AST determines its channel UNIQUELY, so two
witnesses about the same gadget at the same environment speak about the SAME circuit.  This is the
property that makes a discharge non-vacuous: a stronger `Spec` cannot be proved of some other
object and passed off as this gadget's. -/
theorem anchoredChannel_circuit_is_determined
    (stage : FormalRV.Shor.Program.GateLang.Circ)
    (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (dim off : Nat)
    (M N : FormalRV.Framework.BaseCom dim)
    (hM : stage.toBaseCom aenv dim env off = some M)
    (hN : stage.toBaseCom aenv dim env off = some N) : M = N :=
  Option.some.inj (hM.symm.trans hN)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.anchoredChannel_circuit_is_determined


/-- ★★★★★★ **THE DESIGN BLOCKS THE TRIVIAL SPEC — proved, not intended.**

No `AnchoredChannel` can carry `Spec = fun _ => True`.  So "prove the spec on the real circuit"
cannot be satisfied by proving nothing about it. -/
theorem no_anchoredChannel_has_trivial_spec (A : AnchoredChannel) :
    A.Spec ≠ (fun _ => True) := by
  intro hc
  exact A.nontrivial (by rw [hc]; trivial)

/-- ★ ...and more generally, no `AnchoredChannel`'s spec is satisfied by the do-nothing channel, so
a discharge is never a statement about `Com.cskip`. -/
theorem anchoredChannel_spec_rejects_cskip (A : AnchoredChannel) :
    ¬ A.Spec FormalRV.Framework.Com.cskip := A.nontrivial

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.no_anchoredChannel_has_trivial_spec
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.anchoredChannel_spec_rejects_cskip


/-! ## §5. ★★★★★★ THE RUNGS TO `hmarg` — does discharging the specs actually WIN?

⚠ The honest answer, as of the audit that produced this section: **the spec list of §2 alone did
NOT reach the end.**  Every stage spec is a statement about a per-basis-state action, and a Born
marginal is computed from a SUPERPOSITION.  The chain had no rung between the two, so it could have
been fully discharged while saying nothing about any outcome distribution.

That hole is now named and half-filled.  The complete ladder from the stage specs to the seam:

| rung | statement | status |
|---|---|---|
| R0 | each stage's gate acts by a phased map | ◑ ladder step ✅ (`cRz_step_matches_spec`); other stages open |
| R1 | those actions COMPOSE along a sequence | ✅ `PhaseCert.phasedBasisAction_seq` |
| R2 | …and along a LOOP | ✅ `forRangeChannel_phasedAction` |
| R3 | the lowered channel is unitary, so it HAS such an action | ✅ `ladder_channel_measFree` + `channelToUCom` |
| R4 | **a phased action transports a SUPERPOSITION** | ✅ `PhaseCert.phased_superposition` — ★ THE RUNG THAT WAS MISSING |
| R5 | the opening `H` layer produces the uniform superposition | ⬜ FRAME — not certificate-shaped (C3) |
| R6 | the closing `H`s + measurement give the Born marginal | ⬜ FRAME |
| R7 | that marginal equals `P_meas_SC` | ⬜ the SEAM — but see below |

★ R7 is NOT open mathematics: it is the Griffiths–Niu correspondence, and the repo PROVES it
two-register and unconditionally at
`QFT/SemiClassical/SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`.
What is missing is the CONNECTION from this program's ladder to that theorem's `scTwoRegIQFT`.

⇒ So the roadmap does close, but only with R5–R7 present.  Anyone reading §2 as the complete task
list would have been wrong, and this table exists so that cannot happen again. -/


/-! ## §5b. ★★★★★★ THE ROADMAP, AS A THEOREM

§5's table is prose.  Prose cannot guarantee that discharging the list WINS — that is exactly the
error §5 records (the §2 list looked complete and was not).  This section names the remaining rungs
as obligations and PROVES their conjunction reaches the seam, and through it the five-conjunct
factoring statement.

⇒ "fill in every spec and we are done" is now a checked implication, not a hope. -/

open FormalRV.Shor.ProgramAdapters.CircProgramSeam (progOutcomeDist)

/-- **R6 — THE FRAME REDUCTION.**  The opening Hadamards, the closing Hadamards and the measurement
reduce the PROGRAM's outcome distribution to a formula `Q` in the certified core.

This is the frame obligation: it is where `H` and measurement live, which §3 proves cannot be
certificate-shaped. -/
def FrameReduces (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Q : Fin (2 ^ kctrl) → Real) : Prop :=
  ∀ x, progOutcomeDist
        (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
        V aenv dim kctrl rho x = Q x

/-- **R7 — THE MATCH.**  That formula is the reference distribution.

★ NOT open mathematics: this is the Griffiths–Niu correspondence, proved two-register and
unconditionally at
`QFT/SemiClassical/SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`.
What R7 still requires is the CONNECTION from this program's ladder to that theorem's object. -/
def CoreMatchesReference (kctrl : Nat) (Q Pref : Fin (2 ^ kctrl) → Real) : Prop :=
  ∀ x, Q x = Pref x

/-- ★★★★★★ **THE ROADMAP CLOSES: R6 ∧ R7 ⇒ THE SEAM.**

Discharging the frame reduction and the match gives `IdealMarginalAgreesAtEnv` — the exact
hypothesis `EndToEnd.ge2021_idealQFT_program_factors_of_marginal` consumes. -/
theorem seam_of_frame_and_match
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Q Pref : Fin (2 ^ kctrl) → Real)
    (h6 : FrameReduces V aenv fuel dim kctrl rho Q)
    (h7 : CoreMatchesReference kctrl Q Pref) :
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.IdealMarginalAgreesAtEnv
      V aenv fuel dim kctrl rho Pref :=
  fun x => (h6 x).trans (h7 x)

/-- ⚠ **THE OBLIGATIONS ARE NOT FREE.**  `CoreMatchesReference` is a real constraint — two arbitrary
distributions need not agree — so the closure theorem is not carrying `True`. -/
theorem coreMatchesReference_is_not_free :
    ¬ (∀ (Q Pref : Fin 2 → Real), CoreMatchesReference 1 Q Pref) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) 0
  norm_num at this

/-- ★ ...and they ARE satisfiable, at the distribution the program itself induces — so the closure
theorem is not vacuously quantified either. -/
theorem frameReduces_is_satisfiable (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) :
    FrameReduces V aenv fuel dim kctrl rho
      (progOutcomeDist
        (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
        V aenv dim kctrl rho) :=
  fun _ => rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.seam_of_frame_and_match
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.coreMatchesReference_is_not_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.frameReduces_is_satisfiable


/-- ★★★★★★ **THE FULL ROADMAP THEOREM — R6 ∧ R7 ∧ (circuit-side capstone) ⇒ THE PROGRAM FACTORS.**

All five conjuncts of `EHFactorsWith` — the separating success-mass floor, strict positivity, the
expected-shots law, Ekera–Hastad recovery, RSA factor extraction — about the IDEAL-QFT PROGRAM's own
outcome distribution.

The circuit-side hypothesis is exactly what
`Seam/FaithfulEndToEnd.measuredSC_factors` proves under GE2021's mechanical side conditions and
`EHNoWrap`; `EndToEnd.ge2021_idealQFT_program_factors_of_marginal` is the version that discharges
it inline.

⇒ **THIS IS THE "we win when we fill in the specs" GUARANTEE, as a checked implication.**

⚠ **ERRATUM (self-audit).**  An earlier version of this docstring said "Two obligations remain, both
named: `FrameReduces` (R6) and `CoreMatchesReference` (R7)."  **That count was wrong, and the proof
is three lines below it**: `frameReduces_is_satisfiable` discharges R6 by `fun _ => rfl` at
`Q := progOutcomeDist …`, so R6's parameter is PROVER-CHOSEN and constrains nothing.

The remaining content is **R7 ALONE**, and at that instantiation R7 *is* the seam hypothesis —
`CertInstances.roadmap_has_one_remaining_obligation` proves the collapse by `Iff.rfl`, and
`CertInstances.seam_of_match_alone` reaches the seam without consuming R6 at all.

⇒ ONE obligation remains: that the ideal-QFT program's outcome distribution IS the reference
distribution.  It is a real constraint (`remaining_obligation_is_not_free`) — the roadmap is not
vacuous, it is half the length it advertised. -/
theorem roadmap_closes_to_factoring
    (S : FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.EHWeldSetting)
    (wEmax wMmax cm rest sh : Nat) (P_deviant : Real) (a b' : Nat)
    (V : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (fuel dim : Nat)
    (rho : DensityMat dim)
    (Q Pref : Fin (2 ^ (S.ℓ + S.m)) → Real)
    (hcircuit : FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.EHFactorsWith
        S wEmax wMmax cm rest sh P_deviant a b' Pref)
    (h6 : FrameReduces V aenv fuel dim (S.ℓ + S.m) rho Q)
    (h7 : CoreMatchesReference (S.ℓ + S.m) Q Pref) :
    FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.EHFactorsWith
      S wEmax wMmax cm rest sh P_deviant a b'
      (progOutcomeDist
        (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.idealProgAt V aenv fuel)
        V aenv dim (S.ℓ + S.m) rho) :=
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EndToEnd.ideal_program_inherits_of_marginal
    V aenv fuel dim (S.ℓ + S.m) rho Pref
    (seam_of_frame_and_match V aenv fuel dim (S.ℓ + S.m) rho Q Pref h6 h7)
    (FormalRV.Shor.ProgramAdapters.GE2021SeamFaithful.EHFactorsWith
      S wEmax wMmax cm rest sh P_deviant a b')
    hcircuit

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain.roadmap_closes_to_factoring

/-! ## §4. ★★★★★ THE LEDGER — the whole skeleton, with status

**Frame (not certificate-shaped — C3):**

| stage | status |
|---|---|
| opening Hadamards | frame; carried by the existing QPE capstone |
| per-bit closing Hadamards of the ladder | frame; interleaved with the fold, see the header |
| exponent measurement + accumulator readout | frame; not unitary |

**Core (certificate-shaped):**

| # | stage | obligation | status |
|---|---|---|---|
| 1 | coset preparation | `CosetPrepProducesState` | ⬜ open — ★ RECLASSIFIED to the frame (state preparation), spec now satisfiable |
| 2 | hold ctrl | `HoldCtrlStageSpec` | ✅ **DISCHARGED** (`holdCtrlStageSpec_discharged`) — after a SPEC REPAIR: the missing "control starts clear" precondition |
| 3a | carry-runway adder | `AdderStageSpec` | ✅ **DISCHARGED** (`adderStageSpec_at_the_shipped_adder`) — after a SPEC REPAIR adding the missing `Pre`; action pinned by `gRunwayAdd_represents` |
| 3b | measured read / unlookup legs | `MeasuredLegSpec` | ⬜ open — density rail, NOT a `PhaseCert` |
| 4 | ladder diagonal fold | `LadderFoldStageSpec` | ⚠ **RETIRED — UNSATISFIABLE** (`ladderFoldStageSpec_conflicts_with_the_ladder`); superseded by `LadderFoldMatchesSchedule`, ✅ **DISCHARGED** (`ladderFold_matches_schedule`, §35) |
| W | the three welds | `CoreChainWelds` | ⬜ open |

**Already discharged, and feeding the chain:**

| fact | theorem |
|---|---|
| the stage decomposition is exact | `QFTSwap.ideal_program_decomposes` |
| every non-QFT gadget is the paper's | `Semantics.nonQFT_gadgets_resolve_identically` |
| the program lowers, ∀ parameters | `Semantics.idealQFT_program_lowers_at` |
| the ladder is feed-forward free | `QFTSwap.idealRead_is_feedforward_free` |
| the angle convention is the IQFT's | `Reduction.angle_convention_is_iqft` |
| the schedule is well-formed and two-block | `Reduction.idealQFTReadSpec_at_shippedSchedule` |
| control discipline is irrelevant | `SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` (REUSED) |
| chain ⇒ seam ⇒ five-conjunct factoring | `Reduction.seam_follows_from_residue`, `EndToEnd.…_factors_of_marginal` |

⚠ **Nothing in §2 or §3 is discharged in this module.**  The skeleton's value is that the remaining
work is now a fixed list of five obligations of known shape, each stating its own specification,
rather than an open-ended proof effort.  Fixing a bug in one of these specs later is a local edit;
that is why the shape was validated numerically first. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain
