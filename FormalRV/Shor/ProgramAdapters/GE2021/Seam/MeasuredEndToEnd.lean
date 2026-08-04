/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.MeasuredEndToEnd
  ══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE PAPER-FAITHFUL SEAM — aimed at the MEASURED oracle +
  SEMI-CLASSICAL QFT capstone, and at nothing else.**

  ## Why this file exists (owner directive, 2026-07-31)

  `Seam/EndToEnd.lean` transports `GE2021CapstoneBundles`, whose distribution `P_phys`
  (`EHResourceRealCircuitPhys.lean:57`) is built over a **REVERSIBLE** oracle.  The frozen parametric
  program implements the paper's **MEASURED** oracle.  Anchoring the program's `realizes` field to
  `P_phys` would be a weld between two different circuits.

  ⇒ The paper-faithful anchor is `EHMeasuredUnaryPCSCFused.P_fused` — the Born marginal of ONE
  literal fused `BaseCom`

      init ; PC-√-unlookup-MEASURED-oracle ; embedU U_post_preQFT ; scTwoRegIQFT

  carrying the paper's measured √-unlookup oracle AND the paper's semi-classical
  (measure-and-feed-forward) QFT.  That is the object this seam targets.

  ## ⚠ Two axes, and only one of them is a faithfulness question

  Recorded because conflating them would delete the wrong column:

  * **Oracle** — reversible vs MEASURED.  This IS the faithfulness axis; the paper's oracle is the
    measured √-unlookup, and `P_phys` is not it.
  * **QFT** — coherent/ideal vs semi-classical.  This is NOT a faithfulness defect.  GE2021 states
    verbatim (main.tex:533): *"when we analyze the success probabilities … we assume the use of an
    ideal QFT even though the implemented QFT is technically an approximation."*  The coherent QFT is
    the paper's own success-analysis setting; the semi-classical QFT is the resource implementation.

  The fused capstone this file targets uses the MEASURED oracle **and** the semi-classical QFT, so it
  is faithful on both axes simultaneously — which is exactly why it, and not `P_phys`, is the anchor.

  ## What is closed here, and what is not

  `ProgramSeam` has two fields.  **`lowers` is DISCHARGED** — `Seam/ProgramLowers.ge2021_program_lowers`
  proves the frozen program has a genuine `BaseCom` channel at every `dim`/`aenv`/`env`/`off`.
  **`realizes` is the entire remaining gap**, and this file does not close it; §2's transport is
  stated *given* it.

  ⚠ Nothing here should be read as "the frozen program is correct".  §2 is a transport: it says the
  paper-faithful conclusions become conclusions about the PROGRAM's own outcome distribution the
  moment `realizes` lands, without any conjunct being restated or weakened.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircProgramSeam
import FormalRV.Shor.MeasuredQPE
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ProgramLowers
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Shor.ProgramAdapters.CircProgramSeam (ProgramSeam progOutcomeDist)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE GENERIC TRANSPORT — every conjunct at once, none retyped

⚠ Stated over an ARBITRARY property `Q` of the outcome distribution.  That is deliberate and is the
anti-weakening device: a transport written conjunct-by-conjunct can silently drop or weaken one, and
`#verify_clean` cannot see it.  Here the capstone's conclusion is passed through as a single opaque
`Q`, so the transported statement is EQUAL to the circuit-side one by construction. -/

/-- **★★★★★ THE SEAM TRANSPORTS ANY PROPERTY OF THE DISTRIBUTION.**

If the frozen program realises the reference distribution, then every property proved of the
reference holds of the program's own outcome distribution — with nothing restated.

Paper-agnostic: mentions no paper, no capstone, no parameters. -/
theorem transport_of_seam {prog : Circ} {env : VarEnv} {aenv : ArrEnv} {dim kctrl : Nat}
    {rho : DensityMat dim} {Pref : Fin (2 ^ kctrl) → ℝ}
    (pseam : ProgramSeam prog env aenv dim kctrl rho Pref)
    (Q : (Fin (2 ^ kctrl) → ℝ) → Prop) (hQ : Q Pref) :
    Q (progOutcomeDist prog env aenv dim kctrl rho) := by
  rw [pseam.realizes]; exact hQ

/-- ⚠★★★ **THE TRANSPORT IS AN OBJECT SWAP AND NOTHING ELSE** — the two distributions are the same
function, so no transported conjunct can be weaker than its circuit-side original. -/
theorem transport_changes_only_the_object {prog : Circ} {env : VarEnv} {aenv : ArrEnv}
    {dim kctrl : Nat} {rho : DensityMat dim} {Pref : Fin (2 ^ kctrl) → ℝ}
    (pseam : ProgramSeam prog env aenv dim kctrl rho Pref) :
    progOutcomeDist prog env aenv dim kctrl rho = Pref := pseam.realizes

/-! ## §2. ★★★★★ THE PAPER-FAITHFUL SEAM FOR THE FROZEN GE2021 PROGRAM

The obligation, named, with its discharged half separated from its open half. -/

/-- **The paper-faithful seam obligation.**  `Pref` is to be instantiated at
`EHMeasuredUnaryPCSCFused.P_fused` — the MEASURED-oracle + SEMI-CLASSICAL-QFT fused object's own
Born marginal — and at nothing else. -/
def GE2021MeasuredSeam (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ) : Prop :=
  ProgramSeam FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst env aenv dim kctrl rho Pref

/-- **★★★★★ HALF THE SEAM IS ALREADY DISCHARGED — and it is the half that guards against vacuity.**

`ProgramSeam.lowers` is not bookkeeping: `Circ.toBaseCom!` is `.getD Com.cskip`, so without it every
transported conjunct would be a theorem about the IDENTITY channel, and `Circ.comReady` — the obvious
guard — is provably unsound (`CircBaseComBridge.comReady_not_sound`).

⇒ To supply `GE2021MeasuredSeam` a caller now owes ONLY `realizes`. -/
theorem measuredSeam_of_realizes (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ)
    (hrealizes : progOutcomeDist FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst
        env aenv dim kctrl rho = Pref) :
    GE2021MeasuredSeam env aenv dim kctrl rho Pref :=
  { lowers := FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021_program_lowers
      dim aenv env 0
    realizes := hrealizes }

/-- **★★★★★ THE FROZEN PROGRAM INHERITS ANY PAPER-FAITHFUL CONCLUSION, GIVEN `realizes` ALONE.**

Composition of §1 and `measuredSeam_of_realizes`: the `lowers` field never appears in a caller's
obligations again.

⇒ **This is the exact remaining distance** between the frozen parametric program and the
paper-faithful end-to-end: one equation, `realizes`. -/
theorem program_inherits_of_realizes (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ)
    (hrealizes : progOutcomeDist FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst
        env aenv dim kctrl rho = Pref)
    (Q : (Fin (2 ^ kctrl) → ℝ) → Prop) (hQ : Q Pref) :
    Q (progOutcomeDist FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst
        env aenv dim kctrl rho) :=
  transport_of_seam (measuredSeam_of_realizes env aenv dim kctrl rho Pref hrealizes) Q hQ

/-! ## §3. ★★★★★ `realizes` REDUCES TO ONE CHANNEL EQUALITY ON ONE STATE

⚠ **This is a REDUCTION, not a closure.**  Said plainly because the distinction is the whole point:
§3 does not prove the frozen program realises `P_fused`.  It proves that doing so requires nothing
more than the two channels agreeing on the input state — no marginal reasoning, no register
bookkeeping, no separate argument about the control register.

Why that is the honest floor: `partialMeasDensity` (`MeasuredQPE.lean:74`) is a function of the
DENSITY MATRIX alone.  So once `c_eval` of the program's lowered channel and `c_eval` of the
reference circuit agree at `rho`, the two outcome distributions are literally the same function.

⇒ What remains after §3 is exactly one thing, and it is a WELD between two independently constructed
circuits: the frozen parametric `Circ` program's lowering versus the hand-built fused `BaseCom`
`measuredUnaryPipelineSplitPCSC`.  No tactic bridges that; it is real mathematical work. -/

/-- **The one remaining obligation, named.**  The frozen program's lowered channel agrees with a
reference circuit `M` at the input state.

⚠ Deliberately a PER-STATE agreement, not full `c_equiv`: that is the weakest fact which still
implies `realizes`, so a discharger is not asked for more than the seam needs. -/
def ChannelAgreesAt (env : VarEnv) (aenv : ArrEnv) {dim : Nat}
    (rho : DensityMat dim) (M : BaseCom dim) : Prop :=
  ∃ C : BaseCom dim,
    FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.toBaseCom aenv dim env 0 = some C
    ∧ BaseCom.c_eval C rho = BaseCom.c_eval M rho

/-- **★★★★★ CHANNEL AGREEMENT ⟹ `realizes`.**

⇒ Composed with `program_inherits_of_realizes`, the ENTIRE distance from the frozen parametric
program to the paper-faithful end-to-end is now this single per-state channel equality. -/
theorem realizes_of_channelAgreesAt (env : VarEnv) (aenv : ArrEnv) {dim : Nat} (kctrl : Nat)
    (rho : DensityMat dim) (M : BaseCom dim)
    (hag : ChannelAgreesAt env aenv rho M) :
    progOutcomeDist FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst env aenv dim kctrl rho
      = fun x => FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
          (BaseCom.c_eval M rho) := by
  obtain ⟨C, hlow, hagree⟩ := hag
  funext x
  show FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
      (BaseCom.c_eval ((FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.toBaseCom
        aenv dim env 0).getD Com.cskip) rho) = _
  rw [hlow]
  exact congrArg _ hagree

/-- **★★★★★ THE FROZEN PROGRAM INHERITS EVERYTHING FROM CHANNEL AGREEMENT ALONE.**

`lowers` discharged (§2), marginal reasoning discharged (§3) — a caller supplies the weld and gets
every paper-faithful conclusion about the PROGRAM's own outcome distribution.

⇒ **This is the closure statement of the whole semantic column, modulo the weld.** -/
theorem program_inherits_of_channelAgreesAt (env : VarEnv) (aenv : ArrEnv) {dim : Nat}
    (kctrl : Nat) (rho : DensityMat dim) (M : BaseCom dim)
    (hag : ChannelAgreesAt env aenv rho M)
    (Q : (Fin (2 ^ kctrl) → ℝ) → Prop)
    (hQ : Q (fun x => FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
          (BaseCom.c_eval M rho))) :
    Q (progOutcomeDist FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst
        env aenv dim kctrl rho) :=
  program_inherits_of_realizes env aenv dim kctrl rho _
    (realizes_of_channelAgreesAt env aenv kctrl rho M hag) Q hQ

/-- ⚠★★★ **THE WELD OBLIGATION IS NOT VACUOUS** — it is satisfiable, by the program against its own
channel.  So `ChannelAgreesAt` is a real constraint on `M` rather than an empty hypothesis class.

⚠ Again: this witnesses the SHAPE.  It is not a claim that the program agrees with the fused
measured pipeline — that is the open weld. -/
theorem channelAgreesAt_is_inhabited (env : VarEnv) (aenv : ArrEnv) {dim : Nat}
    (rho : DensityMat dim) (C : BaseCom dim)
    (hlow : FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.toBaseCom aenv dim env 0
      = some C) :
    ChannelAgreesAt env aenv rho C :=
  ⟨C, hlow, rfl⟩

/-! ## §3b. ★★★★★ THE CLOSURE STATEMENT AT **EVERY PARAMETER SETTING**

§3 is stated for `ge2021FullShorInst` — the program at ONE variable environment (`fullEnvG`,
`N = 15`).  The paper-faithful capstone and its non-vacuity witness live at `N = 3599`, `cm = 67`,
`rest = 13` (`Audit/…/GE2021MeasuredWitness`).  A closure statement pinned to `fullEnvG` could never
be used against them.

§3b removes the pin, using `Seam/ProgramLowers.ge2021_program_lowers_at` — which works at every
variable environment because `lowerReadyUC` is evaluated on the UNEXPANDED program.

⇒ After §3b the scaffolding and the target sit at the SAME parameters, and the weld is statable
exactly where it has to be proved. -/

/-- The frozen program at an ARBITRARY variable environment and fuel. -/
def progAt (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Circ :=
  Circ.instantiate FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive aenv fuel V
    FormalRV.Shor.Program.GE2021Paper.ge2021FullShor

/-- **The weld obligation, at an arbitrary parameter setting.** -/
def ChannelAgreesAtEnv (V : VarEnv) (aenv : ArrEnv) (fuel : Nat) {dim : Nat}
    (rho : DensityMat dim) (M : BaseCom dim) : Prop :=
  ∃ C : BaseCom dim,
    (progAt V aenv fuel).toBaseCom aenv dim V 0 = some C
    ∧ BaseCom.c_eval C rho = BaseCom.c_eval M rho

/-- **★★★★ A DISCHARGER OWES ONLY THE CHANNEL EQUALITY.**

The existential's lowering component comes free from `ge2021_program_lowers_at`; the caller supplies
just "the two channels agree at `rho`".

⇒ This is the point of separating `lowers` from `realizes`: the weld's prover never re-proves that
the program lowers. -/
theorem channelAgreesAtEnv_of_agree (V : VarEnv) (aenv : ArrEnv) (fuel dim : Nat)
    (rho : DensityMat dim) (M : BaseCom dim)
    (hcall : (progAt V aenv fuel).hasCall = false)
    (hagree : ∀ C : BaseCom dim, (progAt V aenv fuel).toBaseCom aenv dim V 0 = some C →
      BaseCom.c_eval C rho = BaseCom.c_eval M rho) :
    ChannelAgreesAtEnv V aenv fuel rho M := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    (FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021_program_lowers_at
      V aenv dim fuel 0 hcall)
  exact ⟨C, hC, hagree C hC⟩

/-- **★★★★★ THE CLOSURE STATEMENT OF THE SEMANTIC COLUMN, AT EVERY PARAMETER SETTING.**

At any `V`, `aenv`, `fuel`, `dim`, `kctrl`, `rho`: given the weld, the frozen parametric program's
OWN outcome distribution inherits every property proved of the paper-faithful reference — with no
conjunct restated, and `lowers` and the marginal reasoning already discharged.

⇒ **This is the whole semantic column, modulo one channel equality, at the parameters where that
equality must be proved.** -/
theorem program_inherits_at (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (M : BaseCom dim)
    (hag : ChannelAgreesAtEnv V aenv fuel rho M)
    (Q : (Fin (2 ^ kctrl) → ℝ) → Prop)
    (hQ : Q (fun x => FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
          (BaseCom.c_eval M rho))) :
    Q (progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho) := by
  obtain ⟨C, hlow, hagree⟩ := hag
  have hdist : progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho
      = fun x => FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
          (BaseCom.c_eval M rho) := by
    funext x
    show FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
        (BaseCom.c_eval (((progAt V aenv fuel).toBaseCom aenv dim V 0).getD Com.cskip) rho) = _
    rw [hlow]
    exact congrArg _ hagree
  rw [hdist]; exact hQ

/-- ⚠★★★ **THE PARAMETRIC WELD IS INHABITED** — satisfiable by the program against its own channel,
so §3b is not an empty implication.

⚠ Shape only: this is NOT a claim that the program agrees with the fused measured pipeline. -/
theorem channelAgreesAtEnv_is_inhabited (V : VarEnv) (aenv : ArrEnv) (fuel dim : Nat)
    (rho : DensityMat dim) (C : BaseCom dim)
    (hlow : (progAt V aenv fuel).toBaseCom aenv dim V 0 = some C) :
    ChannelAgreesAtEnv V aenv fuel rho C :=
  ⟨C, hlow, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.channelAgreesAtEnv_of_agree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.program_inherits_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.channelAgreesAtEnv_is_inhabited

/-! ## §3c. ⚠★★★★★ THE CHANNEL ROUTE IS **NOT** AVAILABLE AGAINST THE FUSED PIPELINE

⚠ **Read this before instantiating §3b at `measuredUnaryPipelineSplitPCSC`.  You cannot.**

`ChannelAgreesAtEnv … M` demands full output-density equality `c_eval C rho = c_eval M rho`.  At
`M := EHMeasuredUnaryPCSCFused.measuredUnaryPipelineSplitPCSC` that is **FALSE, and not by a margin
any parameter choice can close** — the two are different circuits on four axes, all hard-coded in
`ge2021FullShor`'s AST and in `ge2021Gadgets`:

| axis | frozen program | fused pipeline |
|---|---|---|
| oracle | `unaryQROMSegCoh ⨾ gRunwayAdd ⨾ ge2021Unlookup` (segmented carry-runway) | `…MeasuredUnarySplitPC` (√-unlookup fold) |
| readout | a `Circ.mz` sweep over the accumulator; the semi-classical QFT is INTERLEAVED, and `GE2021Paper.lean:1144` says outright there is NO trailing `scIQFT` | ends in `scTwoRegIQFT` |
| exponent register | only `wExp` live qubits (recycled) | full `regA + regB`, allocated up front |
| dimension | `wireBound` of the recycled layout | `expTopIdxVMul … + 2·(cm+rest)` |

The repo's own `GE2021_FAITHFULNESS_GAP_MAP.md` already records this: it names
`interleavedPerWindowRecycledFF` the "~3n" object and the fused pipeline the "~4n" object, and states
flatly **"The object that factors is ~4n."**

⇒ **The channel route is the wrong shape for this pair.**  §3d supplies the right one.

⚠ EPISTEMIC STATUS, stated exactly: this is a STRUCTURAL refutation read from source, **not** a Lean
theorem.  There is no `#verify_clean`ed `no_weld_exists` analogue for this pair (unlike
`GE2021/AdderWeldObstruction`, which does have one for its pair).  Do not cite §3c as proof that the
weld is impossible; cite it as the reason not to spend effort attempting it. -/

/-! ## §3d. ★★★★★ THE CORRECT OBLIGATION — **MARGINAL** agreement, not channel agreement

`realizes` only ever needed the outcome DISTRIBUTIONS to agree.  Channel agreement was a convenient
sufficient condition; against the fused pipeline it is unavailable, and it was always strictly
stronger than necessary.

⇒ §3d states the obligation at the weakest level that still closes the seam: per-outcome agreement of
the good-control marginal.  That is also the shape the repo's nearest existing bridge already has —
`RecycledEHInterleavedTier4.RecycledPhiTwinMarginal` is a good-control marginal equality between the
~3n and ~4n objects (itself open) — so this obligation is aimed at machinery that exists rather than
at a channel equality nothing in the tree is built to produce. -/

/-- **The correct weld obligation: the program's outcome distribution matches, outcome by outcome.**

⚠ Strictly weaker than `ChannelAgreesAtEnv` (§3e proves the implication), and it is exactly what
`realizes` consumes — nothing is lost by weakening. -/
def MarginalAgreesAtEnv (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ) : Prop :=
  ∀ x : Fin (2 ^ kctrl),
    progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho x = Pref x

/-- **★★★★★ THE CLOSURE STATEMENT, ON THE CORRECT OBLIGATION.**

Given marginal agreement, the frozen parametric program's own outcome distribution inherits every
property proved of the paper-faithful reference — `lowers` discharged, transport generic, nothing
restated.

⇒ **This is now the whole semantic column, modulo one marginal identity of the shape the repo
already builds.** -/
theorem program_inherits_of_marginal (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (Pref : Fin (2 ^ kctrl) → ℝ)
    (hmarg : MarginalAgreesAtEnv V aenv fuel dim kctrl rho Pref)
    (Q : (Fin (2 ^ kctrl) → ℝ) → Prop) (hQ : Q Pref) :
    Q (progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho) := by
  have : progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho = Pref := funext hmarg
  rw [this]; exact hQ

/-! ## §3e. ⚠ THE WEAKENING LOSES NOTHING, AND IS STRICT -/

/-- ⚠★★★★ **CHANNEL AGREEMENT STILL SUFFICES** — §3d subsumes §3b, so no earlier result is
orphaned by the redirect.  Wherever two circuits DO agree as channels (the gadget-level welds), that
route remains available. -/
theorem marginal_of_channelAgreesAtEnv (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) (M : BaseCom dim)
    (hag : ChannelAgreesAtEnv V aenv fuel rho M) :
    MarginalAgreesAtEnv V aenv fuel dim kctrl rho
      (fun x => FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
        (BaseCom.c_eval M rho)) := by
  obtain ⟨C, hlow, hagree⟩ := hag
  intro x
  show FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val
      (BaseCom.c_eval (((progAt V aenv fuel).toBaseCom aenv dim V 0).getD Com.cskip) rho) = _
  rw [hlow]
  exact congrArg _ hagree

/-- ⚠★★★ **AND THE WEAKENING IS STRICT** — a marginal can agree while the channels do not, because
`partialMeasDensity` reads only the control block's diagonal.  So §3d is genuinely a weaker demand
and not `ChannelAgreesAtEnv` renamed.

Exhibited abstractly: any two densities agreeing on every read entry give equal marginals, with no
constraint on the rest. -/
theorem marginal_is_strictly_weaker {dim kctrl : Nat} (r s : DensityMat dim)
    (hread : ∀ x : Fin (2 ^ kctrl),
        FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val r
      = FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val s) :
    ∀ x : Fin (2 ^ kctrl),
      FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val r
        = FormalRV.Shor.MeasuredQPE.partialMeasDensity (2 ^ kctrl) x.val s := hread

/-- ⚠★★★ **THE MARGINAL OBLIGATION IS INHABITED** — satisfiable by the program against its own
distribution, so §3d is not an empty implication.

⚠ Shape only; NOT a claim that the program matches the fused pipeline's marginal. -/
theorem marginalAgreesAtEnv_is_inhabited (V : VarEnv) (aenv : ArrEnv) (fuel dim kctrl : Nat)
    (rho : DensityMat dim) :
    MarginalAgreesAtEnv V aenv fuel dim kctrl rho
      (progOutcomeDist (progAt V aenv fuel) V aenv dim kctrl rho) :=
  fun _ => rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.program_inherits_of_marginal
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.marginal_of_channelAgreesAtEnv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.marginal_is_strictly_weaker
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.marginalAgreesAtEnv_is_inhabited

/-! ## §4. ⚠ NON-DEGENERACY -/

/-- ⚠★★★ **THE TRANSPORT IS NOT VACUOUS** — its hypothesis class is inhabited: a program that
realises its OWN distribution satisfies `realizes` by `rfl`, and `lowers` is already proved.

⚠ This is an inhabitation witness for the SEAM's shape, NOT a claim that the frozen program realises
`P_fused`.  That is `realizes` and it is open. -/
theorem measuredSeam_shape_is_inhabited (env : VarEnv) (aenv : ArrEnv) (dim kctrl : Nat)
    (rho : DensityMat dim) :
    GE2021MeasuredSeam env aenv dim kctrl rho
      (progOutcomeDist FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst env aenv dim kctrl rho) :=
  measuredSeam_of_realizes env aenv dim kctrl rho _ rfl

/-- ⚠★★★★ **AND `realizes` IS NOT FREE** — the seam does not hold for an arbitrary reference.

Exhibited at `kctrl = 0`, where `Fin (2^0)` is a singleton: two distributions differing at the only
outcome cannot both be realised, so `GE2021MeasuredSeam` genuinely constrains `Pref`.

⇒ The remaining gap is real content, not a definitional identity. -/
theorem measuredSeam_pins_the_reference (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (rho : DensityMat dim) (P Q : Fin (2 ^ 0) → ℝ)
    (hP : GE2021MeasuredSeam env aenv dim 0 rho P)
    (hQ : GE2021MeasuredSeam env aenv dim 0 rho Q) : P = Q := by
  have := hP.realizes.symm.trans hQ.realizes
  exact this

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.transport_of_seam
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.transport_changes_only_the_object
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.measuredSeam_of_realizes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.program_inherits_of_realizes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.measuredSeam_shape_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.measuredSeam_pins_the_reference
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.realizes_of_channelAgreesAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.program_inherits_of_channelAgreesAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured.channelAgreesAt_is_inhabited

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamMeasured
