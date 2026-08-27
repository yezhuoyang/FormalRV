/-
  FormalRV.PPM.Proofs.SmallPauli
  ─────────────────────────────────
  **THE SMALLEST COMPLETE TEST OF THE PROOF PATH — WITH ITS NEGATIVE CONTROLS.**

  `PPM/Examples`' twelve artifacts all compile to MEASUREMENT gadgets, so none of them can be
  discharged until the quarter-rotation channel identity exists at arbitrary wires.  That makes
  them a bad first test of the machinery: a failure there is indistinguishable from the missing
  physics.  `90_Pauli` is the smallest program the EXACT theory can carry end to end —

      program[q: n]:  X(0)        ⟶        program[q: n, c: 0]:  frame X q[0]

  — one Pauli, one wire, no loop, no call, no measurement.

  ## ★★★ WHAT IS PROVED HERE

  | § | claim |
  |---|---|
  | §2 | the artifact **IS** the compilation of the `.prog` (`decide`, both sides parses of files) |
  | §3 | the compiled channel **IS** the source channel (`hLower` at `J = id`) |
  | §4 | ⚠ THE NEGATIVE CONTROLS — two artifacts that are WRONG, and the gates REFUTE them |

  ## ⚠⚠ WHY §4 IS NOT OPTIONAL

  §2 and §3 are both existence/equality statements, and this tree has shipped several that were
  green because nothing could fail them.  So two artifacts are shipped ALONGSIDE the good one,
  hand-written to be wrong in the two ways that matter and **still parse**:

  | file | defect |
  |---|---|
  | `Adversarial/90_PauliBadAxis.qppm` | `frame Z q[0]` — right wire, WRONG PAULI |
  | `Adversarial/90_PauliBadWire.qppm` | `frame X q[1]` — right Pauli, WRONG WIRE |

  Each carries the SAME spec block as the good artifact, so each CLAIMS to implement `X` on wire 0.
  §4 shows `decide` refutes both.  A gate that cannot fail is not a gate.
-/
import FormalRV.PPM.Proofs.ExactLowering
import FormalRV.PPM.Proofs.TransportDriver
import FormalRV.QParamSpecPPM.DJTransport
-- ★ THE `.prog` TRIPLE, PROVED — so §7's assembly assumes nothing.
import FormalRV.QParamSpec.Corpus.Small.Proof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.SmallPauli

-- ⚠ AFTER THE MOVE UNDER `PPM/`, `Obligation.…` / `CompilerCorrect.…` no longer resolve
--   relatively — this file used to sit in `FormalRV.QParamSpecPPM.*`.
open FormalRV.QParamSpecPPM
-- ★ for `valN_pow` / `valN_lit` / `valN_toN` — the binder bound `2^n` must be EVALUATED.
open FormalRV.QParamSpec.CorpusRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.Framework
open FormalRV.PPM.Proofs.ExactLowering
open FormalRV.PPM.Proofs.TransportDriver
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)

/-! ## §1 THE BINDINGS — every one a parse of a file on disk -/

prog_def      pauliProgC from "FormalRV/QParamSpec/Corpus/Small/90_Pauli.prog"
qppm_file_def pauliQppm  from "FormalRV/PPM/Examples/90_Pauli.qppm"

-- ⚠ THE TWO WRONG ONES.  Bound the SAME way as the good one, so nothing about the binding
--   distinguishes them — only the theorems do.
qppm_file_def badAxisQppm from "FormalRV/PPM/Examples/Adversarial/90_PauliBadAxis.qppm"
qppm_file_def badWireQppm from "FormalRV/PPM/Examples/Adversarial/90_PauliBadWire.qppm"

/-! ## §2 ★★★★ THE ARTIFACT IS THE COMPILATION -/

theorem pauli_artifact_is_the_compilation :
    (compilePPM pauliProgC).map railNorm = some pauliQppm.prog := by decide

/-! ## §3 ★★★★★ THE CHANNELS AGREE — `hLower` AT `J = id`

★ `X(0)` compiles to `frame X q[0]`, which `toCircFresh` lowers to
`Circ.seq Circ.skip (Circ.X (add (lit 0) (lit 0)))` — the `skip` is `frameCirc`'s `foldl` seed and
the `add (lit 0)` is the placement offset.  Neither is in the source, and `ExactLowering` §4b
discharges both. -/

/-- Both sides, pinned to the shape `ExactLowering.cEq_frameX_cell` is about — by `decide`, so §3
is about the FILES and not about a shape that might occur nowhere. -/
theorem pauli_shapes :
    (Circ.X (GExpr.lit 0)) = pauliProgC
  ∧ (some (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) (GExpr.lit 0)))))
      = toCircFresh (.lit 0) (.lit 0) (.lit 0) pauliQppm.prog := by
  constructor <;> decide

/-- ★★★★★ **THE COMPILED PROGRAM AND THE SOURCE PROGRAM HAVE THE SAME CHANNEL.** -/
theorem pauli_channels_agree {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ Cp Cs : BaseCom dim,
      (toCircFresh (.lit 0) (.lit 0) (.lit 0) pauliQppm.prog).bind
          (fun c => c.toBaseCom aenv dim env off) = some Cp
      ∧ pauliProgC.toBaseCom aenv dim env off = some Cs
      ∧ CEq Cp Cs := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := cEq_frameX_cell (dim := dim) aenv env off (GExpr.lit 0)
  refine ⟨X, Y, ?_, ?_, hXY⟩
  · rw [← pauli_shapes.2]; exact hX
  · rw [← pauli_shapes.1]; exact hY

/-! ## §4 ⚠⚠⚠ THE NEGATIVE CONTROLS — THE GATE IS SHOWN FAILING

★ Both wrong artifacts PARSE (they are bound in §1 exactly like the good one) and both carry the
same `spec program` block, so nothing short of the actual obligation separates them from the
truth.  `decide` REFUTES each. -/

/-- ⚠ WRONG PAULI — `frame Z q[0]` where the source is `X(0)`. -/
theorem badAxis_is_not_the_compilation :
    (compilePPM pauliProgC).map railNorm ≠ some badAxisQppm.prog := by decide

/-- ⚠ WRONG WIRE — `frame X q[1]` where the source acts on wire 0. -/
theorem badWire_is_not_the_compilation :
    (compilePPM pauliProgC).map railNorm ≠ some badWireQppm.prog := by decide

/-- ⚠⚠ **AND THE TWO WRONG ARTIFACTS ARE NOT WRONG *BY BEING UNPARSEABLE*.**  Each has a program
body, so the refutations above are about CONTENT.  Without this a reader could suspect the negative
controls fail for a boring reason — a missing file reads as an empty program, and an empty program
would be refuted too. -/
theorem bad_artifacts_are_real_programs :
    badAxisQppm.prog ≠ PPMSymN.nop ∧ badWireQppm.prog ≠ PPMSymN.nop := by
  constructor <;> decide

/-- ⚠⚠⚠ **AND THE THREE ARTIFACTS ARE PAIRWISE DIFFERENT PROGRAMS**, so §4's two refutations are
not one fact counted twice, and neither wrong file is accidentally equal to the good one. -/
theorem the_three_artifacts_differ :
    pauliQppm.prog ≠ badAxisQppm.prog
  ∧ pauliQppm.prog ≠ badWireQppm.prog
  ∧ badAxisQppm.prog ≠ badWireQppm.prog := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §5 ★★★★★ THE LADDER — SEQUENCE, PARAMETRIC LOOP, PARAMETRIC CONDITIONAL

★★ EACH RUNG ADDS EXACTLY ONE CONSTRUCTOR, so a failure names the arm that failed.  §3 exercised
the LEAF alone; these exercise `seq`, `forRange` and `ite` on top of it.

| rung | program | the arm it forces |
|---|---|---|
| `90_Pauli` | `X(0)` | the leaf |
| `91_PauliSeq` | `X(0); X(1)` | `circAgree_seq` |
| `92_PauliLoop` | `for 0≤i<n: X(i)` | `circAgree_forRange` — **the first PARAMETRIC rung** |
| `93_PauliCond` | `for 0≤i<n: if bit(cst,i): X(i)` | `circAgree_ite` |

★ `92` and `93` are families indexed by `n` (and `cst`), so no finite computation discharges them —
they are exactly what the loop induction exists for.  `93` is the general form of the four
pure-frame gadgets already in the corpus (`ccPrepareConstRead`, `prepConst`, `cPrepConst`). -/

prog_def      seqProgC  from "FormalRV/QParamSpec/Corpus/Small/91_PauliSeq.prog"
prog_def      loopProgC from "FormalRV/QParamSpec/Corpus/Small/92_PauliLoop.prog"
prog_def      condProgC from "FormalRV/QParamSpec/Corpus/Small/93_PauliCond.prog"
qppm_file_def seqQppm   from "FormalRV/PPM/Examples/91_PauliSeq.qppm"
qppm_file_def loopQppm  from "FormalRV/PPM/Examples/92_PauliLoop.qppm"
qppm_file_def condQppm  from "FormalRV/PPM/Examples/93_PauliCond.qppm"

qppm_file_def loopBadQppm from "FormalRV/PPM/Examples/Adversarial/92_PauliLoopBadBound.qppm"
qppm_file_def condBadQppm from "FormalRV/PPM/Examples/Adversarial/93_PauliCondBadPolarity.qppm"

/-! ### §5a EACH ARTIFACT IS THE COMPILATION OF ITS `.prog` -/

theorem seq_artifact_is_the_compilation :
    (compilePPM seqProgC).map railNorm = some seqQppm.prog := by decide

theorem loop_artifact_is_the_compilation :
    (compilePPM loopProgC).map railNorm = some loopQppm.prog := by decide

theorem cond_artifact_is_the_compilation :
    (compilePPM condProgC).map railNorm = some condQppm.prog := by decide

/-! ### §5b THE SHAPES, TRANSCRIBED FROM `scripts/ProbeSmallShapes.lean` AND DECIDED -/

theorem seq_shapes :
    seqProgC = Circ.seq (Circ.X (.lit 0)) (Circ.X (.lit 1))
  ∧ toCircFresh (.lit 0) (.lit 0) (.lit 0) seqQppm.prog
      = some (Circ.seq (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.lit 0))))
                       (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.lit 1))))) := by
  constructor <;> decide

theorem loop_shapes :
    loopProgC = Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
  ∧ toCircFresh (.lit 0) (.lit 0) (.lit 0) loopQppm.prog
      = some (Circ.forRange "i" (.lit 0) (.var "n")
                (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.var "i"))))) := by
  constructor <;> decide

theorem cond_shapes :
    condProgC = Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.ite (GPred.testBit (.var "cst") (.var "i")) (Circ.X (.var "i")) Circ.skip)
  ∧ toCircFresh (.lit 0) (.lit 0) (.lit 0) condQppm.prog
      = some (Circ.forRange "i" (.lit 0) (.var "n")
                (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
                  (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.var "i")))) Circ.skip)) := by
  constructor <;> decide

/-! ### §5c ★★★★★ THE CHANNELS AGREE, ON EVERY RUNG -/

theorem seq_channels_agree {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    CircAgree aenv dim env off
      (Circ.seq (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.lit 0))))
                (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.lit 1)))))
      seqProgC := by
  rw [seq_shapes.1]
  exact circAgree_seq (circAgree_frameX _) (circAgree_frameX _)

/-- ★★★★★ **THE FIRST PARAMETRIC RUNG** — one theorem for every `n` at once. -/
theorem loop_channels_agree {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    CircAgree aenv dim env off
      (Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.var "i")))))
      loopProgC := by
  rw [loop_shapes.1]
  exact circAgree_forRange (fun _ => circAgree_frameX _)

/-- ★★★★★ **LOOP + COMPILE-TIME CONDITIONAL** — the shape the real corpus's constant-loaders use.
★ BOTH branches are discharged: the `then` by the leaf, the `else` by `circAgree_skip`. -/
theorem cond_channels_agree {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    CircAgree aenv dim env off
      (Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
          (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.var "i")))) Circ.skip))
      condProgC := by
  rw [cond_shapes.1]
  exact circAgree_forRange (fun _ => circAgree_ite (circAgree_frameX _) circAgree_skip)

/-! ### §5d ⚠⚠⚠ THE NEGATIVE CONTROLS FOR THE PARAMETRIC RUNGS

★ THESE ARE THE ONES THAT MATTER MOST.  A wrong FIXED circuit is caught by almost anything; a wrong
LOOP BOUND or a flipped CONDITIONAL POLARITY produces a program that is right at some parameter
points and wrong at others, which is exactly the failure a finite check cannot see.

| file | defect | why it is nasty |
|---|---|---|
| `92_PauliLoopBadBound` | `for 0 ≤ i < n-1` | agrees with the truth at **no** `n`, but its RESOURCE line still says `frame: n` |
| `93_PauliCondBadPolarity` | `if bit(cst,i) = 0` | flips the COMPLEMENT — correct exactly when `cst` has every bit set | -/

theorem loopBad_is_not_the_compilation :
    (compilePPM loopProgC).map railNorm ≠ some loopBadQppm.prog := by decide

theorem condBad_is_not_the_compilation :
    (compilePPM condProgC).map railNorm ≠ some condBadQppm.prog := by decide

/-- ⚠⚠ AND AGAIN, NEITHER IS WRONG *BY BEING EMPTY* — both are real loops. -/
theorem parametric_bad_artifacts_are_real_programs :
    loopBadQppm.prog ≠ PPMSymN.nop ∧ condBadQppm.prog ≠ PPMSymN.nop := by
  constructor <;> decide

/-- ⚠⚠⚠ **AND THE POLARITY CONTROL IS NOT CAUGHT BY A COUNT.**  `93_PauliCondBadPolarity` emits a
`frame` on the complement of the right wires, so at `cst` with half its bits set it emits the SAME
NUMBER of instructions as the truth.  Its `resource` line is byte-identical to the good artifact's.
⇒ the refutation above is a statement about the PROGRAM, and no resource gate could have made it. -/
theorem polarity_control_has_the_same_spec_text :
    (condQppm.specs.find? (fun s => s.1 == "program")).map Prod.snd
      = (condBadQppm.specs.find? (fun s => s.1 == "program")).map Prod.snd := by decide

/-! ## §6 ★★★★ RUNG 5 — **A GADGET CALL**, AND WHAT IT REVEALED

`94_PauliCall` is `93_PauliCond`'s body moved behind a gadget boundary, so anything that changes is
attributable to the CALL and not to the content.

⚠⚠⚠ **AND SOMETHING DOES CHANGE: THE TWO RAILS INLINE DIFFERENTLY.**  A `.call` is refused by both
`Circ.toBaseCom` and `toCircFresh`, so each rail inlines first — with a DIFFERENT function.
Measured by `scripts/ProbeCallInlining.lean` at `n = 3, cst = 5`:

    .prog, after `elabAt`:              seq (seq (seq skip (X 0)) skip) (X 2)
    .qppm, after `toCircFreshInlined`:  forRange "i" 0 n (ite (testBit cst i) (seq skip (X (0+i))) skip)

★ **`elabAt` UNROLLS AND RESOLVES; `toCircFreshInlined` KEEPS THE PROGRAM PARAMETRIC.**  Both are
correct — at `cst = 5 = 0b101` the unrolled form really is `X(0)` and `X(2)` — but they are not the
same TERM, and no shape pin can relate them: one is a family, the other is one member of it.

⇒ **THIS IS WHY RUNGS 90–93 COULD NOT HAVE FOUND IT.**  None of them has a call, so both rails
agreed structurally and `CircAgree` could be established by transcribing shapes.  Here it cannot.

⇒ WHAT IT COSTS: `hLower` for a call-carrying unit needs a lemma that `elabAt` PRESERVES THE
CHANNEL — `toBaseCom (elabAt genv aenv f env c) env ≐ toBaseCom c env` — because `toBaseCom` does
its own unrolling of `forRange` (the `List.foldl` §4 is about) and would otherwise be unrolling a
circuit `elabAt` has already unrolled.  That lemma does not exist and is now the named next step.
**So rung 5's channel agreement is NOT proved here, and this section says so rather than
substituting a weaker statement that would look like it.** -/

prog_def      callProgC from "FormalRV/QParamSpec/Corpus/Small/94_PauliCall.prog"
qppm_file_def callQppm  from "FormalRV/PPM/Examples/94_PauliCall.qppm"
qppm_file_def callBadQppm from "FormalRV/PPM/Examples/Adversarial/94_PauliCallBadArg.qppm"

/-- ★★★ **THE CALL SURVIVES COMPILATION AS A CALL** — `Circ.toPPMSymN` is structure-preserving, so
the artifact still names `loadConst` rather than a flattened trace of it.  ⚠ That is the property
the ORIGINAL emitter lacked: it went through `eventsIn`, which inlines, and `20_Grover`'s seven
gadgets came out as zero. -/
theorem call_artifact_is_the_compilation :
    (compilePPM callProgC).map railNorm = some callQppm.prog := by decide

/-- ⚠ THE NEGATIVE CONTROL FOR THE CALL RUNG — the constant is dropped to `0` at the CALL SITE, so
the gadget is right and the program is wrong.  ★ This is the defect class the record-base bug
actually was (`emitter-read-the-prog-through-the-wrong-door`): one argument, everything else
identical. -/
theorem callBad_is_not_the_compilation :
    (compilePPM callProgC).map railNorm ≠ some callBadQppm.prog := by decide

/-- ⚠⚠ AND THE TWO CALL ARTIFACTS SHARE THEIR GADGET — so the refutation above is about the CALL
SITE, not about the gadget body.  Without this the control could be passing for the wrong reason. -/
theorem call_control_differs_only_at_the_call_site :
    (callQppm.gadgets.map (fun g => (g.name, g.body)))
        = (callBadQppm.gadgets.map (fun g => (g.name, g.body)))
  ∧ callQppm.prog ≠ callBadQppm.prog := by
  constructor <;> decide

/-! ## §7 ★★★★★★ **`90_Pauli.qppm` ⊨ ITS OWN SPEC — THE FILE IS CLOSED.**

Every link is discharged and NONE is assumed:

| link | where |
|---|---|
| the artifact IS the compilation of the `.prog` | §2 `pauli_artifact_is_the_compilation` |
| the compiled channel IS the source channel | §3 `pauli_channels_agree` |
| the `.prog` triple | `Corpus.Small.Proof.pauli_correct` — **proved, not assumed** |
| the precondition is satisfiable | `Corpus.Small.pauli_pre_is_satisfiable` |
| ⇒ the `.qppm` obligation | §7 below |

★ The meta theorem is entitled to ASSUME `hSrc`; here it is supplied by a proof, so the `.qppm`
obligation rests on nothing. -/

open FormalRV.QParamSpec.Corpus.Small in
/-- `90_Pauli`'s program contains no `.call`, so inlining is the identity — and `ppmDenote` goes
through `toCircFreshInlined`, which is `toCircFresh ∘ inlineCalls`.  ⚠ `inlineCalls` matches on
FUEL first, so this needs a case split rather than `rfl`. -/
theorem pauli_inline_id (genv : PPMGadgetEnv) (ifuel : Nat) :
    inlineCalls genv ifuel pauliQppm.prog = pauliQppm.prog := by
  cases ifuel <;> rfl

open FormalRV.QParamSpec.Corpus.Small in
open FormalRV.QParamSpec.QParamSpec in
/-- ★★★★★★ **THE `.qppm` SATISFIES THE SPEC IT SHIPS WITH.** -/
theorem pauli_qppm_spec_holds (de : DefEnv) (fuel : Nat) (genv : PPMGadgetEnv) (ifuel : Nat)
    (aenv : ArrEnv) :
    Obligation.ppmSpecSat pauliReq de fuel genv ifuel aenv (.lit 0) (.lit 0) (.lit 0)
      pauliQppm.prog := by
  -- ★ THROUGH §4g's DRIVER — same route as the other three rungs.
  -- ⚠ `pauli_shapes.2` is stated `some … = toCircFresh …` (it predates the driver), so `.symm`.
  refine ppmSpecSat_of_circAgree (src := pauliProgC) (compiled := _)
    (pauli_inline_id genv ifuel) pauli_shapes.2.symm
    (fun dim env => by
      rw [← pauli_shapes.1]; exact cEq_frameX_cell aenv env 0 (GExpr.lit 0))
    (fun post hE => ?_) (fun dim env hpre Cs hs => ?_)
  · -- (3) the `ensures` names a BAND
    rw [pauli_ensures] at hE
    cases hE
    rfl
  · -- (4) THE SOURCE TRIPLE — proved, not assumed
    have h0 : 0 < dim := pauli_pre_gives_dim_pos de fuel dim _ hpre
    have hCs : Cs = Com.embedU (BaseUCom.X 0) := by
      rw [← pauli_shapes.1] at hs
      exact (Option.some.inj hs).symm
    rw [hCs]
    exact pauli_correct de fuel _ dim h0

/-! ## §8 ★★★★★★ **`91_PauliSeq.qppm` ⊨ ITS OWN SPEC — THE SECOND FILE CLOSED.**

★ Identical assembly to §7 with the SEQUENCE arm doing the work, which is the point: the rungs
differ by one constructor and the closing argument does not change. -/

open FormalRV.QParamSpec.Corpus.Small in
/-- ⚠ TWO `cases`, NOT ONE.  `inlineCalls`' `.app` arm recurses on both children with the fuel
already DECREMENTED, so at `ifuel = k+1` the leaves are visited at symbolic `k` and do not reduce
until `k` is itself split.  `90_Pauli` needed only one split because its program is a single leaf. -/
theorem seq_inline_id (genv : PPMGadgetEnv) (ifuel : Nat) :
    inlineCalls genv ifuel seqQppm.prog = seqQppm.prog := by
  rcases ifuel with _ | _ | j <;> rfl

open FormalRV.QParamSpec.Corpus.Small in
open FormalRV.QParamSpec.QParamSpec in
/-- ★★★★★★ **`91_PauliSeq.qppm` SATISFIES THE SPEC IT SHIPS WITH.** -/
theorem seq_qppm_spec_holds (de : DefEnv) (fuel : Nat) (genv : PPMGadgetEnv) (ifuel : Nat)
    (aenv : ArrEnv) :
    Obligation.ppmSpecSat seqReq de fuel genv ifuel aenv (.lit 0) (.lit 0) (.lit 0)
      seqQppm.prog := by
  -- ★ THROUGH §4g's DRIVER — same route as the other three rungs.
  refine ppmSpecSat_of_circAgree (src := seqProgC) (compiled := _)
    (seq_inline_id genv ifuel) seq_shapes.2
    (fun dim env => seq_channels_agree (dim := dim) aenv env 0)
    (fun post hE => ?_) (fun dim env hpre Cs hs => ?_)
  · rw [seq_ensures] at hE
    cases hE
    rfl
  · have h1 : 1 < dim := seq_pre_gives_dim_gt_one de fuel dim _ hpre
    have hCs : Cs = Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 1)) := by
      rw [seq_shapes.1] at hs
      exact (Option.some.inj hs).symm
    rw [hCs]
    exact seq_correct de fuel _ dim h1

/-! ## §9 ★★★★★★ **`92_PauliLoop.qppm` ⊨ ITS OWN SPEC — THE FIRST *PARAMETRIC* FILE CLOSED.**

★★ THIS IS THE RUNG THE WELD EXISTS FOR.  Under the old `ppmSpecSat` — `env` and `e` quantified
independently — this was UNPROVABLE: the loop's trip count came from `env` and the band's width from
`e`, and nothing made them the same number.  `Obligation.ctxOfEnv_lookupVar` is what closes it. -/

/-- The loop block's `requires`, pinned here rather than in `Corpus/Small/Proof.lean` — that file
is under concurrent edit and this is a one-line `rfl` against the same parse. -/
theorem loop_requires_pin :
    FormalRV.QParamSpec.Corpus.Small.loopReq.requires
      = FormalRV.QParamSpec.QParamSpec.SProp'.and
          (.cmp .lt (.lit 0) (.var "n")) (.cmp .le (.var "n") (.var "dim")) := rfl

open FormalRV.QParamSpec.Corpus.Small in
theorem loop_inline_id (genv : PPMGadgetEnv) (ifuel : Nat) :
    inlineCalls genv ifuel loopQppm.prog = loopQppm.prog := by
  rcases ifuel with _ | _ | j <;> rfl

open FormalRV.QParamSpec.Corpus.Small in
open FormalRV.QParamSpec.QParamSpec in
/-- The loop's `.prog` circuit lowers to the `Com`-level fold `loop_correct` is stated over.
⚠ `toBaseCom` emits the wire as `0 + (0 + k)` — the placement offset plus the loop variable's own
`lo + k` — so the cells need `Nat.zero_add` twice before they match. -/
theorem loop_src_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) :
    loopProgC.toBaseCom aenv dim env 0
      = some ((List.range ((GExpr.var "n").eval env aenv)).foldl
                (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip) := by
  rw [loop_shapes.1]
  have h := toBaseCom_forRange_cells (dim := dim) aenv env 0 "i" (.lit 0) (.var "n")
    (Circ.X (GExpr.var "i")) (fun k => Com.embedU (BaseUCom.X k))
    (fun k => by simp [Circ.toBaseCom, GExpr.eval])
  simpa using h

open FormalRV.QParamSpec.Corpus.Small in
open FormalRV.QParamSpec.QParamSpec in
/-- ★★★★★★ **`92_PauliLoop.qppm` SATISFIES THE SPEC IT SHIPS WITH — AT EVERY `n`.**

★★ THE FIRST *PARAMETRIC* `.qppm` CLOSED.  Under the old `ppmSpecSat` this was UNPROVABLE: the
loop's trip count came from `env`, the band's width from a free `e`, and nothing made them the same
number.  `Obligation.ctxOfEnv_lookupVar` is what closes it. -/
theorem loop_qppm_spec_holds (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv) (ifuel : Nat)
    (aenv : ArrEnv) :
    Obligation.ppmSpecSat loopReq de F genv ifuel aenv (.lit 0) (.lit 0) (.lit 0)
      loopQppm.prog := by
  -- ★ THROUGH §4g's DRIVER: `hInline`/`hShape`/`hAgree` are absorbed, and what is written
  --   below is the CONTENT — the `ensures` arm and the `.prog` triple at the welded point.
  refine ppmSpecSat_of_circAgree (src := loopProgC) (compiled := _)
    (loop_inline_id genv ifuel) loop_shapes.2 (fun dim env => loop_channels_agree (dim := dim) aenv env 0)
    (fun post hE => ?_) (fun dim env hpre Cs hs => ?_)
  · rw [loop_ensures] at hE
    cases hE
    rfl
  · -- ★ THE WELD IN USE: the band's `n` and the loop's `n` are the SAME lookup.
    have hlk : (Obligation.ctxOfEnv dim env).lookupVar "n"
        = (((GExpr.var "n").eval env aenv : ℕ) : ℂ) :=
      Obligation.ctxOfEnv_lookupVar dim env aenv "n" (by decide)
    have hdim : (GExpr.var "n").eval env aenv ≤ dim := by
      -- ⚠ THE BINDER'S BOUND IS `2^n`, A ℂ-VALUED POWER.  `simp` will not show it POSITIVE, so
      --   the witness `v = 0` needs the bound EVALUATED first — same `pow` obstacle rung 4's
      --   satisfiability hit.
      have hb : SExpr.evalF de F (Obligation.ctxOfEnv dim env)
          ((SExpr.lit 2).pow (SExpr.var "n"))
          = ((2 ^ ((GExpr.var "n").eval env aenv) : ℕ) : ℂ) :=
        valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hlk)
      have hpos : 0 < toN (SExpr.evalF de F (Obligation.ctxOfEnv dim env)
          ((SExpr.lit 2).pow (SExpr.var "n"))) := by
        rw [valN_toN hb]; exact Nat.two_pow_pos _
      have h1 : SProp'.holds de F
          ((Obligation.ctxOfEnv dim env).withVar "v" ((0 : ℕ) : ℂ))
          loopReq.requires := hpre 0 hpos
      rw [loop_requires_pin] at h1
      obtain ⟨_, hnd⟩ := h1
      simp only [SProp'.holds, SExpr.evalF, CmpOp.rel,
                 withVar_lookupVar_ne _ _ _ _ (by decide : ¬ ("v" = "n")),
                 withVar_lookupVar_ne _ _ _ _ (by decide : ¬ ("v" = "dim")),
                 hlk, ctxOfEnv_lookupVar_dim] at hnd
      simpa [toI_natCast] using hnd
    have hCs : Cs = (List.range ((GExpr.var "n").eval env aenv)).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip := by
      rw [loop_src_lowers aenv env] at hs
      exact (Option.some.inj hs).symm
    rw [hCs]
    exact loop_correct de F _ dim _ hlk hdim


/-! ## §10 ★★★★★★ **`93_PauliCond.qppm` ⊨ ITS OWN SPEC — LOOP + COMPILE-TIME CONDITIONAL.**

★ The same five steps as §9, with `circAgree_ite` doing the extra work.  ⚠ The cell is now an
`ite` whose predicate `GPred.testBit cst i` is evaluated in the ENVIRONMENT, so each trip lowers to
`embedU (X k)` or to `cskip` — and BOTH arms have to be produced, which is what makes this rung
different from §9 rather than merely longer. -/

open FormalRV.QParamSpec.Corpus.Small in
theorem cond_inline_id (genv : PPMGadgetEnv) (ifuel : Nat) :
    inlineCalls genv ifuel condQppm.prog = condQppm.prog := by
  rcases ifuel with _ | _ | _ | j <;> rfl

theorem cond_requires_pin :
    FormalRV.QParamSpec.Corpus.Small.condReq.requires
      = FormalRV.QParamSpec.QParamSpec.SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (FormalRV.QParamSpec.QParamSpec.SProp'.and (.cmp .le (.var "n") (.var "dim"))
            (.cmp .lt (.var "cst") ((FormalRV.QParamSpec.QParamSpec.SExpr.lit 2).pow (.var "n")))) :=
  rfl

open FormalRV.QParamSpec.Corpus.Small in
open FormalRV.QParamSpec.QParamSpec in
/-- The conditional loop's `.prog` circuit lowers to the `Com`-fold `cond_correct` is stated over. -/
theorem cond_src_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) :
    condProgC.toBaseCom aenv dim env 0
      = some ((List.range ((GExpr.var "n").eval env aenv)).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
                   then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip) := by
  rw [cond_shapes.1]
  have h := toBaseCom_forRange_cells (dim := dim) aenv env 0 "i" (.lit 0) (.var "n")
    (Circ.ite (GPred.testBit (.var "cst") (.var "i")) (Circ.X (.var "i")) Circ.skip)
    (fun k => if Nat.testBit ((GExpr.var "cst").eval env aenv) k
              then Com.embedU (BaseUCom.X k) else Com.cskip)
    -- ⚠ `toBaseCom`'s `.ite` arm gives `if p then some A else some B`, while the cell wants
    --   `some (if p then A else B)` — `Option` has to be pushed THROUGH the conditional, which is
    --   what `split` does.  A `by_cases` on the predicate does not help: after `simp` the test is
    --   the raw environment lookup, not the `GExpr.eval` the hypothesis was stated about.
    (fun k => by
      -- the loop variable is bound in the cell's OWN environment, so `"i"` reads back as `0 + k`
      -- and `"cst"` steps past it; `Nat.zero_add` then matches the wire.
      simp [Circ.toBaseCom, GPred.eval, GExpr.eval, List.find?_cons,
            show ("i" == "cst") = false from by decide,
            show ("i" == "i") = true from by decide,
            Nat.zero_add]
      split <;> rfl)
  simpa using h

open FormalRV.QParamSpec.Corpus.Small in
open FormalRV.QParamSpec.QParamSpec in
/-- ★★★★★★ **`93_PauliCond.qppm` SATISFIES THE SPEC IT SHIPS WITH — at every `n` and every `cst`.** -/
theorem cond_qppm_spec_holds (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv) (ifuel : Nat)
    (aenv : ArrEnv) :
    Obligation.ppmSpecSat condReq de F genv ifuel aenv (.lit 0) (.lit 0) (.lit 0)
      condQppm.prog := by
  -- ★ THROUGH §4g's DRIVER: `hInline`/`hShape`/`hAgree` are absorbed, and what is written
  --   below is the CONTENT — the `ensures` arm and the `.prog` triple at the welded point.
  -- ★★ THROUGH THE GENERAL DRIVER (`TransportDriver` §7), NOT `ExactLowering`'s.  ⚠ The `hW`
  --   obligation — "the `ensures` is a writer" — IS GONE: it existed only because the old path
  --   routed through `ppmSpecSat_of_resourceLocal`, whose junk argument is about the writer arm.
  --   The transport treats both arms uniformly, so a general-ket `ensures` is in scope now too.
  refine ppmSpecSat_of_circAgree_gen (src := condProgC) (compiled := _)
    (cond_inline_id genv ifuel) cond_shapes.2
    (fun dim env => cond_channels_agree (dim := dim) aenv env 0)
    (fun dim env hpre Cs hs => ?_)
  · have hlkN : (Obligation.ctxOfEnv dim env).lookupVar "n"
        = (((GExpr.var "n").eval env aenv : ℕ) : ℂ) :=
      Obligation.ctxOfEnv_lookupVar dim env aenv "n" (by decide)
    have hlkC : (Obligation.ctxOfEnv dim env).lookupVar "cst"
        = (((GExpr.var "cst").eval env aenv : ℕ) : ℂ) :=
      Obligation.ctxOfEnv_lookupVar dim env aenv "cst" (by decide)
    have hb : SExpr.evalF de F (Obligation.ctxOfEnv dim env)
        ((SExpr.lit 2).pow (SExpr.var "n"))
        = ((2 ^ ((GExpr.var "n").eval env aenv) : ℕ) : ℂ) :=
      valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hlkN)
    have hpos : 0 < toN (SExpr.evalF de F (Obligation.ctxOfEnv dim env)
        ((SExpr.lit 2).pow (SExpr.var "n"))) := by
      rw [valN_toN hb]; exact Nat.two_pow_pos _
    have hdim : (GExpr.var "n").eval env aenv ≤ dim := by
      have h1 : SProp'.holds de F
          ((Obligation.ctxOfEnv dim env).withVar "v" ((0 : ℕ) : ℂ))
          condReq.requires := hpre 0 hpos
      rw [cond_requires_pin] at h1
      obtain ⟨_, hnd, _⟩ := h1
      simp only [SProp'.holds, SExpr.evalF, CmpOp.rel,
                 withVar_lookupVar_ne _ _ _ _ (by decide : ¬ ("v" = "n")),
                 withVar_lookupVar_ne _ _ _ _ (by decide : ¬ ("v" = "dim")),
                 hlkN, ctxOfEnv_lookupVar_dim] at hnd
      simpa [toI_natCast] using hnd
    have hCs : Cs = (List.range ((GExpr.var "n").eval env aenv)).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
           then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip := by
      rw [cond_src_lowers aenv env] at hs
      exact (Option.some.inj hs).symm
    rw [hCs]
    exact cond_correct de F _ dim _ _ hlkN hlkC hdim


/-! ## §11 ★★★★★★ **THE CALLER CITES THE CALLEE — NO INLINING IN THE PROOF.**

★★ `94_PauliCall`'s program is one call.  Its proof does NOT look inside `loadConst`: it rewrites
the call to the callee's SUBSTITUTED BODY (§4h) and then observes that the body is `93_PauliCond`'s
program, about which everything is already known.  Two rewrites, and the callee is never unrolled.

⚠ THIS IS THE SHAPE THE REAL CORPUS NEEDS.  `70_Gidney2025` has 50 gadgets and 44 loops; a proof
that inlined would not finish.  A proof that cites contracts is linear in the number of gadgets. -/

open FormalRV.QParamSpec.Corpus.Small in
/-- The callee's body, named so the rewrite below has something to point at. -/
def lcBody : PPMSymN :=
  ((callQppm.gadgets.find? (fun g => g.name == "loadConst")).map (fun g => g.body)).getD .nop

open FormalRV.QParamSpec.Corpus.Small in
/-- ★★★ **THE CALL, RESOLVED TO THE CALLEE — and the callee IS rung 4's program.** -/
theorem call_inlines_to_cond (fuel : Nat) :
    inlineCalls callQppm.gadgets (fuel + 1) callQppm.prog = condQppm.prog := by
  have hprog : callQppm.prog
      = PPMSymN.call "loadConst" [GExpr.var "n", GExpr.var "cst"] MapExpr.idM := by decide
  have hg : callQppm.gadgets.find? (fun g => g.name == "loadConst")
      = some ⟨"loadConst", ["w", "k"], lcBody⟩ := rfl
  have hsub : PPMSymN.substE ((["w", "k"]).zip [GExpr.var "n", GExpr.var "cst"]) lcBody
      = condQppm.prog := by decide
  rw [hprog, inlineCalls_call_idM callQppm.gadgets fuel "loadConst" ["w", "k"]
        [GExpr.var "n", GExpr.var "cst"] lcBody hg, hsub, cond_inline_id]


theorem call_requires_pin :
    FormalRV.QParamSpec.Corpus.Small.callProgReq.requires
      = FormalRV.QParamSpec.QParamSpec.SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (FormalRV.QParamSpec.QParamSpec.SProp'.and (.cmp .le (.var "n") (.var "dim"))
            (.cmp .lt (.var "cst") ((FormalRV.QParamSpec.QParamSpec.SExpr.lit 2).pow (.var "n")))) :=
  rfl

open FormalRV.QParamSpec.Corpus.Small in
open FormalRV.QParamSpec.QParamSpec in
/-- ★★★★★★ **`94_PauliCall.qppm` SATISFIES ITS SPEC — THROUGH A GADGET CALL, WITHOUT INLINING IT.**

★ READ THE PROOF TERM.  `call_inlines_to_cond` resolves the call (§4h) and hands the driver the
CALLEE's body; `cond_shapes.2` / `cond_channels_agree` / `cond_src_lowers` are rung 4's, reused
VERBATIM because `hsub` DECIDED that the substituted body is rung 4's program; and the triple is
`callProg_correct`, which is itself `constLoad_row` — a contract, cited.  At no point does this
proof unroll `loadConst`, and at no point does it unroll the loop inside it.

⚠ THE FUEL IS `ifuel + 1`, NOT `ifuel`.  `inlineCalls` matches on fuel first, so at fuel `0` the
call is not resolved at all and the statement would be FALSE.  The `+1` is the caller's one step;
everything below it is the callee's budget. -/
theorem call_qppm_spec_holds (F : Nat) (ifuel : Nat) (aenv : ArrEnv) :
    Obligation.ppmSpecSat callProgReq callDefs F callQppm.gadgets (ifuel + 1) aenv
      (.lit 0) (.lit 0) (.lit 0) callQppm.prog := by
  refine ppmSpecSat_of_circAgree (src := condProgC) (compiled := _)
    (call_inlines_to_cond ifuel) cond_shapes.2
    (fun dim env => cond_channels_agree (dim := dim) aenv env 0)
    (fun post hE => ?_) (fun dim env hpre Cs hs => ?_)
  · rw [cp_ensures] at hE
    cases hE
    rfl
  · have hlkN : (Obligation.ctxOfEnv dim env).lookupVar "n"
        = (((GExpr.var "n").eval env aenv : ℕ) : ℂ) :=
      Obligation.ctxOfEnv_lookupVar dim env aenv "n" (by decide)
    have hlkC : (Obligation.ctxOfEnv dim env).lookupVar "cst"
        = (((GExpr.var "cst").eval env aenv : ℕ) : ℂ) :=
      Obligation.ctxOfEnv_lookupVar dim env aenv "cst" (by decide)
    have hb : SExpr.evalF callDefs F (Obligation.ctxOfEnv dim env)
        ((SExpr.lit 2).pow (SExpr.var "n"))
        = ((2 ^ ((GExpr.var "n").eval env aenv) : ℕ) : ℂ) :=
      valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hlkN)
    have hpos : 0 < toN (SExpr.evalF callDefs F (Obligation.ctxOfEnv dim env)
        ((SExpr.lit 2).pow (SExpr.var "n"))) := by
      rw [valN_toN hb]; exact Nat.two_pow_pos _
    have hdim : (GExpr.var "n").eval env aenv ≤ dim := by
      have h1 : SProp'.holds callDefs F
          ((Obligation.ctxOfEnv dim env).withVar "v" ((0 : ℕ) : ℂ))
          callProgReq.requires := hpre 0 hpos
      rw [call_requires_pin] at h1
      obtain ⟨_, hnd, _⟩ := h1
      simp only [SProp'.holds, SExpr.evalF, CmpOp.rel,
                 withVar_lookupVar_ne _ _ _ _ (by decide : ¬ ("v" = "n")),
                 withVar_lookupVar_ne _ _ _ _ (by decide : ¬ ("v" = "dim")),
                 hlkN, ctxOfEnv_lookupVar_dim] at hnd
      simpa [toI_natCast] using hnd
    have hCs : Cs = (List.range ((GExpr.var "n").eval env aenv)).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit ((GExpr.var "cst").eval env aenv) k
           then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip := by
      rw [cond_src_lowers aenv env] at hs
      exact (Option.some.inj hs).symm
    rw [hCs]
    exact callProg_correct F _ dim _ _ hlkN hlkC hdim

/-- ⚠⚠ **THE NEGATIVE CONTROL ON THE RESOLUTION STEP ITSELF.**  `call_inlines_to_cond` would be
worthless if `inlineCalls` resolved ANY call to rung 4's body.  The adversarial artifact differs
from the real one only at the call site (§6), and it does NOT resolve to `condQppm.prog` — so the
equation above is discriminating, not a tautology about `inlineCalls`. -/
theorem call_control_does_not_resolve_to_cond :
    inlineCalls callBadQppm.gadgets 1 callBadQppm.prog ≠ condQppm.prog := by decide

#print axioms call_inlines_to_cond
#print axioms call_qppm_spec_holds
#print axioms call_control_does_not_resolve_to_cond


/-! ## §12 ⚠⚠ **WHICH COLUMNS THESE ROWS ACTUALLY COVER — AS THEOREMS**

`Obligation.ppmSpecSat` checks `requires → (denote ∧ specTriple)`, and `specTriple` covers
`assumes`/`ensures` only.  A `SpecBlock` also carries `outcomes` and `resource`, and NEITHER is
checked.  For these five rungs the `outcomes` column costs nothing — every one of them is
`outcomes none`, so there is no claim to discharge — and §12 makes that a theorem instead of a
sentence a reader has to trust.

⚠ THE `resource` COLUMN IS STILL UNCOVERED FOR ALL FIVE.  `specCostOK` exists at the `.prog`
layer; nothing folds it into `ppmSpecSat`.  ◻ OWED. -/

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.Corpus.Small in
theorem pauli_outcomes_none : pauliReq.outcomes = Outcomes.none := rfl

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.Corpus.Small in
theorem seq_outcomes_none : seqReq.outcomes = Outcomes.none := rfl

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.Corpus.Small in
theorem loop_outcomes_none : loopReq.outcomes = Outcomes.none := rfl

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.Corpus.Small in
theorem cond_outcomes_none : condReq.outcomes = Outcomes.none := rfl

open FormalRV.QParamSpec.QParamSpec in
open FormalRV.QParamSpec.Corpus.Small in
theorem callProg_outcomes_none : callProgReq.outcomes = Outcomes.none := rfl

end FormalRV.PPM.Proofs.SmallPauli
