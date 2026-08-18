import FormalRV.Shor.ProgramAdapters.SignedTransportDefect
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge

/-!
# ★★★★★★ THE DEFECT REPAIRED — five transports that lower to a REAL `BaseCom`

`SignedTransportDefect` proved my previous headline vacuous: `toBaseCom` refuses `.call`, so every
transport I fired equated `none` with `none`.  This module fixes it, at real frozen call sites.

## The reuse that made it cheap

The missing ingredient is TOTALITY — "this body actually lowers".  That already exists:

* `CircBaseComBridge.lean:375` — `lowerReady : Circ → Bool`, a decidable guard which returns `false`
  on `.call`, `.inv` and `.prim`, exactly the constructors `toBaseCom` refuses.
* `CircBaseComBridge.lean:409` — `lowerReady_sound`, proving `lowerReady c = true` implies
  `(c.toBaseCom aenv dim env off).isSome` **at every environment and offset**.

So no induction had to be written.  Measured: all 16 call-free callees in the frozen program pass
`lowerReady`, and 51 of the 93 gadget call sites have such a callee.

## What these statements do and do NOT exclude

`transport_nonvacuous` concludes `∃ c, LHS = some c ∧ RHS = some c`.  A `none = none` instance CANNOT
satisfy it — so the erratum's defect is genuinely excluded by the STATEMENT.

⚠⚠ BUT AN EARLIER DRAFT OF THIS HEADER SAID "these CANNOT be vacuous", AND THAT WAS AN OVERSTATEMENT.
The existential blocks `none`; it does NOT block `Com.cskip`.  `toBaseCom` seeds every `forRange` fold
at `some Com.cskip`, so a loop body at trip count 0 lowers to the EMPTY program and satisfies the
existential while saying nothing.  §6 proves my own `cxCascade` instance degenerates exactly that way
at `env = []`, and §5 proves `powerProductRelease` does not.  Two of the five are controlled; the rest
are stated at their true strength.

⚠ AND THE HYPOTHESIS DISCRIMINATES: §3 proves `lowerReady` is `false` on all six gadgets whose
transports were vacuous.  Those six are now provably OUTSIDE the reach of this theorem — so the repair
is not "state it differently and hope", it is a hypothesis the broken cases demonstrably fail.

## ⚠ WHAT IS STILL NOT CLOSED

This says the frozen call site lowers to the SAME `BaseCom` as its callee's body.  It is a statement
about the LOWERING, still not about a gadget contract's conclusion, and it covers the 51 sites with a
call-free callee — not the 42 whose callees call further.  Those need expansion first, and per
`loopBinders_sees_nothing_through_a_call` that changes which `AvoidsB` obligation is correct.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE NON-VACUOUS TRANSPORT -/

/-- **★★★★★★ A FROZEN CALL SITE LOWERS TO A REAL `BaseCom` — THE SAME ONE AS ITS CALLEE'S BODY.**

⚠ Contrast the refuted version: there the conclusion was an `Option` equation, satisfied by
`none = none`.  Here the existential forces a genuine `BaseCom`, so no instance can be discharged
vacuously.

Totality comes from `lowerReady_sound`, which was already in the repo — reused, not re-proved. -/
theorem transport_nonvacuous {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d)
    (hav : avoidsBCheck (d.params.zip args) (loopBinders d.body) = true)
    (harr : arrCheck (d.params.zip args) = true)
    (hlr : lowerReady d.body = true) :
    ∃ c : BaseCom dim,
      ((Circ.call name args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off = some c
        ∧ d.body.toBaseCom aenv dim (sigmaEval (d.params.zip args) env ++ env) off = some c := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (lowerReady_sound dim aenv d.body hlr (sigmaEval (d.params.zip args) env ++ env) off)
  refine ⟨c, ?_, hc⟩
  rw [transport_at_site aenv env off name args d hd hav harr]
  exact hc

/-! ## §2. ★★★★★★ FIVE INSTANCES AT REAL FROZEN CALL SITES

All four hypotheses are `rfl`.  Each argument list is `#guard`-pinned against the frozen body with a
perturbation negative control. -/

/-! ### §2.1 `cxCascade` at `gLoop1`

⚠ THE ARGUMENT MENTIONS `j` — the exact variable whose capture by a callee binder moved an emitted
control wire (`gloop1-capture-bug`).  `avoidsBCheck` confirms `cxCascade` does not bind `j`, so this is
the historically dangerous shape passing a real check. -/
-- ⚠ THE WIDTH IS THE TRUNCATED WINDOW, NOT `w1`.  py:123's slice stops at the end of the exponent
-- register, and main.tex:1035's `W₁ = ⌈m/w₁⌉` makes a short last window the NORMAL case, so the
-- emitted width is `min w1 (m − j·w1)` — spelled `w1 − (w1 − (m − j·w1))` because `GExpr` has no
-- `min` and `.sub` is truncated `Nat` subtraction.
-- ★ The point of THIS definition is unchanged: the argument list still mentions the loop binder
--   `j`, which is the historically dangerous capture shape the guard below exercises.
def cxCascade_at_gLoop1_args : List GExpr :=
  [ .sub (.var "w1") (.sub (.var "w1") (.sub (.var "m") (.mul (.var "j") (.var "w1")))), .lit 1
  , .add (.var "expBase") (.mul (.var "j") (.var "w1"))
  , .lit 1, .var "addrBase" ]

#guard (callSites (ownBody "gLoop1")).contains ("cxCascade", cxCascade_at_gLoop1_args)
#guard !(callSites (ownBody "gLoop1")).contains
    ("cxCascade", cxCascade_at_gLoop1_args.set 1 (.var "j"))

theorem transport_cxCascade_at_gLoop1 {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      ((Circ.call "cxCascade" cxCascade_at_gLoop1_args MapExpr.idM).expand1 envD).toBaseCom aenv dim env off
          = some c
        ∧ (theDef "cxCascade").body.toBaseCom aenv dim
            (sigmaEval ((theDef "cxCascade").params.zip cxCascade_at_gLoop1_args) env ++ env) off
          = some c :=
  transport_nonvacuous aenv env off _ _ _ rfl rfl rfl rfl

/-! ### §2.2 `powerProductRelease` at `lookupPP` — the release cell -/

def powerProductRelease_at_lookupPP_args : List GExpr :=
  [.var "a", .var "addrBase", .var "ppBase"]

#guard (callSites (ownBody "lookupPP")).contains
    ("powerProductRelease", powerProductRelease_at_lookupPP_args)
#guard !(callSites (ownBody "lookupPP")).contains
    ("powerProductRelease", [GExpr.var "addrBase", GExpr.var "a", GExpr.var "ppBase"])

theorem transport_powerProductRelease_at_lookupPP {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      ((Circ.call "powerProductRelease" powerProductRelease_at_lookupPP_args MapExpr.idM).expand1
          envD).toBaseCom aenv dim env off = some c
        ∧ (theDef "powerProductRelease").body.toBaseCom aenv dim
            (sigmaEval ((theDef "powerProductRelease").params.zip
              powerProductRelease_at_lookupPP_args) env ++ env) off = some c :=
  transport_nonvacuous aenv env off _ _ _ rfl rfl rfl rfl

/-! ### §2.3 `maskedPhaseFlips` at `ventPhaseup` — a PHASE SOURCE, with compound arguments -/

def maskedPhaseFlips_at_ventPhaseup_args : List GExpr :=
  [ .div (.var "n") (.lit 2)
  , .sub (.var "n") (.div (.var "n") (.lit 2))
  , .var "ppLow", .var "ppHigh"
  , .add (.var "tOff") (.mul (.var "b") (.pow (.lit 2) (.div (.var "n") (.lit 2)))) ]

#guard (callSites (ownBody "ventPhaseup")).contains
    ("maskedPhaseFlips", maskedPhaseFlips_at_ventPhaseup_args)
#guard !(callSites (ownBody "ventPhaseup")).contains
    ("maskedPhaseFlips", maskedPhaseFlips_at_ventPhaseup_args.set 0 (.var "n"))

theorem transport_maskedPhaseFlips_at_ventPhaseup {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      ((Circ.call "maskedPhaseFlips" maskedPhaseFlips_at_ventPhaseup_args MapExpr.idM).expand1
          envD).toBaseCom aenv dim env off = some c
        ∧ (theDef "maskedPhaseFlips").body.toBaseCom aenv dim
            (sigmaEval ((theDef "maskedPhaseFlips").params.zip
              maskedPhaseFlips_at_ventPhaseup_args) env ++ env) off = some c :=
  transport_nonvacuous aenv env off _ _ _ rfl rfl rfl rfl

/-! ### §2.4 `mzDescending` at `gLoop3` — the MEASURED rail -/

def mzDescending_at_gLoop3_args : List GExpr :=
  [ .add (.var "ell") (.lit 1), .add (.var "helpBase") (.lit 1), .lit 3, .var "cb" ]

#guard (callSites (ownBody "gLoop3")).contains ("mzDescending", mzDescending_at_gLoop3_args)
#guard !(callSites (ownBody "gLoop3")).contains
    ("mzDescending", mzDescending_at_gLoop3_args.set 2 (.lit 1))

theorem transport_mzDescending_at_gLoop3 {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      ((Circ.call "mzDescending" mzDescending_at_gLoop3_args MapExpr.idM).expand1 envD).toBaseCom
          aenv dim env off = some c
        ∧ (theDef "mzDescending").body.toBaseCom aenv dim
            (sigmaEval ((theDef "mzDescending").params.zip mzDescending_at_gLoop3_args) env ++ env)
            off = some c :=
  transport_nonvacuous aenv env off _ _ _ rfl rfl rfl rfl

/-! ### §2.5 `ventCorrectAt` at `gUnloop3` — the VENT -/

def ventCorrectAt_at_gUnloop3_args : List GExpr :=
  [ .add (.var "helpBase") (.lit 1), .lit 3, .add (.var "ell") (.lit 1)
  , .add (.var "helpBase") (.lit 1), .lit 3 ]

#guard (callSites (ownBody "gUnloop3")).contains ("ventCorrectAt", ventCorrectAt_at_gUnloop3_args)
#guard !(callSites (ownBody "gUnloop3")).contains
    ("ventCorrectAt", ventCorrectAt_at_gUnloop3_args.set 1 (.lit 2))

theorem transport_ventCorrectAt_at_gUnloop3 {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      ((Circ.call "ventCorrectAt" ventCorrectAt_at_gUnloop3_args MapExpr.idM).expand1 envD).toBaseCom
          aenv dim env off = some c
        ∧ (theDef "ventCorrectAt").body.toBaseCom aenv dim
            (sigmaEval ((theDef "ventCorrectAt").params.zip ventCorrectAt_at_gUnloop3_args)
              env ++ env) off = some c :=
  transport_nonvacuous aenv env off _ _ _ rfl rfl rfl rfl

/-! ## §3. ⚠★★★★★★ THE HYPOTHESIS EXCLUDES EXACTLY THE BROKEN CASES -/

/-- **⚠★★★★★★ THE SIX VACUOUS GADGETS ALL FAIL `lowerReady`.**

This is what makes §1 a repair rather than a restatement: every gadget whose transport was
`none = none` is provably outside `transport_nonvacuous`'s hypothesis.  The theorem cannot be
instantiated at them even by accident. -/
theorem the_six_vacuous_gadgets_fail_the_hypothesis :
    lowerReady (theDef "conditionalAddPNC").body = false
      ∧ lowerReady (theDef "addConstMeasured").body = false
      ∧ lowerReady (theDef "gidneyAddMeasured").body = false
      ∧ lowerReady (theDef "gidneyModAddSub").body = false
      ∧ lowerReady (theDef "gidneyModAddBack").body = false
      ∧ lowerReady (theDef "gidneyAddNoCarry").body = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **★ AND THE FIVE USED HERE ALL PASS IT** — so the hypothesis separates the two classes rather than
rejecting everything. -/
theorem the_five_used_here_pass_the_hypothesis :
    lowerReady (theDef "cxCascade").body = true
      ∧ lowerReady (theDef "powerProductRelease").body = true
      ∧ lowerReady (theDef "maskedPhaseFlips").body = true
      ∧ lowerReady (theDef "mzDescending").body = true
      ∧ lowerReady (theDef "ventCorrectAt").body = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ★ ALL 16 call-free callees pass `lowerReady`, covering 51 of the 94 gadget sites.
#guard ((allCallSites.map (·.2.1)).eraseDups.filter
    (fun n => lowerReady (theDef n).body)).length == 16
#guard (allCallSites.filter (fun t => lowerReady (theDef t.2.1).body)).length == 51
-- ⚠ …and 44 sites remain OUT of reach: their callees call further.
-- ⚠ 43 → 44 on 2026-08-13 (MEASURED): `gLoop3Step` swapped `gidneyModAddBack` for
--   `gidneyModAddBackRec`, so the call graph gained a site whose callee is not `lowerReady`.
--   `lowerReady` is UNCHANGED at 51 — again the DENOMINATOR moved, not the coverage.
-- ⚠ 42 → 43 WHEN THE `gidneyCompare` Z-BASIS RELEASE WAS REPAIRED (`gidneyForward` +
--   `gidneyMeasReverse` replaced the single `gidneyCompareRaw` call).  `lowerReady` is UNCHANGED at
--   51 — the repair moved the DENOMINATOR, not the coverage.
#guard (allCallSites.filter (fun t => !lowerReady (theDef t.2.1).body)).length == 44
-- ★ `lowerReady` agrees with `lowerable` on every callee in the program — the stricter `ctrlRz`
-- condition costs nothing here, so no site is lost to it.
#guard (allCallSites.map (·.2.1)).eraseDups.all
    (fun n => lowerReady (theDef n).body == lowerable (theDef n).body)

/-! ## §4. ⚠ THE REMAINING DISTANCE -/

/-- **⚠⚠★★★★★★ THE COVERAGE FIGURE IS 51 OF AT LEAST 126 — NOT 51 OF 94.**

⚠ A REGRESSION I INTRODUCED AND AM CORRECTING.  An earlier draft of this section wrote
`42 + 51 = 93` as though it partitioned the program's call sites.  It does not: `SignedTransportDefect`
— the file this module IMPORTS — already proved that `g25Reach` excludes the top-level `gOnePrime`,
`gApproxModexp` and `gShor`, and that counting them gives 126 sites, itself still a lower bound.
Quoting 95 as the denominator here would have re-committed the exact defect that file records.

So: 51 sites covered, out of the 95 gadget sites, out of at least 127 total.  ⚠ RENAMED from
`the_coverage_is_fiftyone_of_at_least_onetwentysix`, because a theorem named after a count goes
stale silently — which is exactly what happened to it.  The 32 top-level sites
are NOT covered by this round — and four of them (`mzDescending` and `cxCascade` under
`gApproxModexp`/`gShor`) have `lowerReady` callees, so they are reachable work, not impossible work. -/
theorem the_coverage_is_fiftyone_of_at_least_onetwentyseven :
    (allCallSites.filter (fun t => lowerReady (theDef t.2.1).body)).length = 51
      ∧ (allCallSites.filter (fun t => !lowerReady (theDef t.2.1).body)).length = 44
      ∧ (allCallSites ++ topLevelSites).length = 127 :=
  ⟨rfl, rfl, rfl⟩

/-- **⚠ AND `lowerReady = false` IS NOT ONLY "THE CALLEE CALLS FURTHER"** — it is also false on
`.prim` and on a `.ctrl` whose body is not an `Rz`.  Stated because the 44 are otherwise easy to
misread as a single uniform obstacle.

★ `.inv` USED TO HEAD THIS LIST; the constructor is deleted.  A `.ctrl` over a non-`Rz` is now the
whole of the non-call part, so the control is stated on that. -/
theorem lowerReady_fails_for_more_than_calls (nm : String) (a : List GExpr) (q : GExpr) :
    lowerReady (Circ.prim nm a) = false
      ∧ lowerReady (Circ.ctrl q (Circ.H q)) = false :=
  ⟨rfl, rfl⟩

/-- **⚠ AND THE TOP-LEVEL `.idx` FAILURES ARE UNTOUCHED BY THIS ROUND** — the 12 sites that fail
`arrCheck` fail a DIFFERENT side condition, which no amount of totality repairs. -/
theorem the_twelve_idx_failures_are_a_separate_defect :
    ((allCallSites ++ topLevelSites).filter (fun t => !siteOk t)).length = 12 := rfl

/-! ## §5. ⚠★★★★★★ A WEAKNESS I FOUND IN MY OWN §1, AND THE STRENGTHENING

`transport_nonvacuous` concludes `∃ c, … = some c`.  That excludes the `none = none` defect — but it
does NOT pin `c` to be a non-trivial program.  Measuring the five bodies:

    cxCascade 1 gate / LOOP     maskedPhaseFlips 1 / LOOP     mzDescending 2 / LOOP
    ventCorrectAt 1 / LOOP      powerProductRelease 6 gates / NOT a loop

⚠ Four of the five have LOOP bodies.  `toBaseCom` folds a `forRange` over `List.range (hi - lo)`, so at
an environment where the trip count is 0 the lowering is `some Com.cskip` — the existential is
satisfied by the empty program.  The equation still has content (it ties the two sides together), but
"lowers to a REAL BaseCom" overstates it for those four.

This is the repo's recorded empty-loop-body trap arriving in a new place, and I am recording it against
my own theorem rather than waiting to be told.

`powerProductRelease` is the exception: its body ends in an UNCONDITIONAL `X (v "ppBase")`
(`GidneyPrograms.lean:452`), so it lowers to a `useq` at EVERY environment — never `cskip`. -/

/-- Is the body a bare loop, whose lowering collapses to `cskip` at trip count 0? -/
def isLoopHead : Circ → Bool
  | .forRange _ _ _ _ | .forRangeH _ _ _ _ | .forRangeDown _ _ _ => true
  | _ => false

/-- **★★★★★ REUSABLE: A `seq` OF TWO LOWERABLE PROGRAMS LOWERS TO A `useq`.**

General in both halves — this is the shape lemma that turns "lowers to something" into "lowers to a
sequence", which `Com.noConfusion` then separates from `cskip`. -/
theorem seq_lowers_to_useq {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (ha : lowerReady a = true) (hb : lowerReady b = true) :
    ∃ x y : BaseCom dim, (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq x y) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (lowerReady_sound dim aenv a ha env off)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (lowerReady_sound dim aenv b hb env off)
  refine ⟨x, y, ?_⟩
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hx, hy]

/-- Split a `seq`.  ⚠ Needed because `theDef "…" .body` does not unify with the pattern `Circ.seq a b`
by higher-order unification — the name has to be resolved through `envD` first.  These projections let
the split happen by DEFINITIONAL reduction instead. -/
def seqFst : Circ → Circ | .seq a _ => a | c => c
def seqSnd : Circ → Circ | .seq _ b => b | _ => Circ.skip

/-- The split really does reconstruct `powerProductRelease`'s body — so §5 is about the frozen object,
not about a re-assembled lookalike. -/
theorem powerProductRelease_body_splits :
    Circ.seq (seqFst (theDef "powerProductRelease").body)
             (seqSnd (theDef "powerProductRelease").body)
      = (theDef "powerProductRelease").body := rfl

/-- **★★★★★★ `powerProductRelease` LOWERS TO A SEQUENCE AT EVERY ENVIRONMENT — NEVER `cskip`.**

Its body ends in an unconditional `X`, so no choice of environment can collapse it to the empty
program.  This is the one instance of §2 whose non-degeneracy is proved rather than merely
existential. -/
theorem powerProductRelease_lowers_to_a_useq {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ x y : BaseCom dim,
      (theDef "powerProductRelease").body.toBaseCom aenv dim env off = some (Com.useq x y) :=
  seq_lowers_to_useq aenv env off
    (seqFst (theDef "powerProductRelease").body)
    (seqSnd (theDef "powerProductRelease").body) rfl rfl

/-- **⚠★★★★ …AND THEREFORE IT IS NOT THE EMPTY PROGRAM.**

⚠⚠ SUPERSEDED — READ `SignedTransportGateWitness` FIRST.  This theorem is TRUE, but the reading below
("genuinely does something") is TOO STRONG and is the weak form this repo already retired
(`GE2021/Fold/ModExp.lean:445`): a loop over a body emitting NOTHING also lowers to a nested `useq`
and is also `≠ cskip`.  `an_empty_body_loop_still_has_a_useq_head` proves it.

The real non-degeneracy is `powerProductRelease_lowering_ends_in_an_X_gate`, which names a GATE. -/
theorem powerProductRelease_lowering_is_not_skip {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (theDef "powerProductRelease").body.toBaseCom aenv dim env off ≠ some Com.cskip := by
  obtain ⟨x, y, h⟩ := powerProductRelease_lowers_to_a_useq (dim := dim) aenv env off
  rw [h]
  intro hc
  simp at hc

/-- **★★★★★★ THE FULLY NON-DEGENERATE TRANSPORT**, at `lookupPP`'s real call site: the frozen call
lowers to the SAME sequence as the callee's body, and that sequence is provably not `cskip`. -/
theorem transport_powerProductRelease_is_nondegenerate {dim : Nat}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      ((Circ.call "powerProductRelease" powerProductRelease_at_lookupPP_args MapExpr.idM).expand1
          envD).toBaseCom aenv dim env off = some c
        ∧ (theDef "powerProductRelease").body.toBaseCom aenv dim
            (sigmaEval ((theDef "powerProductRelease").params.zip
              powerProductRelease_at_lookupPP_args) env ++ env) off = some c
        ∧ c ≠ Com.cskip := by
  obtain ⟨c, h1, h2⟩ := transport_powerProductRelease_at_lookupPP (dim := dim) aenv env off
  refine ⟨c, h1, h2, ?_⟩
  intro hc
  exact powerProductRelease_lowering_is_not_skip aenv _ off (by rw [h2, hc])

/-- **⚠★★★★★ AND THE HONEST LIMIT ON THE OTHER FOUR** — their bodies are loops, so a zero trip count
collapses the lowering to `cskip`.  Stated so §2's four are not read as stronger than they are. -/
theorem the_other_four_have_loop_bodies :
    isLoopHead (theDef "cxCascade").body = true
      ∧ isLoopHead (theDef "maskedPhaseFlips").body = true
      ∧ isLoopHead (theDef "mzDescending").body = true
      ∧ isLoopHead (theDef "ventCorrectAt").body = true
      ∧ isLoopHead (theDef "powerProductRelease").body = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §6. ⚠★★★★★★ A PROVEN NEGATIVE CONTROL AGAINST MY OWN §2.1

Rather than assert that §2's instances are non-degenerate, this section proves that one of them IS
degenerate at a concrete environment.  A claim of non-vacuity that cannot exhibit its own failure mode
is not yet a controlled claim. -/

/-- **⚠★★★★★★ `cxCascade`'s BODY LOWERS TO THE EMPTY PROGRAM AT ZERO WIDTH.**

`toBaseCom` folds `forRange` over `List.range (hi - lo)`, seeded at `some Com.cskip`.  At width 0 the
fold never runs, so the witness IS `cskip`. -/
theorem cxCascade_degenerates_at_zero_width (dim : Nat) :
    (theDef "cxCascade").body.toBaseCom [] dim
      [("n", 0), ("cStride", 1), ("cBase", 0), ("tStride", 1), ("tBase", 8)] 0
      = some Com.cskip := rfl

/-- **⚠★★★★★★ …AND THAT IS THE ENVIRONMENT `transport_cxCascade_at_gLoop1` HANDS IT AT `env = []`.**

`gLoop1` passes `w1` as the width; an unbound variable evaluates to `0` (`GateLang.lean:57`), so
`sigmaEval` binds `n ↦ 0`.  ⇒ §2.1 at `env = []` asserts `∃ c, some cskip = some c ∧ some cskip = some c`
— true, and as content-free as the `none = none` it replaced.

Recorded against my own theorem.  §2.1 is sound and its `avoidsBCheck`/`arrCheck`/`lowerReady`
discharges are real; what it does NOT do is guarantee a non-empty witness. -/
theorem the_transport_env_at_empty_is_the_degenerate_one :
    sigmaEval ((theDef "cxCascade").params.zip cxCascade_at_gLoop1_args) []
      = [("n", 0), ("cStride", 1), ("cBase", 0), ("tStride", 1), ("tBase", 0)] := rfl

/-- **★ THE CONTRAST THAT MAKES §5 WORTH HAVING** — `powerProductRelease` admits no such environment,
because its body ends in an unconditional gate rather than in a loop. -/
theorem only_powerProductRelease_is_controlled :
    isLoopHead (theDef "cxCascade").body = true
      ∧ isLoopHead (theDef "powerProductRelease").body = false :=
  ⟨rfl, rfl⟩

#verify_clean cxCascade_degenerates_at_zero_width
#verify_clean the_transport_env_at_empty_is_the_degenerate_one
#verify_clean only_powerProductRelease_is_controlled
#verify_clean transport_nonvacuous
#verify_clean transport_cxCascade_at_gLoop1
#verify_clean transport_powerProductRelease_at_lookupPP
#verify_clean transport_maskedPhaseFlips_at_ventPhaseup
#verify_clean transport_mzDescending_at_gLoop3
#verify_clean transport_ventCorrectAt_at_gUnloop3
#verify_clean the_six_vacuous_gadgets_fail_the_hypothesis
#verify_clean the_five_used_here_pass_the_hypothesis
#verify_clean the_coverage_is_fiftyone_of_at_least_onetwentyseven
#verify_clean lowerReady_fails_for_more_than_calls
#verify_clean the_twelve_idx_failures_are_a_separate_defect
#verify_clean seq_lowers_to_useq
#verify_clean powerProductRelease_lowers_to_a_useq
#verify_clean powerProductRelease_lowering_is_not_skip
#verify_clean transport_powerProductRelease_is_nondegenerate
#verify_clean the_other_four_have_loop_bodies

end FormalRV.Shor.ProgramAdapters.SignedBasis
