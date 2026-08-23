/-
  FormalRV.System.PPMListing
  ──────────────────────────
  **★★★★★★ AN LP-CODE PARALLEL-PPM SCHEDULE, AS A LISTING THE FTQ VM ACTUALLY CHECKS.**

  `PPMBridge` proves what the VM can and cannot see about a surgery layer.  This module closes the
  last gap: it turns a `layeringOK ppmCompat`-checked `LayeredPPM` into a `SysProg`, prints it with
  an **LP provenance header**, and thereby puts the Cain–Xu machine `cainxu-lp-d20` on the audited
  path for the first time.

  ## ⚠ WHY THIS COULD NOT BE DONE WITH `sched`

  `System/Compile.lean`'s `sched : QecProgS → SysProg` is the shipped scheduler and it is the right
  tool for `shorI`.  It is the wrong tool here, for three measured reasons:

  1. **Its duration model is surface-code `d`.**  `opHold` is built from `holdCycles d = d + 2`;
     an LP surgery gadget holds `τ_s = ⌈2·d_p/3⌉ = 14` rounds at `d_p = 20`, which is
     `rounds_per_logical_op`, not the distance (`SYSTEM_MODEL_ASSUMPTIONS.md` A10).  A `sched`-emitted
     listing carries `gate2q=27 … decode_syndrome=27` and **`ScheduleMismatch` refuses it on the LP
     machine** — correctly.
  2. **`QecProgS` has no batch constructor** (`meas`, `measSel`, `magicT`, `magicCCZ`, `frameUpd`,
     `condFrame`), so a parallel LAYER is not expressible in the language `sched` reads.  The repo's
     batch language (`QEC/Semantics/BatchCompile.lean`, `KStmt.mergeBatch`) is loop-free and targets
     `KProg`.  The two never meet — that is gap G3.
  3. `sched`'s source is `QecProgS`; a PPM layering is a `List (List PPMStmt)`.

  **G3, resolved, and the reason written down.**  Neither of the handoff's options is taken.  Option
  (a) — add `measBatch` to `QecStmtS` — edits a FROZEN audited root and would drop `BatchCompile`'s
  `encodedWitness` gate unless it were re-derived.  Option (b) — give `BatchProg` a loop constructor
  and duplicate `schedIn`'s span algebra — is the subtle part of the compiler (C2's five seams) and
  re-deriving it is how two models of one quantity get created.  This module takes a **third route**:
  emit `SysProg` DIRECTLY from the layering, at ABSOLUTE offsets, with **no loop constructor and no
  span algebra at all**.  Nothing is duplicated because nothing is re-derived — `emit` is a `map`.
  The cost is stated rather than hidden: the listing is FLAT, so it is O(program) text and does not
  scale to RSA-2048 the way `sched`'s `forRange` does.  For an LP demonstration at `N = 15` that is
  the right trade; for RSA it would not be.

  ## ★★★★ THE TWO HAZARDS, BOTH MEASURED BEFORE THE CODE WAS WRITTEN

  * **`AliasedSites`.**  `Labeling.stmtQubits` APPENDS branch supports, so a `measureSel` on
    `Z₀Z₁ / X₀X₁` yields `[0,1,0,1]` and the VM refuses it outright.  `occOf` dedups
    (`PPMBridge.occOf_sites_nodup`) and `siteExprs` inherits that.
  * **`DecodeOverdue`.**  A `measure` is NOT self-decoding: `cainxu-lp-d20` declares
    `max_undecoded_rounds = 14`, so a merge with no `decode_syndrome` faults.  Every merge here
    emits its own decode, which is why the layer period is `2·τ` and not `τ`.

  ⚠ **AND THAT IS A COVERAGE GAIN, NOT AN INCONVENIENCE.**  `SYSTEM_MODEL_ASSUMPTIONS.md` A7 records
  that `DecodeOverdue` and `RoundsMismatch` are exercised by the test suite but by **no shipped
  listing**, because every shipped listing is `request_magic` only and `request_magic` is
  self-decoding.  This listing is `measure` + `decode_syndrome`, so those checks run on a shipped
  artifact for the first time.

  ## ★ WHAT IS NOT CLAIMED

  * The listing is a **schedule**, not a proof that the LP-encoded program computes anything.  There
    is still no encoding map from Shor logical qubits to `(LP block, index)` and no semantic bridge
    from a PPM denotation to an LP-encoded execution — both open in
    `Audit/CainXu2026/VanillaShorLP15Corrected.lean`'s own header.
  * ⚠ **THE SCHEDULING LISTINGS ARE GROUND; THE PARAMETRIC ONES ARE §9's.**  §1–§7 emit flat text at
    literal offsets.  §9 emits `SysProg.forRange` from the program's OWN loops, so those listings do
    scale — but only as far as the program is loop-shaped, and §9's measurement is that the
    constant-specialised modular multiplier mostly is not (1% of statements roll).  Do not read
    "parametric emitter exists" as "the Shor listing is small".
  * `lp15` has distance ≤ 2.  Any figure computed from this is a pipeline demonstration.
  * ⚠ An OMITTED header is accepted unchecked (`parametric.check_provenance` returns early on
    `not prov`).  So "no `ScheduleMismatch`" is evidence only for a listing that HAS a header.

  No `sorry`, no `axiom`, no `native_decide`.  `by decide` appears only on closed instances.
-/
import FormalRV.System.PPMBridge
import FormalRV.System.SysProg
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.PPMListing

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.LogicalLayout
open FormalRV.QEC.Semantics.Sched
open FormalRV.QEC.Semantics.NoPair
open FormalRV.System.SysProg
open FormalRV.System.PPMBridge
open FormalRV.System.VM

/-! ## §1. ★★★ ONE STATEMENT → THE TWO OPERATIONS IT COSTS. -/

/-- The sites a merge names, as index expressions.  Deduplicated, because `stmtQubits` appends
branch supports and the VM raises `AliasedSites` on a repeat. -/
def siteExprs (s : PPMStmt) : List Site :=
  ((stmtQubits s).dedup).map (fun q => Site.patchAt (.lit q))

/-- **DOES THIS STATEMENT'S MERGE HAVE TO WAIT FOR A DECISION?**

⚠⚠ SELECTIVE DESTRUCTION CHOOSES ITS AXIS FROM EARLIER OUTCOMES, so its merge cannot begin until
the control system has collected, decoded and decided.  `Compile.schedStmt` already marks exactly
this constructor on its own rail, in as many words:

> ⚠ ADAPTIVE: selective destruction chooses its axis from earlier outcomes, so it cannot start
> until they resolve.  This is the one source constructor that is inherently reaction-limited, and
> the marker is where that becomes checkable.

`mergeOp` did NOT set it, so every listing this module emits declared zero adaptive operations —
and `QParamSpecSys.reactionOK`, the check that separates GE2021's reaction-limited regime from its
distillation-limited one, had nothing to check on any of them.  The corpus is not the reason: the
PPM programs carry 39 (`30_MeasAdder`) and 75 (`40_Lookup`) `measureSel` statements. -/
def stmtAdaptive : PPMStmt → Bool
  | .measureSel _ _ _ _ => true
  | .measureSel2 _ _ _ _ _ _ _ => true
  | _ => false

/-- **THE MERGE.**  A lattice-surgery merge is a `.measure` — that is what `Compile.schedStmt` emits
for both `.meas` and `.measSel`, with the basis hard-coded to `0`.  ⚠ The Pauli axis has nowhere to
go; see `PPMBridge`'s header. -/
def mergeOp (start : Nat) (s : PPMStmt) : SysOp :=
  { kind := .measure 0, qubits := siteExprs s, startAt := ⟨.lit start, .cycles⟩,
    adaptive := stmtAdaptive s }

/-- **ITS DECODE OBLIGATION**, starting when the merge releases its patches.  `rounds = τ` is what
the merge accumulated, so the VM's `RoundsMismatch` check compares equal. -/
def decodeOp (start τ : Nat) (s : PPMStmt) : SysOp :=
  { kind := .decodeSyndrome (.lit τ), qubits := siteExprs s,
    startAt := ⟨.lit (start + τ), .cycles⟩ }

/-- **THE SEAM, AS A THEOREM.**  The merge this module PRINTS names exactly the sites `PPMBridge`'s
`occOf` reasons about, at exactly that occupancy's start.  Without this the transfer theorem would be
about a different object than the listing — the classic two-rails-that-never-meet failure. -/
theorem mergeOp_is_occOf (start τ : Nat) (s : PPMStmt) :
    (mergeOp start s).qubits = ((occOf start τ s).qubits).map (fun q => Site.patchAt (.lit q))
    ∧ (mergeOp start s).startAt.value = IdxExpr.lit (occOf start τ s).start := by
  constructor <;> rfl

/-! ## §2. ★★★ THE LAYERING → A FLAT `SysProg`. -/

/-- Right-nested `seq`.  ⚠ `.skip` only for the empty list — a `skip` in the middle would print a
line the parser must then ignore. -/
def seqAll : List SysProg → SysProg
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqAll ps)

/-- One surgery layer at absolute offset `off`: every merge starts together, then every decode. -/
def emitLayer (τ off : Nat) (L : List PPMStmt) : SysProg :=
  seqAll ((L.map (fun s => SysProg.op (mergeOp off s)))
        ++ (L.map (fun s => SysProg.op (decodeOp off τ s))))

/-- **THE LAYER PERIOD IS `2·τ`, AND THE FACTOR TWO IS THE DECODE.**  A merge holds `[off, off+τ)`
and its decode holds `[off+τ, off+2τ)`; the next layer may not start before that, or the decode of
layer `i` overlaps the merge of layer `i+1` on a shared patch. -/
def layerPeriod (B : LayeredPPM) : Nat := 2 * B.rounds

/-- **THE LISTING PROGRAM.**  Layer `i` at `i · layerPeriod`. -/
def emit (B : LayeredPPM) : SysProg :=
  seqAll ((B.layers.zipIdx).map (fun q => emitLayer B.rounds (q.2 * layerPeriod B) q.1))

/-! ## §3. ★★★★ THE PROVENANCE HEADER — WHAT MAKES THE VM ACCEPT IT.

⚠ Every value here is FORCED by `cainxu-lp-d20`.  `check_provenance` compares `d` for equality and
every `holds` entry for equality against `Machine.durations`; a mismatch is `ScheduleMismatch`.
Measured: `d=27` or `gate2q=27` (the shipped GE2021 values) both fault on this machine. -/

/-- The compiler's duration table, in the printed form the VM parses.  ⚠ `τ` — NOT `d`.  On an LP
machine the surgery gadget's length is `rounds_per_logical_op`, and conflating it with the distance
is the exact defect `MergeTooShort` had before A10. -/
def lpHolds (τ : Nat) : String :=
  s!"# holds gate1q=1 gate2q={τ} measure={τ} transit={τ} request_ancilla=1 " ++
  s!"request_magic={τ} decode_syndrome={τ} pauli_frame_update=1\n"

/-- ⚠ `react` is PARSED AND COMPARED TO NOTHING anywhere in `ftq_vm/` — it is documentation, not a
check.  `factories` is inert on this machine specifically, because `_qldpc` never sets
`factory_count`, so the one-directional `want_f > have_f` guard cannot fire.  Both are printed for
format compatibility; neither is evidence. -/
def lpProvenance (d τ : Nat) : String :=
  s!"# schedule d={d} react=10 factories=1\n" ++ lpHolds τ

/-- **THE ARTIFACT.**  What `scripts/DumpListings.lean` writes. -/
def listing (d : Nat) (B : LayeredPPM) : String :=
  lpProvenance d B.rounds ++ SysProg.pretty (emit B) ++ "\n"

/-! ## §4. ★★★★★ THE SERIAL CONSTRUCTOR — A CHECKED SCHEDULE AT ANY PROGRAM SIZE.

⚠ This is what makes the whole thing possible.  `hlayer` is a FIELD, so a `LayeredPPM` cannot exist
without a `layeringOK ppmCompat` proof — and `by decide` is both banned on parameters and infeasible
at 25 097 statements.  `Sched.serial_layering_ok` discharges it for EVERY program, with `1 ≤ w` as
its only hypothesis.

⚠ Write `layers := p.map (fun s => [s])` and never an explicit list literal: unification against a
`map` term is syntactic, against a literal it is whnf on a thousands-element list. -/

/-- **THE SERIAL SCHEDULE OF ANY PPM PROGRAM, CHECKED.**  One merge per layer — which is what
`ppmCompat` forces for the teleport blocks (`PPMLayerCompat.tele_pair_not_layerable`), i.e. for
`19 770` of the `25 097` seams the LP15 census counts. -/
def serialise (τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) : LayeredPPM where
  prog := p
  layers := p.map (fun s => [s])
  width := 1
  rounds := τ
  hlayer := serial_layering_ok ppmCompat 1 p (Nat.le_refl 1)
  hrounds := hτ

/-- The serial schedule really is one layer per statement — so the emitted listing has as many
surgery windows as the program has measurements, and the ledger's seam count is the layer count. -/
theorem serialise_layers_length (τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) :
    (serialise τ hτ p).layers.length = p.length := by
  simp [serialise]

/-- ...and it is genuinely SERIAL: every layer is a singleton, so no two merges share a window. -/
theorem serialise_layers_singleton (τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) :
    ∀ L ∈ (serialise τ hτ p).layers, L.length = 1 := by
  intro L hL
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hL
  rfl

/-! ## §5. ★★★★ THE WIDTH-2 CONSTRUCTOR — A GENUINELY PARALLEL SCHEDULE.

⚠ Its hypotheses are the honest ones and they are per-pair: the two members must be DISTINCT and
must be `ppmCompat`-compatible BOTH WAYS.  This constructor takes the pairing as INPUT, so it emits a
schedule someone has already produced; §7's `greedySchedule` is the one that produces it.

⚠ `VanillaShorOnLP15Parallel.HalvingAchievable` is still stated with no instance and §7 does not
supply one — `greedySchedule_cannot_beat_halving` shows it could only be met by a program every one
of whose adjacent pairs merges, and the teleport blocks provably do not.  What §2d of that module
now supplies is the weaker `ParallelismAchievable`. -/

/-- Layers of two, from an explicit pairing. -/
def pairUp (ps : List (PPMStmt × PPMStmt)) : List (List PPMStmt) :=
  ps.map (fun q => [q.1, q.2])

/-- The program a pairing runs.  ⚠ DEFINED AS the flatten, so "the layering runs exactly the
program" is true by definition rather than by a lemma that could drift from it. -/
def pairProg (ps : List (PPMStmt × PPMStmt)) : List PPMStmt := (pairUp ps).flatten

theorem pairUp_flatten (ps : List (PPMStmt × PPMStmt)) :
    (pairUp ps).flatten = pairProg ps := rfl

/-- A pairing of `n` pairs runs `2n` measurements. -/
theorem pairProg_length (ps : List (PPMStmt × PPMStmt)) :
    (pairProg ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons q t ih => simp [pairProg, pairUp] at *; omega

/-- **★★★★ A CHECKED WIDTH-2 SCHEDULE.**  Every hypothesis is a real obligation on the caller. -/
def parallelise (τ : Nat) (hτ : 0 < τ) (ps : List (PPMStmt × PPMStmt))
    (hne : ∀ q ∈ ps, q.1 ≠ q.2)
    (hab : ∀ q ∈ ps, ppmCompat q.1 q.2 = true)
    (hba : ∀ q ∈ ps, ppmCompat q.2 q.1 = true) : LayeredPPM where
  prog := pairProg ps
  layers := pairUp ps
  width := 2
  rounds := τ
  hlayer := by
    have key : ∀ (f : List PPMStmt → Bool), (∀ q ∈ ps, f [q.1, q.2] = true) →
        (pairUp ps).all f = true := by
      intro f hf
      rw [List.all_eq_true]
      intro c hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
      exact hf q hq
    have h1 : decide ((pairUp ps).flatten = pairProg ps) = true :=
      decide_eq_true (pairUp_flatten ps)
    have h2 : (pairUp ps).all (fun c => decide (c.length ≤ 2)) = true :=
      key _ (fun _ _ => by simp)
    have h3 : (pairUp ps).all (fun c => !c.isEmpty) = true := key _ (fun _ _ => rfl)
    have h4 : (pairUp ps).all (fun c => decide c.Nodup) = true :=
      key _ (fun q hq => decide_eq_true (by simp [hne q hq]))
    have h5 : admissible ppmCompat (pairUp ps) = true :=
      key _ (fun q hq => by simp [hab q hq, hba q hq, hne q hq, Ne.symm (hne q hq)])
    unfold layeringOK
    rw [h1, h2, h3, h4, h5]
    rfl
  hrounds := hτ

/-- A width-2 schedule really does halve the surgery windows: `2n` measurements, `n` layers. -/
theorem parallelise_halves (τ : Nat) (hτ : 0 < τ) (ps : List (PPMStmt × PPMStmt))
    (hne hab hba) :
    2 * (parallelise τ hτ ps hne hab hba).layers.length
      = (parallelise τ hτ ps hne hab hba).prog.length := by
  show 2 * (pairUp ps).length = (pairProg ps).length
  simp [pairUp, pairProg_length]

/-! ## §6. ★★★ NON-VACUITY AND THE DISCRIMINATING PAIR.

⚠ A `SysProg` that is `.skip`, or a listing with no operations, would satisfy every check above
trivially.  These pin real content. -/

/-- Two merges on disjoint patches — a genuinely parallel, genuinely compatible layer. -/
def dPair : PPMStmt × PPMStmt :=
  (.measure 0 [⟨0, .z⟩, ⟨1, .z⟩], .measure 1 [⟨2, .z⟩, ⟨3, .z⟩])

theorem dPair_compatible :
    dPair.1 ≠ dPair.2 ∧ ppmCompat dPair.1 dPair.2 = true ∧ ppmCompat dPair.2 dPair.1 = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★★★★ A REAL WIDTH-2 LP SCHEDULE, AND ITS PRINTED FORM IS NOT DEGENERATE.**
Two merges in ONE window at `@0cy`, each with its own decode at `@14cy` — the shape the whole
exercise is about. -/
def demoParallel : LayeredPPM :=
  parallelise 14 (by norm_num) [dPair]
    (fun q hq => by simp at hq; subst hq; exact dPair_compatible.1)
    (fun q hq => by simp at hq; subst hq; exact dPair_compatible.2.1)
    (fun q hq => by simp at hq; subst hq; exact dPair_compatible.2.2)

set_option maxRecDepth 8000 in
/-- ⚠ **PINNED AS TEXT, NOT AS A SHAPE.**  A `≠ skip` test proves nothing; this pins the exact four
lines, including the two `@0cy` merges that make it parallel and the `d=20`/`τ=14` header that makes
the LP machine accept it. -/
theorem demoParallel_listing :
    listing 20 demoParallel =
"# schedule d=20 react=10 factories=1
# holds gate1q=1 gate2q=14 measure=14 transit=14 request_ancilla=1 request_magic=14 decode_syndrome=14 pauli_frame_update=1
@0 cycles  measure  basis=0  [q[0], q[1]]
@0 cycles  measure  basis=0  [q[2], q[3]]
@14 cycles  decode_syndrome  rounds=14  [q[0], q[1]]
@14 cycles  decode_syndrome  rounds=14  [q[2], q[3]]
" := by rfl

/-! ## §7. ★★★★★★ THE SCHEDULED WIDTH-2 SCHEDULE — PARALLELISM ON THE *REAL* PROGRAM.

§5's `parallelise` takes the pairing as input, so it can emit a parallel layer only for a schedule
someone has already produced by hand.  `demoParallel` is one pair.  That is a demonstration of the
*format*, not of parallelism in Shor's program, and the difference was the honest limit of the first
LP listing: the shipped Shor artifact was width 1 throughout — 4 998 layers for 4 998 statements,
**zero** parallelism.

This section closes that.  `Sched.greedyLayers` produces the pairing, and `Sched.greedy_layering_ok`
proves it checks — for every program, with no hypothesis, so it applies to an object of thousands of
statements where `decide` is banned and infeasible.

## ⚠ WHY THE RELATION IS `sitesDisjoint` AND NOT `ppmCompat`

Scheduling on `ppmCompat` would emit layers the VM then refuses: `commuting_pair_also_refused`
exhibits a commuting pair that shares a patch, and ownership is not negotiable.  So the scheduler
uses the criterion the machine enforces, and `ppmCompat_of_sitesDisjoint` recovers the commutation
obligation **for free** — site-disjointness subsumes it.

The consequence is measurable and it is the answer to "does the parallelism work": on
`groundPPM 2 3 2 2`, 72% of adjacent pairs commute but only 44% are patch-disjoint, so patch
contention and not anticommutation is what binds.  Greedy adjacent width-2 pairing reaches
**1.53×**, not 2×, and `greedyLayers_length_ge` proves no scheduler of this shape can exceed 2×. -/

/-- **★★★★★ THE GREEDY WIDTH-2 SCHEDULE OF ANY PPM PROGRAM, CHECKED.**

⚠ Every field is discharged by a ∀-theorem.  Nothing here is `decide`d, and nothing is assumed:
`hlayer` is `greedy_layering_ok` transported along `ppmCompat_of_sitesDisjoint` by
`layeringOK_mono`.  That transport is the only place the two relations meet, and it is one line
because the subsumption is a theorem rather than a convention. -/
def greedySchedule (τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) : LayeredPPM where
  prog := p
  layers := greedyLayers sitesDisjoint p
  width := 2
  rounds := τ
  hlayer := layeringOK_mono (fun _ _ h => ppmCompat_of_sitesDisjoint h)
              (greedy_layering_ok sitesDisjoint p)
  hrounds := hτ

/-- It schedules the program it was given — nothing dropped, nothing invented. -/
theorem greedySchedule_prog (τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) :
    (greedySchedule τ hτ p).layers.flatten = p :=
  layeringOK_flatten (greedySchedule τ hτ p).hlayer

/-- **★★★★ IT NEVER COSTS MORE THAN THE SERIAL SCHEDULE.** -/
theorem greedySchedule_le_serial (τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) :
    (greedySchedule τ hτ p).layers.length ≤ (serialise τ hτ p).layers.length := by
  rw [serialise_layers_length]
  exact greedyLayers_length_le sitesDisjoint p

/-- **⚠★★★★★ AND IT CANNOT CLAIM MORE THAN 2×.**  The anti-cheat: any speedup figure read off this
schedule is bounded below by `⌈|p|/2⌉` layers, so a reported 1.53× is a measurement of the program
and not an artefact of a scheduler that lost statements. -/
theorem greedySchedule_cannot_beat_halving (τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) :
    p.length ≤ 2 * (greedySchedule τ hτ p).layers.length :=
  greedyLayers_length_ge sitesDisjoint p

/-- **★★★★★★ EVERY LAYER IT EMITS IS ADMITTED BY THE VM'S OWNERSHIP CHECK.**

This is what makes the artifact more than a file the VM happens not to reject: the acceptance is
proved before the listing is written, for every layer, at every start time.  `layeringOK`'s `Nodup`
clause is what supplies `Pairwise` from the membership-quantified form — a duplicated statement in a
layer would break exactly here, which is the defect that clause exists to refuse. -/
theorem greedySchedule_layer_admitted (start τ : Nat) (p : List PPMStmt)
    {L : List PPMStmt} (hL : L ∈ greedyLayers sitesDisjoint p) :
    traceOK (L.map (occOf start τ)) = true := by
  obtain ⟨-, hall⟩ := greedyLayers_spec sitesDisjoint p
  obtain ⟨-, -, hnd, hpw⟩ := hall L hL
  exact layer_admitted_of_pairwise start τ (hnd.pairwise_of_forall_ne hpw)

/-- **⚠★★★★★ THE ATTRIBUTABLE NEGATIVE CONTROL — ON THE SCHEDULER, NOT ON ONE PAIR.**

`greedyLayers_of_never` says that under a relation permitting nothing the scheduler emits the SERIAL
layering.  So every layer it widens was widened because `sitesDisjoint` licensed that pair, and the
whole reported speedup is attributable to the program's patch structure rather than to how the
scheduler walks the list.  ⚠ Without this, "greedy found 1 722 pairs" is a claim about an algorithm
and not about Shor. -/
theorem greedySchedule_degenerates_without_a_licence (p : List PPMStmt) :
    greedyLayers (fun _ _ => false) p = p.map (fun s => [s]) :=
  greedyLayers_never_is_serial p

/-- **★★★ THE PARALLEL LISTING.**  `emit` is unchanged — the layer period `2·τ` already separates
layer `i`'s decodes from layer `i+1`'s merges, whatever the layer width. -/
def greedyListing (d τ : Nat) (hτ : 0 < τ) (p : List PPMStmt) : String :=
  listing d (greedySchedule τ hτ p)

/-! ### ⚠ NON-DEGENERACY: the scheduler must actually widen something. -/

/-- Four merges on four disjoint patches. -/
def quadProg : List PPMStmt :=
  [.measure 0 [⟨0, .z⟩], .measure 1 [⟨1, .z⟩], .measure 2 [⟨2, .z⟩], .measure 3 [⟨3, .z⟩]]

/-- **★★★★ IT WIDENS: FOUR MEASUREMENTS, TWO MERGES** — and the layering is the checked one, not a
list literal someone typed. -/
theorem greedySchedule_widens :
    greedyLayers sitesDisjoint quadProg
      = [[.measure 0 [⟨0, .z⟩], .measure 1 [⟨1, .z⟩]],
         [.measure 2 [⟨2, .z⟩], .measure 3 [⟨3, .z⟩]]] := by decide

/-- **⚠★★★★★ AND IT REFUSES TO WIDEN THE TELEPORT PAIR** — the exact pair whose forced serialisation
retracted the `⌈n/2⌉` figure.  Same scheduler, same call, opposite verdict: a discriminating pair on
the SCHEDULER rather than on the relation. -/
theorem greedySchedule_serialises_the_teleport_pair :
    greedyLayers sitesDisjoint [teleFst 0 2 sampleAxis, teleSnd 0 2]
      = [[teleFst 0 2 sampleAxis], [teleSnd 0 2]] := by decide

/-! ## §8. ⚠★★★★★★ THE LOOP FORM — AND THE MEASUREMENT THAT BOUNDS WHAT IT CAN COVER.

Every listing above is FLAT: literal cycle offsets, no loop headers, O(program) text.  That is the
stated cost of the G3 route and it is what stops the LP path scaling the way `Compile.sched`'s
`forRange` does for `shorI`.

⚠ **AND IT CANNOT BE FIXED BY COMPRESSING THE EMITTED SCHEDULE.**  `SysProg.forRange` expresses ONE
body block repeated at a fixed period, with sites affine in the loop variable.  Whether the flat PPM
schedule has that shape is an empirical question about the program, so it was measured — on a probe
first validated against inputs whose periodicity is known by construction:

```
  hLayerRots 8      lowered:  72 stmts, body  9, 8 trips — 100%
  measurePhasePPM 8        :  16 stmts, body  2, 8 trips — 100%
```

⚠ `findLoop` asks whether the WHOLE program is ONE loop, which no real schedule is — §9 does the
segmented version, and its verdict on the oracle is the one to quote.

⚠ **TWO DEFECTS IN THIS MEASUREMENT, BOTH FOUND BY VALIDATING THE PROBE AGAINST AN INPUT WHOSE
ANSWER WAS KNOWN**, and both had produced a spurious "the oracle is aperiodic":
* `deltasOf` took `Nat` strides and refused any block in which a site moved backwards.  A
  ripple-carry walks one register up and its carry DOWN — `[0,14] → [1,13] → [2,12]` — so the
  program's actual structure was being refused by the compressor (`opposing_strides_compress`).
* A two-trip proposal certifies unconditionally (`two_trip_certificate_is_vacuous`), so every
  "best block" reported at `count = 2` was the compressor restating its input.

**WHY A COMPRESSOR CAN NEVER BE THE ANSWER, EVEN CORRECTED.**  `Circ.rots?` and `PPMSym.rots` both
unroll `forRange` into a `foldl` over `List.range`, so by the time a `PPMStmt` exists the loop is
gone — and its BOUNDS with it.  Searching the output recovers at best a literal period; it cannot
recover `hi` as a `GExpr`.  §9 reads `PPMSym` instead, which still has both. -/

/-- The sites a statement names, as the emitter sees them. -/
def siteNats (s : PPMStmt) : List Nat := (stmtQubits s).dedup

/-- Site `j` of repeat `k`, at `base + k·δ`, with **δ SIGNED**.

⚠ **THE SIGN IS THE WHOLE POINT AND ITS ABSENCE WAS A DEFECT.**  A first version took `δ : Nat` and
refused any block in which a site moved backwards.  A ripple-carry adder walks one register UP and
its carry DOWN — measured on `shorArith 3 5 2 3`, the block `[0,14] → [1,13] → [2,12]` is affine with
strides `+1, −1` — so the `Nat` form refused **exactly the structure the program has**, and the
"no certified loop" verdict it produced was an artefact of the compressor, not a fact about Shor.

⚠ `IdxExpr.sub` is TRUNCATED subtraction, so `base − k·|δ|` would silently clamp at 0 rather than
underflow.  It cannot: `certifies` checks the predicted site against the actual `Nat` site at every
trip, so a clamped value would have to equal a real site to pass. -/
def affineSite (v : String) (base : Nat) (d : Int) : IdxExpr :=
  if 0 ≤ d then .add (.lit base) (.mul (.var v) (.lit d.toNat))
           else .sub (.lit base) (.mul (.var v) (.lit (-d).toNat))

/-- A proposed loop: `count` repeats of `body`, site `j` of statement `i` striding by `deltas[i][j]`. -/
structure AffineLoop where
  body : List PPMStmt
  deltas : List (List Int)
  count : Nat

/-- Repeat `k`, as site lists.  In `Int`, so a negative stride is representable rather than clamped. -/
def AffineLoop.trip (A : AffineLoop) (k : Nat) : List (List Int) :=
  (A.body.zip A.deltas).map (fun q => ((siteNats q.1).zip q.2).map (fun s => (s.1 : Int) + k * s.2))

/-- What the proposal claims the whole program's sites are. -/
def AffineLoop.expand (A : AffineLoop) : List (List Int) :=
  (List.range A.count).flatMap A.trip

/-- The program's actual sites, in the same representation. -/
def actualSites (p : List PPMStmt) : List (List Int) :=
  p.map (fun s => (siteNats s).map Int.ofNat)

/-- **★★★★★ THE CERTIFICATE.**  Decidable, and it is the whole trusted surface: the compressor may
be arbitrarily clever or arbitrarily wrong. -/
def AffineLoop.certifies (A : AffineLoop) (p : List PPMStmt) : Bool :=
  A.expand == actualSites p

/-- **★★★★★ AND IT MEANS WHAT IT SAYS** — a certified loop names exactly the program's sites, in
order.  Same discipline as `layeringOK`: nothing lost, nothing invented, order preserved. -/
theorem AffineLoop.certifies_sound {A : AffineLoop} {p : List PPMStmt} (h : A.certifies p = true) :
    A.expand = actualSites p := eq_of_beq h

/-- ...so the trip count and body length account for the whole program. -/
theorem AffineLoop.certifies_length {A : AffineLoop} {p : List PPMStmt} (h : A.certifies p = true) :
    A.expand.length = p.length := by
  rw [AffineLoop.certifies_sound h]; simp [actualSites]

/-- Per-site strides from `a` to `b`, when the shapes match.  Signed — see `affineSite`. -/
def deltasOf (a b : List Nat) : Option (List Int) :=
  if a.length == b.length
  then some ((a.zip b).map (fun q => (q.2 : Int) - (q.1 : Int))) else none

/-- **THE UNTRUSTED COMPRESSOR.**  Read the stride off the first two blocks and propose it for all.

⚠ **AT LEAST THREE TRIPS, AND THAT IS A SOUNDNESS-OF-EVIDENCE REQUIREMENT, NOT A STYLE CHOICE.**  A
two-trip proposal reads its strides from trip 0 → trip 1 and is then checked against… trip 0 and
trip 1.  It certifies UNCONDITIONALLY, for every program of even length.  So a "loop" with `count =
2` is not evidence of periodicity at all — it is the compressor restating its input, which is
exactly the shape `guard-oracle-must-not-restate-input` warns about.

⚠ This also CORRECTS §8's measurement as first taken: the `44`-statement "best block" reported for
`groundPPM` at every parameter point was a `count = 2` match, i.e. vacuous.  With three trips
required the oracle has **no certified loop at all**, which is the honest `0%`. -/
def proposeLoop (p : List PPMStmt) (L : Nat) : Option AffineLoop :=
  if L == 0 || p.length % L != 0 || p.length < 3 * L then none else
  let b := p.take L
  match ((b.zip ((p.drop L).take L)).foldr (fun q acc =>
      match acc, deltasOf (siteNats q.1) (siteNats q.2) with
      | some t, some d => some (d :: t)
      | _, _ => none) (some [])) with
  | none => none
  | some ds => some ⟨b, ds, p.length / L⟩

/-- Try every period up to `Lmax`; keep the first proposal that CERTIFIES.  ⚠ A proposal that does
not certify is discarded, not repaired — the checker is the only thing that decides. -/
def findLoop (p : List PPMStmt) (Lmax : Nat) : Option AffineLoop :=
  ((List.range Lmax).drop 1).findSome? (fun L =>
    match proposeLoop p L with
    | some A => if A.certifies p then some A else none
    | none => none)

/-- One repeat, as `SysProg`, with the loop sitting at statement index `base` in the whole schedule.

⚠ **`lo` IS FORCED TO 0 AND THAT IS NOT COSMETIC.**  `Compile.toTrace` and the VM's expander both
place trip `i` at `i · period` — the ABSOLUTE loop index, not `(i − lo) · period`.  A loop starting
at `lo ≠ 0` would therefore need the body shifted by `−lo · period`, which truncated `Nat`
subtraction would silently clamp.  §8's walker refuses such a loop and unrolls it instead. -/
def loopBodyAt (τ base : Nat) (v : String) (A : AffineLoop) : SysProg :=
  seqAll (((A.body.zip A.deltas).zipIdx).flatMap (fun q =>
    let sites := ((siteNats q.1.1).zip q.1.2).map
                   (fun s => Site.patchAt (affineSite v s.1 s.2))
    [SysProg.op { kind := .measure 0, qubits := sites,
                  startAt := ⟨.lit ((base + q.2) * (2 * τ)), .cycles⟩ },
     SysProg.op { kind := .decodeSyndrome (.lit τ), qubits := sites,
                  startAt := ⟨.lit ((base + q.2) * (2 * τ) + τ), .cycles⟩ }]))

/-- The whole-program case: the loop is the entire schedule, so it starts at index 0. -/
def loopBody (τ : Nat) (v : String) (A : AffineLoop) : SysProg := loopBodyAt τ 0 v A

/-- **★★★★ THE PARAMETRIC PROGRAM.**  One loop header for the whole schedule. -/
def loopProg (τ : Nat) (A : AffineLoop) : SysProg :=
  .forRange "k" (.lit 0) (.lit A.count)
    ⟨.lit (A.body.length * (2 * τ)), .cycles⟩ (loopBody τ "k" A)

/-- The period `loopProg` emits is the body's own extent — so trip `k+1`'s first merge starts exactly
when trip `k`'s last decode ends, and no two trips share a cycle. -/
theorem loopProg_period (τ : Nat) (A : AffineLoop) :
    (loopProg τ A).periodOf = some ⟨.lit (A.body.length * (2 * τ)), .cycles⟩ := rfl

/-- **THE PARAMETRIC ARTIFACT.**  `none` when the program has no certified loop — which, per §8's
measurement, is the case for the oracle and is reported rather than papered over. -/
def loopListing (d τ Lmax : Nat) (p : List PPMStmt) : Option String :=
  (findLoop p Lmax).map (fun A => lpProvenance d τ ++ SysProg.pretty (loopProg τ A) ++ "\n")

/-! ### ⚠ NON-VACUITY, AND THE NEGATIVE CONTROL THAT MATTERS MOST. -/

/-- Four merges walking one wire and one ancilla — the shape the QPE readout has. -/
def walkProg : List PPMStmt :=
  [.measure 0 [⟨0, .z⟩], .measure 1 [⟨1, .z⟩], .measure 2 [⟨2, .z⟩], .measure 3 [⟨3, .z⟩]]

/-- **★★★★ A REAL LOOP IS FOUND AND CERTIFIED.** -/
theorem walkProg_compresses :
    (findLoop walkProg 4).isSome = true
    ∧ ((findLoop walkProg 4).map (fun A => (A.body.length, A.count))) = some (1, 4) := by
  refine ⟨by decide, by decide⟩

/-- **⚠★★★★★★ A BLOCK THAT WALKS ONE SITE UP AND ANOTHER DOWN IS CERTIFIED.**

This is the shape a ripple-carry adder actually emits — measured on `shorArith 3 5 2 3` as
`[0,14] → [1,13] → [2,12]` — and the `Nat`-stride version of `deltasOf` REFUSED it, which is what
produced a spurious "the oracle has no loop structure" verdict.  Pinned so the sign cannot be
dropped again. -/
theorem opposing_strides_compress :
    ((findLoop [PPMStmt.measure 0 [⟨0, .z⟩, ⟨14, .z⟩], .measure 1 [⟨1, .z⟩, ⟨13, .z⟩],
                .measure 2 [⟨2, .z⟩, ⟨12, .z⟩]] 3).map (fun A => (A.body.length, A.count, A.deltas)))
      = some (1, 3, [[1, -1]]) := by decide

/-- **⚠★★★★★★ AND A PROGRAM WITH NO AFFINE PERIOD IS REFUSED.**  Sites `0,5,1,9,2,3` are an
arithmetic progression at no period: `L = 1` is not a progression, `L = 2` predicts `[2,13]` for the
third trip against the actual `[2,3]`, and `L = 3` would be a two-trip proposal, which is excluded.
So `findLoop` returns `none` rather than printing a listing that denotes a different program.

This is the control that makes §8's `0%` meaningful: the compressor CAN say no. -/
theorem aperiodic_is_refused :
    findLoop [PPMStmt.measure 0 [⟨0, .z⟩], .measure 1 [⟨5, .z⟩], .measure 2 [⟨1, .z⟩],
              .measure 3 [⟨9, .z⟩], .measure 4 [⟨2, .z⟩], .measure 5 [⟨3, .z⟩]] 6 = none := by decide

/-- ⚠★★★★★ …and the two-trip exclusion BITES.  The aperiodic sites `0,5,1,9` DO certify at `L = 2`
with `count = 2` — the strides `[+1]`, `[+4]` were read from trip 0 → trip 1 and are then checked
against trip 0 and trip 1.  Nothing was tested.  Pinned so the guard cannot be relaxed silently. -/
theorem two_trip_certificate_is_vacuous :
    (AffineLoop.certifies ⟨[PPMStmt.measure 0 [⟨0, .z⟩], .measure 1 [⟨5, .z⟩]], [[1], [4]], 2⟩
      [PPMStmt.measure 0 [⟨0, .z⟩], .measure 1 [⟨5, .z⟩],
       .measure 2 [⟨1, .z⟩], .measure 3 [⟨9, .z⟩]]) = true := by decide

/-- ...and a WRONG proposal does not certify, so the checker is not a formality. -/
theorem wrong_stride_does_not_certify :
    (AffineLoop.certifies ⟨[PPMStmt.measure 0 [⟨0, .z⟩]], [[2]], 4⟩ walkProg) = false := by decide

/-! ## §9. ★★★★★★ THE SEGMENTED EMITTER — A LOOP WHEREVER THE PROGRAM HAS ONE.

§8's `findLoop` asks whether the WHOLE program is one loop.  No real schedule is: Shor's arithmetic
is `prologue ++ loop ++ middle ++ loop ++ epilogue`, so a single-loop search reports `none` and that
verdict says nothing about the program's structure.  ⚠ It is exactly the failure mode that produced
the earlier "the oracle is aperiodic" reading.

A schedule is therefore a **list of segments**, each either literal statements or a certified loop.
The segmentation is produced by an UNTRUSTED walker over `Descent.PPMSym` — which still has the
`forRange` nodes `PPMSym.rots` would destroy — and lives in `scripts/DumpListings.lean`, not here,
so that `System/` acquires no dependency on `Descent/`.  Whatever the walker proposes, `segsCertify`
decides whether it denotes the program, and nothing is emitted unless it does.

⚠ The walker's loop BOUNDS come from `PPMSym`'s own `GExpr`s, so they are the program's bounds and
not a period guessed from the output.  That is the difference between a compressed listing and a
parametric one, and it is why the compression route of §8 could never have sufficed.

## ⚠★★★★★★ THE MEASURED RESULT, AND WHERE THE RESIDUAL LIVES

On `shorArith 3 5 2 3` the walker emits **3 segments, 2 of them loops, rolling 198 of 10 971
statements — 1%**.  The listing is 987 888 bytes against the flat 998 094.

That 1% is **not** a limitation of this emitter, and the distinction matters:

* The loops it DOES roll (`for s in 0..<3`, `for r in 0..<3`, 33 statements each) are rolled with
  bounds from the program.
* The loop it does not is `for w in 0..<3`, whose trips lower to **1779 / 1757 / 1801** statements.
  Three different bodies.  `SysProg.forRange` carries ONE body at a fixed period, so this is not
  expressible — not conservatively paddable either, because the trips differ in CONTENT and not
  only in length, and there is no no-op to pad with.
* The trips differ because `shorArith` is `Circ.expand shorGadgets 16 (.call "modMulMCP" [.lit bits,
  .lit N, .lit a, .lit ainv])` — the modular multiplier is **specialised to the constants `a` and
  `N`**, so its `ite`s resolve differently per trip and each window genuinely does different work.

So the residual is a property of the ALGORITHM as compiled, not of the pipeline.  ⚠ It also does not
go away at RSA scale: a constant-specialised multiplier has this shape at every size.  A
shape-uniform lowering — windowed arithmetic with the constants as classical table DATA rather than
as branch conditions, which is what GE2021 actually does — would roll; that is a different circuit,
and constructing it is not in scope here.

⚠ At `bits = 2` the walker rolls NOTHING, because those loops run two trips and a two-trip
certificate is vacuous.  That is a fact about the instance, not about the emitter. -/

/-- A stretch of the schedule: literal statements, or `trips` repeats of a certified affine loop. -/
inductive Seg where
  | flat (stmts : List PPMStmt)
  | loop (v : String) (A : AffineLoop)

/-- The sites a segment denotes. -/
def Seg.sites : Seg → List (List Int)
  | .flat ss => actualSites ss
  | .loop _ A => A.expand

/-- Statements a segment costs — and hence how far it advances the clock. -/
def Seg.length : Seg → Nat
  | .flat ss => ss.length
  | .loop _ A => A.count * A.body.length

/-- **★★★★★★ THE CERTIFICATE FOR THE WHOLE SEGMENTATION.**  Nothing lost, nothing invented, order
preserved — the same clause `layeringOK` opens with, one level up. -/
def segsCertify (segs : List Seg) (p : List PPMStmt) : Bool :=
  (segs.flatMap Seg.sites) == actualSites p

theorem segsCertify_sound {segs : List Seg} {p : List PPMStmt} (h : segsCertify segs p = true) :
    segs.flatMap Seg.sites = actualSites p := eq_of_beq h

/-- ...so the segments account for exactly the program's statements. -/
theorem segsCertify_length {segs : List Seg} {p : List PPMStmt} (h : segsCertify segs p = true) :
    (segs.flatMap Seg.sites).length = p.length := by
  rw [segsCertify_sound h]; simp [actualSites]

/-- A segment at statement index `base`. -/
def Seg.emit (τ base : Nat) : Seg → SysProg
  | .flat ss => seqAll ((ss.zipIdx).flatMap (fun q =>
      [SysProg.op (mergeOp ((base + q.2) * (2 * τ)) q.1),
       SysProg.op (decodeOp ((base + q.2) * (2 * τ)) τ q.1)]))
  | .loop v A => .forRange v (.lit 0) (.lit A.count)
      ⟨.lit (A.body.length * (2 * τ)), .cycles⟩ (loopBodyAt τ base v A)

/-- **THE SEGMENTED PROGRAM.**  Each segment placed after the one before it. -/
def emitSegs (τ : Nat) (segs : List Seg) : SysProg :=
  seqAll (segs.foldl (fun st sg => (st.1 ++ [sg.emit τ st.2], st.2 + sg.length)) ([], 0)).1

/-- **THE PARAMETRIC ARTIFACT.**  `none` unless the segmentation certifies against the program. -/
def segListing (d τ : Nat) (segs : List Seg) (p : List PPMStmt) : Option String :=
  if segsCertify segs p
  then some (lpProvenance d τ ++ SysProg.pretty (emitSegs τ segs) ++ "\n")
  else none

/-- Loop segments in a segmentation — the measure of how parametric the listing is. -/
def loopSegs (segs : List Seg) : Nat :=
  segs.countP (fun sg => match sg with | .loop _ _ => true | .flat _ => false)

/-- Statements covered by loop segments rather than printed literally. -/
def rolledStmts (segs : List Seg) : Nat :=
  (segs.map (fun sg => match sg with | .loop _ A => A.count * A.body.length | .flat _ => 0)).sum

/-! ### ⚠ THE CONTROL: a segmentation that LIES is refused. -/

/-- A correct two-segment split of `walkProg` — one flat statement, then a 3-trip loop. -/
def walkSegs : List Seg :=
  [.flat [.measure 0 [⟨0, .z⟩]],
   .loop "k" ⟨[.measure 1 [⟨1, .z⟩]], [[1]], 3⟩]

theorem walkSegs_certifies : segsCertify walkSegs walkProg = true := by decide

/-- **⚠★★★★★ AND DROPPING A STATEMENT IS CAUGHT.**  Same segmentation with the loop shortened to two
trips: it still type-checks, still emits a listing shape, and `segsCertify` refuses it.  Without this
the walker could silently shorten a loop and the listing would price a smaller program. -/
theorem short_loop_is_refused :
    segsCertify [.flat [.measure 0 [⟨0, .z⟩]],
                 .loop "k" ⟨[.measure 1 [⟨1, .z⟩]], [[1]], 2⟩] walkProg = false := by decide

/-- ...and so is a segmentation with the right COUNT but the wrong stride. -/
theorem wrong_stride_segmentation_is_refused :
    segsCertify [.flat [.measure 0 [⟨0, .z⟩]],
                 .loop "k" ⟨[.measure 1 [⟨1, .z⟩]], [[2]], 3⟩] walkProg = false := by decide

/-! ## §10. THE GATE. -/

#verify_clean mergeOp_is_occOf
#verify_clean serialise_layers_length
#verify_clean serialise_layers_singleton
#verify_clean pairUp_flatten
#verify_clean pairProg_length
#verify_clean demoParallel_listing
#verify_clean parallelise_halves
#verify_clean dPair_compatible
#verify_clean greedySchedule_prog
#verify_clean greedySchedule_le_serial
#verify_clean greedySchedule_cannot_beat_halving
#verify_clean greedySchedule_layer_admitted
#verify_clean greedySchedule_degenerates_without_a_licence
#verify_clean greedySchedule_widens
#verify_clean greedySchedule_serialises_the_teleport_pair
#verify_clean AffineLoop.certifies_sound
#verify_clean AffineLoop.certifies_length
#verify_clean loopProg_period
#verify_clean walkProg_compresses
#verify_clean opposing_strides_compress
#verify_clean aperiodic_is_refused
#verify_clean wrong_stride_does_not_certify
#verify_clean two_trip_certificate_is_vacuous
#verify_clean segsCertify_sound
#verify_clean segsCertify_length
#verify_clean walkSegs_certifies
#verify_clean short_loop_is_refused
#verify_clean wrong_stride_segmentation_is_refused

end FormalRV.System.PPMListing
