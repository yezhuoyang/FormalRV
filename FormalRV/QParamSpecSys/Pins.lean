/-
  FormalRV.QParamSpecSys.Pins
  ───────────────────────────
  **THE SYSTEM-LEVEL OBLIGATION, RUN.**

  `QParamSys` holds a listing to its STRUCTURE (it parses, and re-prints character-for-character).
  `QParamSpecSys` holds it to its RESOURCE and its SYSTEM INVARIANTS: every key a `.sysprog` writes
  in `resource { … }` equals what the parse counts, and the schedule fits.

  ★★ **THE MAGIC DEFECT IS CLOSED, AND §6 IS NOW AN EQUALITY.**  Until `EmitSysExercises` was
  switched to the magic-aware emitter, four of the six listings claimed magic states in their own
  headers and scheduled `request_magic` ZERO times — `60_GE2021` claimed 378 and scheduled none.
  The cause was `PPMListing.mergeOp`, which hard-codes `.measure 0` for EVERY statement, so a
  `useT`/`useCCZ` came out as an ordinary logical measurement.  `FullSyscall.emitFull` already
  routed them correctly; the defect was choosing the wrong emitter.  §6 now pins
  `header claim = scheduled count` on all six, and `magicSupplyOK` is a REAL check on four of them.

  ⚠⚠ **BUT READ §5 BEFORE QUOTING A GREEN RESULT.**  Three of the five invariants are still
  satisfied by having nothing to check: no listing declares a record band, marks an instruction
  adaptive, or contains a loop.

  ★ THE NUMBERS CROSS-VALIDATE ACROSS FOUR LAYERS.  The PPM statement counts measured independently
  in earlier work — DJ 95, Grover 88, MeasAdder 378, Lookup 328 — appear here as exactly one
  `measure` and one `decode_syndrome` per PPM statement, plus one `request_magic` per magic
  injection.  Nothing here was transcribed from those; the agreement is what makes it evidence.
-/
import FormalRV.QParamSpecSys.Check
import FormalRV.QParamSys.ExampleCorpus
import FormalRV.System.RecordBands

namespace FormalRV.QParamSpecSys.Pins

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSpecSys
open FormalRV.QParamSys.ExampleCorpus
open FormalRV.QEC.Parametric

set_option maxRecDepth 1000000

/-! ## §1. ★★ THE OBLIGATION OVER THE WHOLE CORPUS.

⚠ ALL SIX, including the two too large to bind as terms.  `#sys_resource` streams: it parses,
counts, checks every declared key against the count, runs the five invariants, and REFUSES on a
mismatch.  This is the load-bearing check in this file. -/

#sys_resource "FormalRV/System/Exercises/10_DJ.sysprog"
#sys_resource "FormalRV/System/Exercises/20_Grover.sysprog"
#sys_resource "FormalRV/System/Exercises/30_MeasAdder.sysprog"
#sys_resource "FormalRV/System/Exercises/40_Lookup.sysprog"
#sys_resource "FormalRV/System/Exercises/60_GE2021.sysprog"
#sys_resource "FormalRV/System/Exercises/70_Gidney2025.sysprog"

/-! ## §2. The counted cost, pinned.

⚠ `#guard`, not `rfl`: these walk long lists and the kernel need not reduce them.
⚠⚠ MEASURED, THEN WRITTEN DOWN — never guessed and never inherited from the emitter. -/

#guard costOf djSys.body      == ⟨190, 95, 95, 0, 0, 0, 0, 0, 0, 0, 0, 95⟩
#guard costOf groverSys.body  == ⟨176, 88, 88, 0, 0, 0, 0, 0, 0, 0, 0, 88⟩
#guard costOf measAddSys.body == ⟨777, 378, 378, 21, 0, 0, 0, 0, 0, 0, 0, 399⟩
#guard costOf lookupSys.body  == ⟨677, 328, 328, 21, 0, 0, 0, 0, 0, 0, 0, 349⟩

/-! ★ ONE `measure` AND ONE `decode_syndrome` PER PPM STATEMENT, PLUS ONE `request_magic` PER MAGIC
INJECTION — the cross-layer identity, stated as an equation rather than left for a reader to spot. -/
#guard (costOf djSys.body).measures == 95   ∧ (costOf djSys.body).decodes == 95
#guard (costOf groverSys.body).measures == 88 ∧ (costOf groverSys.body).decodes == 88
#guard (costOf measAddSys.body).measures == 378 ∧ (costOf measAddSys.body).decodes == 378
#guard (costOf lookupSys.body).measures == 328 ∧ (costOf lookupSys.body).decodes == 328

/-! ★★ AND THE INSTRUCTION TOTAL IS EXACTLY `2 · measurements + magic` — so no instruction is
unaccounted for and none is double-counted. -/
#guard (costOf measAddSys.body).ops == 2 * 378 + 21
#guard (costOf lookupSys.body).ops  == 2 * 328 + 21
#guard (costOf djSys.body).ops      == 2 * 95 + 0

/-! ⚠ `syscalls` IS NOT `ops`, and the gap is the point: `opSyscalls` counts DRAWS FROM A SUPPLY, so
a `measure` costs none while a decode and a magic request each cost one.  `System/Compile.lean`
records that counting routes and resets here would make `sched_matches_compiled` false. -/
#guard (costOf measAddSys.body).syscalls == 378 + 21
#guard (costOf djSys.body).syscalls == 95
#guard (costOf djSys.body).syscalls != (costOf djSys.body).ops

/-! ## §3. Timing — the hold model reused from `System/Compile.lean`, not re-derived. -/

#guard makespan 27 litEnv djSys.body      == 5130
#guard makespan 27 litEnv groverSys.body  == 4752
#guard makespan 27 litEnv measAddSys.body == 31374
#guard makespan 27 litEnv lookupSys.body  == 27224

/-! ★★ AND `makespan` AGREES WITH `Compile.lastEndAt` — CHECKED, not asserted.

`makespan` folds `Compile.opHold` over `opsOf` because `lastEndAt` recurses structurally and
overflows on `60_GE2021`.  Two definitions of one quantity is the "two rails" shape this repo keeps
finding defects in, so they are pinned equal on every listing where `lastEndAt` can run at all. -/
#guard makespan 27 litEnv djSys.body      == FormalRV.System.Compile.lastEndAt 27 litEnv djSys.body
#guard makespan 27 litEnv groverSys.body  == FormalRV.System.Compile.lastEndAt 27 litEnv groverSys.body
#guard makespan 27 litEnv measAddSys.body == FormalRV.System.Compile.lastEndAt 27 litEnv measAddSys.body
#guard makespan 27 litEnv lookupSys.body  == FormalRV.System.Compile.lastEndAt 27 litEnv lookupSys.body

/-! ⚠ THE MAGIC PREFIX COSTS TIME, AND THAT IS THE POINT OF SCHEDULING IT.  A layer is now
`29 + 2·27 = 83` cycles where a magic-free one is `2·27 = 54`, so MeasAdder's span rose 20412 →
31374 when its 21 injections stopped being invisible.  ★ DJ and Grover are UNCHANGED — they draw
none, `mh = 0`, and their listings are byte-identical across the fix. -/
#guard makespan 27 litEnv measAddSys.body == 378 * 83
#guard makespan 27 litEnv djSys.body == 95 * 54

/-! ⚠ THE CONTROL FOR `litEnv`.  Every number above is computed with every variable at 0.  That is
sound only because the listings are fully instantiated — which is CHECKED, not assumed. -/
#guard hasFreeIndex djSys.body == false
#guard hasFreeIndex groverSys.body == false
#guard hasFreeIndex measAddSys.body == false
#guard hasFreeIndex lookupSys.body == false

/-! ## §4. The invariants hold. -/

#guard startsMonotone 27 litEnv djSys.body
#guard serialFits 27 litEnv djSys.body
#guard siteExclusive 27 litEnv djSys.body
#guard magicSupplyOK 27 1 litEnv djSys.body
#guard reactionOK 27 10 litEnv djSys.body

#guard startsMonotone 27 litEnv measAddSys.body
#guard serialFits 27 litEnv measAddSys.body
#guard siteExclusive 27 litEnv measAddSys.body
#guard magicSupplyOK 27 1 litEnv measAddSys.body
#guard startsMonotone 27 litEnv lookupSys.body
#guard serialFits 27 litEnv lookupSys.body
#guard siteExclusive 27 litEnv lookupSys.body

/-! ## §5. ⚠⚠⚠ WHAT THOSE GREENS ARE WORTH — the vacuity table.

Every witness below is the number of instructions that COULD have falsified the matching invariant.
★ TWO OF THE FOUR COLUMNS ARE NOW REAL.  `magicDraws` became non-zero when the injections started
being scheduled; `bandDecls` became non-zero when the listings started declaring their syndrome
bands.  `adaptiveOps` and `loops` are still zero, and the invariants keyed on them still check
nothing — which is why the table is here rather than a bare tick. -/

#guard witnessOf litEnv djSys.body      == ⟨190, 0, 0, 190, 0⟩
#guard witnessOf litEnv groverSys.body  == ⟨176, 0, 0, 176, 0⟩
#guard witnessOf litEnv measAddSys.body == ⟨777, 21, 39, 756, 0⟩
#guard witnessOf litEnv lookupSys.body  == ⟨677, 21, 75, 656, 0⟩

/-! ⚠ THE 21 MAGIC DRAWS DECLARE NO BAND, and that is correct: a factory request moves no
classical record.  `777 = 756 + 21` is the arithmetic that says so. -/
#guard (costOf measAddSys.body).ops
         == (volumeOf litEnv measAddSys.body).declaring + (costOf measAddSys.body).magic

/-! ★ SO `magicSupplyOK` NOW CHECKS SOMETHING on MeasAdder: 21 draws against a supply of
`⌊31374 / 135⌋ = 232` from one factory.  It is satisfied with room, and — unlike before — it is
satisfied by ARITHMETIC rather than by having no draws to weigh. -/
#guard (costOf measAddSys.body).magic == 21
#guard 21 ≤ 1 * (makespan 27 litEnv measAddSys.body / distillPeriod)

/-! ## ★★ `reactionOK` CHECKS SOMETHING NOW.

It was vacuous because `PPMListing.mergeOp` never set `adaptive`, not because the corpus lacked
adaptive work: the PPM programs carry 39 (`30_MeasAdder`) and 75 (`40_Lookup`) `measureSel`
statements, and `Compile.schedStmt` marks exactly that constructor on its own rail — *"the one
source constructor that is inherently reaction-limited"*.  `mergeOp` now agrees with it. -/

#guard countAdaptive measAddSys.body == 39
#guard countAdaptive lookupSys.body == 75

/-! ★ AND THE MARKER TRACKS THE SOURCE, not the instruction count: DJ and Grover are pure
H/CX/measure and carry NO `measureSel`, so they stay at zero.  A marker that fired on everything
would satisfy the two lines above and mean nothing. -/
#guard countAdaptive djSys.body == 0
#guard countAdaptive groverSys.body == 0

/-! ## ★★★ AND `reactionOK` IS SEEN TO REFUSE — ON REAL CORPUS DATA, AT A KNOWN BOUNDARY.

⚠⚠ THIS FILE PREVIOUSLY HAD NO NEGATIVE CONTROL FOR `reactionOK` AT ALL.  Every other invariant
had one; this one was asserted green on listings that contained nothing for it to check, which is
two independent ways of meaning nothing at once.

The schedule leaves exactly `mh = d + 2 = 29` cycles between a layer's last decode ending and the
next layer's merge — the magic prefix.  So the check passes for every reaction budget up to 29 and
FAILS at 30, and that boundary is the proof it is live: it is not `true` by construction, it is
`true` because the schedule affords the slack. -/

#guard reactionOK 27 10 litEnv measAddSys.body == true    -- the machine's react
#guard reactionOK 27 29 litEnv measAddSys.body == true    -- exactly the magic prefix
#guard reactionOK 27 30 litEnv measAddSys.body == false   -- ★ one cycle past it, REFUSED
#guard reactionOK 27 29 litEnv lookupSys.body  == true
#guard reactionOK 27 30 litEnv lookupSys.body  == false

/-! ⚠ AND THE BOUNDARY IS THE PREFIX, NOT A COINCIDENCE: `29 = 27 + 2 = d + 2`, the hold
`Compile.opHold` charges a `request_magic`, which is what `EmitSysExercises` uses for `mh`. -/
#guard FormalRV.System.Compile.opHold 27 (.requestMagic 0) == 29

/-! ⚠ A LISTING WITH NO MAGIC HAS NO SUCH SLACK, so an adaptive op in one would be refused at ANY
positive reaction budget.  Constructed, because the corpus has no such listing — DJ and Grover carry
no `measureSel`, and every program that does also draws magic. -/
private def tightAdaptive : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .cycles⟩ },
    .op { kind := .decodeSyndrome (.lit 27), qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 27, .cycles⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 54, .cycles⟩, adaptive := true } ]

#guard reactionOK 27 0 litEnv tightAdaptive == true    -- a zero budget is always met
#guard reactionOK 27 1 litEnv tightAdaptive == false   -- ★ one cycle of reaction is NOT afforded

/-! ## ★★ DECODE VOLUME IS NO LONGER ZERO-INFORMATION.

`SysOp.writes`/`reads` were added because a decoder input size RECONSTRUCTED from `rounds × patches
× checks` reports the model's number whatever the program does — measurably: the VM's syndrome
figure was invariant to an 8× swing in it.  The fields were then populated by NOTHING, so every
listing declared no band and the quantity went straight back to being recomputed.
`System/RecordBands.lean` now writes it into the artifact, and `decode_bits` is a CHECKED key. -/

#guard (volumeOf litEnv djSys.body).declaring == 190
#guard (volumeOf litEnv lookupSys.body).declaring == 656
#guard (volumeOf litEnv djSys.body).readBits == 2417688
#guard (volumeOf litEnv lookupSys.body).readBits == 10221120

/-! ★ EVERY MERGE DECLARES A BAND AND EVERY DECODE CONSUMES ONE — so `declaring` is exactly the
instruction count, and no decode is left ingesting syndrome nothing produced. -/
#guard (volumeOf litEnv djSys.body).declaring == (costOf djSys.body).ops
#guard (volumeOf litEnv measAddSys.body).declaring
         == (costOf measAddSys.body).measures + (costOf measAddSys.body).decodes

/-! ★★ AND WHAT IS WRITTEN IS WHAT IS READ.  A merge's band and its decode's band are the same
range, so the totals agree — a listing whose decodes ingested more or less than its merges produced
would break this without breaking any count above. -/
#guard (volumeOf litEnv djSys.body).readBits == (volumeOf litEnv djSys.body).writeBits
#guard (volumeOf litEnv measAddSys.body).readBits == (volumeOf litEnv measAddSys.body).writeBits

/-! ★ THE WIDTH AGREES WITH THE `.qec` LAYER on the same event: `10_DJ.qec` writes
`extract T0[0][0] rounds=27 -> c[0,39312)` where the listing writes `s[0:39312]`, and
`39312 = 27 · 728 · 2`. -/
#guard FormalRV.System.RecordBands.bandWidth 27 2 == 39312
#guard FormalRV.System.RecordBands.patchChecks 27 == 728

/-! ⚠ THE COMPANION IS STILL MANDATORY.  `decode_bits: 0` is also what a listing declaring nothing
looks like; only `bands_declared` separates the two.  Pinned by CONSTRUCTING the vacuous case. -/
#guard (volumeOf litEnv (Parser.spine
          [.op { kind := .decodeSyndrome (.lit 27), qubits := [Site.patchAt (.lit 0)],
                 startAt := ⟨.lit 0, .cycles⟩ }])).readBits == 0
#guard (volumeOf litEnv (Parser.spine
          [.op { kind := .decodeSyndrome (.lit 27), qubits := [Site.patchAt (.lit 0)],
                 startAt := ⟨.lit 0, .cycles⟩ }])).declaring == 0

/-! ⚠⚠ AND THE LOOPS ARE STILL GONE.  `forRange` — and the affine-schedule obligation it carries —
is exercised by NOTHING in this corpus.  `60_GE2021.sysprog` is 9,728 fully-unrolled instructions,
which is the artifact `SysProg.pretty` exists to prevent. -/
#guard countLoops measAddSys.body == 0
#guard measAddSys.body.periodOf == none

/-! ## §5c. ⚠⚠ THE LOOP ARM, WHICH NO SHIPPED LISTING REACHES — AND THE DEFECT IT WAS HIDING.

The corpus is fully unrolled, so every `forRange` arm in this file's walks was dead code.  Dead code
that computes a NUMBER is the dangerous kind: `windows` took each op's `startAt` as its absolute
time, which inside a loop is the time RELATIVE TO A TRIP, so `makespan` under-reported a looping
schedule BY ITS TRIP COUNT — the one quantity every timing claim rests on.  Nothing could see it
because nothing loops, and nothing loops because the emitter unrolls: one gap was hiding the other.

★ So the loop arm is exercised HERE, on a constructed listing, and pinned.  These are the numbers a
loop-preserving emitter would have to reproduce. -/

/-- A 4-trip loop, period 54: one merge and its decode per trip. -/
private def looped4 : SysProg :=
  .forRange "i" (.lit 0) (.lit 4) ⟨.lit 54, .cycles⟩ (Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.var "i")], startAt := ⟨.lit 0, .cycles⟩ },
    .op { kind := .decodeSyndrome (.lit 27), qubits := [Site.patchAt (.var "i")],
          startAt := ⟨.lit 27, .cycles⟩ } ])

/-! ★★ THE MAKESPAN IS THE WHOLE LOOP, NOT ONE TRIP: `(4-1)·54 + 54 = 216`.
⚠ It read **54** before this was fixed. -/
#guard makespan 27 litEnv looped4 == 216
#guard makespan 27 litEnv looped4 == 3 * 54 + 54

/-! ⚠ AND IT SCALES WITH THE TRIP COUNT — a makespan that ignored the loop would be equal for both. -/
#guard makespan 27 litEnv
  (.forRange "i" (.lit 0) (.lit 8) ⟨.lit 54, .cycles⟩ (Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.var "i")], startAt := ⟨.lit 0, .cycles⟩ },
    .op { kind := .decodeSyndrome (.lit 27), qubits := [Site.patchAt (.var "i")],
          startAt := ⟨.lit 27, .cycles⟩ } ])) == 7 * 54 + 54

/-! ⚠ `costOf` COUNTS THE BODY ONCE — a resource figure over a looping listing is PER TRIP.  That is
deliberate (the trip count is an `IdxExpr` and need not be a literal), and it is pinned so the
number is never read as a whole-program total. -/
#guard (costOf looped4).ops == 2
#guard (costOf looped4).measures == 1
#guard countLoops looped4 == 1

/-! ★ A ZERO-TRIP LOOP OCCUPIES NO TIME — the `n = 0` arm, which a `(n-1)` written without the guard
would wrap around on `Nat`. -/
#guard makespan 27 litEnv
  (.forRange "i" (.lit 0) (.lit 0) ⟨.lit 54, .cycles⟩
    (.op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .cycles⟩ })) == 0

/-! ⚠⚠ WHAT THE LOOP ARM DOES **NOT** CHECK.  `windows` visits ONE representative trip, so
`serialFits`/`siteExclusive` say nothing about conflicts BETWEEN trips — that is
`Schedule.body_fits_no_cross_trip_conflict`, the obligation `forRange`'s period exists to carry.
Enumerating every trip is not available: `hi` is an `IdxExpr` and need not be a literal.
Pinned as a LIMIT, so a green result here is not read as more than it is. -/
#guard serialFits 27 litEnv looped4 == true
#guard (windows 27 litEnv looped4).length == 2   -- ⚠ TWO windows for a FOUR-trip loop

/-! ## §5d. ⚠⚠⚠ WHICH LEVEL THESE LISTINGS ARE ACTUALLY AT — PINNED, NOT ASSERTED.

These files live under `System/` and were presented as system-level.  They are **LOGICAL**: every
site names a CODE PATCH, and a line reading `measure basis=0 [q[0], q[13]]` is a lattice-surgery
merge of two patches measuring Z̄⊗Z̄ — there is no physical operation that measures two qubits.
Its `d` rounds of syndrome extraction are folded into an opaque 27-cycle hold.

★ So the level is a COUNT now, pinned here and reported by `#sys_resource` on every build.  These
lines are the honest statement of the gap, and they are what a lowering pass has to move. -/

#guard logicalOps djSys.body      == 184 ∧ physicalOps djSys.body      == 0
#guard logicalOps groverSys.body  == 172 ∧ physicalOps groverSys.body  == 0
#guard logicalOps measAddSys.body == 771 ∧ physicalOps measAddSys.body == 0
#guard logicalOps lookupSys.body  == 671 ∧ physicalOps lookupSys.body  == 0

/-! ⚠⚠ AND THE COLUMNS DO NOT SUM TO `ops` — SIX DJ INSTRUCTIONS NAME NO QUBIT AT ALL.

`measure []` and `decode_syndrome []`, emitted for `PPMStmt.record` statements whose `stmtQubits` is
empty: a record names classical slots and touches no qubit, so the lowering produced a merge and a
decode over NOTHING.  The site-register split is what made them visible — under one undifferentiated
index space they counted as ordinary logical ops.  ★ The accounting identity is pinned so the three
columns cannot drift apart again. -/
#guard logicalOps djSys.body + physicalOps djSys.body + siteless djSys.body
         == (costOf djSys.body).ops
#guard siteless djSys.body == 6
#guard siteless measAddSys.body == 6
#guard siteless lookupSys.body == 6

/-! ★ NOT ONE OF THEM IS LOWERED. -/
#guard fullyPhysical djSys.body == false
#guard fullyPhysical measAddSys.body == false

/-! ⚠ THE CORROBORATING TELL: a physical schedule is dominated by CNOTs, and there is not ONE
two-qubit gate in the whole corpus. -/
#guard (costOf djSys.body).gate2q == 0
#guard (costOf measAddSys.body).gate2q == 0
#guard (costOf lookupSys.body).gate2q == 0

/-! ⚠⚠ AND THE `measure` HOLD IS `d`, NOT 1 — which is what a LOGICAL measurement costs, because the
`d` extraction rounds are hidden inside it.  A physical measurement takes one cycle. -/
#guard FormalRV.System.Compile.opHold 27 (.measure 0) == 27
#guard FormalRV.System.Compile.opHold 27 (.gate1q 0) == 1

/-! ★★ THE CONTROLS — the field DISCRIMINATES, it is not a constant.

A tag that read `.logical` for everything would satisfy every line above.  These construct both
kinds and show the census and `fullyPhysical` separate them. -/

private def physOp (k : SysOpKind) (qs : List Site) (n : Nat) : SysProg :=
  .op { kind := k, qubits := qs, startAt := ⟨.lit n, .cycles⟩ }

/-- A three-instruction PHYSICAL fragment: allocate a syndrome ancilla, route it with its data
qubit, then the CNOT.  ⚠ The route is not decoration — in this model a two-qubit gate is only
permitted between qubits a `route` has brought together. -/
private def physFragment : SysProg :=
  Parser.spine [ physOp .allocAncilla [Site.ancAt (.lit 0)] 0, physOp .route [Site.ancAt (.lit 0), Site.dataAt (.lit 0)] 1, physOp (.gate2q 0) [Site.ancAt (.lit 0), Site.dataAt (.lit 0)] 2 ]

#guard physicalOps physFragment == 3
#guard logicalOps physFragment == 0
#guard fullyPhysical physFragment == true
#guard (costOf physFragment).gate2q == 1 ∧ (costOf physFragment).routes == 1
      ∧ (costOf physFragment).allocs == 1

/-! ⚠ A MIXED listing is neither — so `fullyPhysical` is not merely "has a physical op". -/
#guard fullyPhysical (Parser.spine [physOp .route [Site.ancAt (.lit 0), Site.dataAt (.lit 0)] 1,
         .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 2, .cycles⟩ }]) == false

/-! ⚠ AN EMPTY PROGRAM IS NOT A LOWERED PROGRAM. -/
#guard fullyPhysical .skip == false

/-! ## §5e. ★★★ THE FIRST PHYSICAL LISTING, AND THE FIRST PARAMETRIC LOOP.

`90_PhysExtraction_d3.sysprog` is syndrome extraction for the `[[9,1,3]]` rotated surface patch as
PHYSICAL system calls: every syndrome ancilla allocated by a system call, every check ROUTED before
its CNOTs, inside `for 0 ≤ r < R every 252 cycles:` — a loop whose bound is a PARAMETER.

★ It is the counter-example to the corpus: `physical_ops: 52, logical_ops: 0, gate2q: 24` against
the six logical listings' `physical_ops: 0, gate2q: 0`. -/

#sys_resource "FormalRV/System/Exercises/90_PhysExtraction_d3.sysprog" with R = 3

/-! ⚠⚠ AND IT IS REFUSED WITHOUT A PARAMETER POINT.  `hasFreeIndex` sees the loop BOUND now — it
walked `opsOf`, which discards `lo`/`hi`/`period`, so `for 0 ≤ r < R` answered `false`, `litEnv`
sent `R` to 0, and the listing was priced at `span = 0`.  The construct most likely to be mispriced
was the one construct the control could not see.  `Pins` cannot express "this command throws", so
the property is pinned on the predicate instead. -/
#guard hasFreeIndex (.forRange "r" (.lit 0) (.var "R") ⟨.lit 252, .cycles⟩
         (.op { kind := .allocAncilla, qubits := [Site.ancAt (.lit 0)],
                startAt := ⟨.lit 0, .cycles⟩ })) == true

/-! ★ AND A LOOP WITH LITERAL BOUNDS IS NOT FLAGGED — so the check is about FREE indices, not about
loops.  Without this, `hasFreeIndex` returning `true` on everything would satisfy the line above. -/
#guard hasFreeIndex (.forRange "r" (.lit 0) (.lit 27) ⟨.lit 252, .cycles⟩
         (.op { kind := .allocAncilla, qubits := [Site.ancAt (.lit 0)],
                startAt := ⟨.lit 0, .cycles⟩ })) == false

/-! ## §6. ★★ THE CROSS-LAYER EQUALITY — MAGIC CLAIMED IS MAGIC SCHEDULED.

Each listing's header records what the PPM program it was compiled from required.  It now equals
what the listing schedules, on every one.  ⚠ This was FALSE before the emitter fix — the four
non-zero rows all read `scheduled 0` — so these four lines are the regression test for it. -/

#guard djSys.header.claimedMagic      == some 0  ∧ (costOf djSys.body).magic == 0
#guard groverSys.header.claimedMagic  == some 0  ∧ (costOf groverSys.body).magic == 0
#guard measAddSys.header.claimedMagic == some 21 ∧ (costOf measAddSys.body).magic == 21
#guard lookupSys.header.claimedMagic  == some 21 ∧ (costOf lookupSys.body).magic == 21

/-! ⚠ `claimedMeas` IS STILL NOT THE SYSTEM-LEVEL `measures` COUNT.  The header's "Logical
measurements" is `countMeas` over the PPM program — a different quantity under a confusingly similar
name, and this one has NOT been reconciled.  Pinned so the two are never read as the same number. -/
#guard djSys.header.claimedMeas == some 57
#guard (costOf djSys.body).measures == 95

/-! ## §7. ⚠⚠ THE NEGATIVE CONTROLS — the checker really refuses.

One key perturbed at a time, and on more than one key, so the check is not merely looking at the
first. -/

#guard specSysCostOK djSys.body [("ops", 190)] == true
#guard specSysCostOK djSys.body [("ops", 191)] == false
#guard specSysCostOK djSys.body [("measures", 94)] == false
#guard specSysCostOK djSys.body [("decodes", 96)] == false
#guard specSysCostOK djSys.body [("syscalls", 190)] == false
#guard specSysCostOK djSys.body [("magic", 1)] == false
#guard specSysCostOK measAddSys.body [("magic", 20)] == false
#guard specSysCostOK measAddSys.body [("magic", 21)] == true
#guard specSysCostOK djSys.body [("ops", 190), ("measures", 1)] == false
/-! ⚠ AND THE NEW VOLUME KEYS REFUSE TOO — a column added without a control is a column that has
never been seen to check anything. -/
#guard specSysCostOK djSys.body [("decode_bits", 2417688)] == true
#guard specSysCostOK djSys.body [("decode_bits", 2417687)] == false
#guard specSysCostOK djSys.body [("bands_declared", 190)] == true
#guard specSysCostOK djSys.body [("bands_declared", 0)] == false
#guard specSysCostOK djSys.body [("record_bits", 0)] == false

/-! ⚠ AND THE INVARIANTS REFUSE.  A schedule whose time runs backwards, and one that overlaps a
site, are REJECTED — without these, `startsMonotone` returning `true` unconditionally would pass
every check in §4. -/

private def badTime : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 100, .cycles⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .cycles⟩ } ]

private def badOverlap : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 3)], startAt := ⟨.lit 0, .cycles⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 3)], startAt := ⟨.lit 1, .cycles⟩ } ]

#guard startsMonotone 27 litEnv badTime == false
#guard serialFits 27 litEnv badOverlap == false
#guard siteExclusive 27 litEnv badOverlap == false

/-! ⚠ …AND `siteExclusive` IS NOT JUST `serialFits` IN DISGUISE: two overlapping windows on
DIFFERENT sites are exclusive-OK while still failing the serial check. -/
private def parallelOK : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 3)], startAt := ⟨.lit 0, .cycles⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 4)], startAt := ⟨.lit 1, .cycles⟩ } ]

#guard siteExclusive 27 litEnv parallelOK == true
#guard serialFits 27 litEnv parallelOK == false

/-! ⚠ AND MAGIC SUPPLY REFUSES.  30 draws in a 900-cycle span with one factory is six states of
supply — the check is not satisfied by arithmetic that always succeeds. -/
private def magicHungry : SysProg :=
  Parser.spine ((List.range 30).map (fun i =>
    (.op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit (i * 30), .cycles⟩ } : SysProg)))

#guard (costOf magicHungry).magic == 30
#guard magicSupplyOK 27 1 litEnv magicHungry == false
#guard magicSupplyOK 27 1000 litEnv magicHungry == true

/-! ## §8. ⚠ THE VACUITY, NAMED.

A listing writing NO `resource` line satisfies the obligation.  That is not a defect in the checker
— it is why `resourceKeysPresent` must be quoted beside it, and why §1 reports `12/12 keys checked`
rather than a bare tick. -/

#guard specSysCostOK djSys.body [] == true
#guard resourceKeysPresent [] == []
#guard (resourceKeysPresent [("ops", 190), ("magic", 0)]).length == 2

end FormalRV.QParamSpecSys.Pins
