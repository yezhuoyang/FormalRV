/-
  FormalRV.QParamSpecSys.Pins
  ───────────────────────────
  **THE SYSTEM-LEVEL OBLIGATION, RUN.**

  `QParamSys` holds a listing to its STRUCTURE (it parses, and re-prints character-for-character).
  `QParamSpecSys` holds it to its RESOURCE and its SYSTEM INVARIANTS: every key a `.sysprog` writes
  in `resource { … }` equals what the parse counts, and the schedule fits.

  ## ★★★ WHAT CHANGED, AND WHY EVERY NUMBER IN THIS FILE MOVED

  The corpus this file used to pin was a FLATTENED trace of a PPM program.  It is now the
  **compilation of a `.qec` exercise**, produced by `scripts/emit_sysprog_from_qec.py`, and three of
  the four vacuities recorded here are closed by that change rather than by anything in this file:

  | | before | now |
  |---|---|---|
  | opcodes exercised by the corpus | 2 of 10 | 8 of 10 |
  | `gate2q` on the largest listing | **0** | 17 376 |
  | loops in the corpus | **0** | 424 (`20_Grover`, resolved) |
  | record bands declared | **0** | 6 203 |
  | listings bindable as terms | 4 of 6 | **9 of 9 pinned** (`60_GE2021`/`70_Gidney2025` are neither bound nor pinned) |

  ⚠⚠ **`gate2q: 0` WAS THE TELL, AND IT IS WORTH KEEPING IN VIEW.**  Every listing in the old corpus
  reported it, on artifacts that claimed to be system-level — a genuine physical schedule is
  dominated by CNOTs.  §5d used to pin `fullyPhysical = false` on all of them as a FINDING; it now
  pins the physical/logical split as a measurement of a listing that really is lowered.

  ## ⚠⚠ WHAT IS STILL VACUOUS — READ THIS BEFORE QUOTING A GREEN RESULT

  * **`adaptive` IS GONE FROM THE CORPUS.**  The old listings marked 39/75/492/307 instructions
    adaptive because `Compile.schedStmt` marks `measureSel` on its own rail.  The `.qec` surface has
    no feed-forward construct that survives to this compiler, so `reactionOK` — the check that
    distinguishes GE2021's *reaction limited* from *distillation limited* — is back to checking
    NOTHING on real data.  §5b keeps the constructed control that shows it can refuse.
  * **`transit` AND `request_ancilla` ARE STILL CORPUS-UNTESTED.**  Two of the ten opcodes appear
    only in `RoundTrip.lean §1`'s hand-built programs.
  * ★ **THE SIX SYSTEM-PARAMETER COLUMNS ARE NOT** — see §1b–§1d'.  All six are exercised by real
    emitted text, three of them only by the two deliberately-parallel artifacts.
  * **`01_primer` PRICES AT ALL ZEROS**, because its `.qec` is a gadget LIBRARY with no `program`
    block.  ⚠ That is not a listing that does nothing — `gadgets: 17`, `nodes: 1174` — and
    `gadgetSpansOK` is the only thing that actually walks its bodies.

  ## ⚠⚠⚠ 2026-08-25 — **EVERY TIME IN THIS FILE IS NANOSECONDS NOW, AND FOUR PINS BECAME FINDINGS**

  The hold model stopped being `opHold d` (surface-code CYCLES, indexed by a code distance) and
  became `opHoldNs P` (atomic hardware latencies, read from the listing's own `machine { … }`
  block).  Every `3` that used to be the first argument here was a code distance being passed as a
  timing model; it is a `SysParams` now, and `d` has left this layer.  Four consequences are pinned
  BELOW AS DEFECTS rather than adjusted away, because each is a number that moved without any
  schedule changing:

  1. **`bandwidth` COLLAPSED TO `1`** (§1b).  `opSyndromeRate` divides bits by a NANOSECOND hold
     while the key is still `bandwidth_bits_us` and the supply is `syndromeBandwidth` — the one
     supply column that is now 1000× permissive.
  2. **`magicSupplyOK` STOPPED REFUSING** (§7).  `distillPeriod := 135` is in CYCLES and `makespan`
     is in ns, so a 1 ms schedule is credited 7 444 distillation slots.  `magicSupplyOKAt` at the
     machine's own `magic_state_latency_ns` still refuses, and both are pinned.
  3. **`gadgetSpanOK` DISCARDS THE SPAN'S UNIT** (§7).  It compares an ns makespan against
     `g.span.value.eval`, so `spans 6 µs` reads as `6`.  Harmless today only because every listing
     writes `ns`.
  4. **THE TWO EMITTERS DISAGREE BY 16×** (§4).  `10_DJ`'s `surfaceRound` costs 15 700 ns from
     atomic latencies; `90_PhysExtraction_d3` prices the same circuit at 252 000 ns because its
     Lean emitter still works in cycles.  That agreement WAS the only independent check this timing
     model had.

  ## ★ THE NUMBERS CROSS-VALIDATE, AND THAT IS WHAT MAKES THEM EVIDENCE

  Nothing below was transcribed from the emitter.  `#sys_resource` re-parses each file and compares
  every key against its own `resource` line, and that line was itself written by
  `scripts/FillSysResource.lean` from the parse — never from the emitter's private counters, which
  is the mistake `QParamSpecQEC` records its own emitter making ("was wrong on two keys").
-/
import FormalRV.QParamSpecSys.Check
import FormalRV.QParamSys.ExampleCorpus
import FormalRV.System.RecordBands

namespace FormalRV.QParamSpecSys.Pins

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSpecSys
open FormalRV.QParamSys.ExampleCorpus
open FormalRV.QEC.Parametric

-- ⚠⚠ THE STALENESS TRAP: editing a `.sysprog` changes nothing Lake tracks, so an importer REPLAYS
--    and a STALE olean answers — the build goes green about the PREVIOUS text.  After regenerating
--    the corpus, make a CONTENT change to this file before believing any result from it.
set_option maxRecDepth 1000000

/-! ## §1. ★★ THE OBLIGATION OVER THE WHOLE CORPUS.

⚠ ALL NINE.  `#sys_resource` streams: it parses, RESOLVES every call, counts, checks every declared
key against the count, checks that every gadget's declared span covers its body, runs the invariants,
and REFUSES on a mismatch.  This is the load-bearing check in this file. -/

#sys_resource "FormalRV/System/Exercises/01_primer.sysprog"
#sys_resource "FormalRV/System/Exercises/10_DJ.sysprog"
#sys_resource "FormalRV/System/Exercises/20_Grover.sysprog"
#sys_resource "FormalRV/System/Exercises/30_MeasAdder.sysprog"
#sys_resource "FormalRV/System/Exercises/ex_DJ.sysprog"
#sys_resource "FormalRV/System/Exercises/ex_MeasAdder.sysprog"
-- ⚠ THE ONE LISTING WHOSE PARAMETER POINT COMES FROM THE COMMAND, and the reason is that it has no
--   `.qec` source: it is emitted by `scripts/EmitPhysExtraction.lean` (in Lean) rather than by the
--   `.qec` compiler, so it carries no `params`/`witness` line.  ★ THE OVERRIDE EXISTS FOR EXACTLY
--   THIS CASE — and `#sys_resource` REFUSES it without one, which is the control that the clause is
--   load-bearing rather than decorative.
#sys_resource "FormalRV/System/Exercises/90_PhysExtraction_d3.sysprog" with R = 3
#sys_resource "FormalRV/System/Exercises/95_ParallelExtraction_d3.sysprog"
#sys_resource "FormalRV/System/Exercises/96_ParallelMagic_d3.sysprog"

/-! ## §1b. ★★★ THE SIX SYSTEM PARAMETERS — bandwidth, runtime, qubits, decoders, factories, routes.

These are the quantities a machine is SIZED BY, and they are all peaks over time rather than totals.
`specOf` computes them, the `spec { … }` block declares them, the `machine { … }` block states the
supply, and `#sys_resource` above refuses on any of the three ways that can go wrong: a declared
peak that disagrees with the computed one, a demand that exceeds the supply, and a shape claim
(`overlap`) that the schedule does not have.

⚠⚠⚠ **READ THIS BEFORE QUOTING A PEAK.**  On a SERIAL listing — `overlap: 0`, which is seven of the
nine — `peak_decoders`, `peak_factories` and `peak_routes` are maxima over ONE INSTRUCTION.  They are
true and they are about nothing.  Two artifacts exist to make them mean something and they are the
only two on which those three columns are evidence: `95_ParallelExtraction_d3` (§1d, decoders and
routes) and `96_ParallelMagic_d3` (§1d', factories). -/

/-! ### ★★★ THE TIMING PARAMETERS — A `SysParams`, NOT A CODE DISTANCE.

⚠⚠⚠ **EVERY FIGURE IN THIS FILE USED TO BE TAKEN AT `d = 3` — A CODE DISTANCE, PASSED AS THE TIMING
MODEL.**  `opHold d` priced a physical CNOT at three surface-code rounds where the machine's own
datasheet says 50 ns, a factor of sixty on every gate in the corpus.  The hold model is atomic
nanoseconds now (`opHoldNs`), read from a `SysParams`, and `d` has left this layer entirely.

★ `paramsOfMachine` IS TOTAL — a `Machine` record cannot under-declare, which is exactly what
`paramsOf` (reading a TEXT) must return `Option` for.  ⚠ It also removes the `f.header.d.getD 3`
that stood in `specAt`: that `getD` was the second of TWO different silent defaults this rail
shipped for one parameter (`getD 27` in the checker, `getD 3` here).  There is no default now
because there is no `Option` to default. -/
private def P3 : SysParams :=
  paramsOfMachine FormalRV.System.Machine.surface_d3

/-! ★★ **AND IT IS THE SAME PARAMETER POINT THE LISTINGS THEMSELVES DECLARE.**  `FillSysResource`
writes each `machine { … }` block as `renderMachine M`; `#sys_resource` reads it back with
`paramsOf`.  Pinning the round trip is what makes `P3` below a reading of the artifacts rather than
a second, rival timing model in Lean — the exact shape `System/Machine.lean` records 46 superseded
modules falling into. -/
#guard paramsOf (machineSupply FormalRV.System.Machine.surface_d3
                  ++ machineTunables FormalRV.System.Machine.surface_d3)
       == some P3

/-! ⚠ AND THE BANK IS THE SAME MACHINE FOR TIMING PURPOSES — it differs in `factoryCount` alone, so
one `SysParams` prices every listing in the corpus and `96_`'s figures are not at a second point. -/
#guard paramsOfMachine FormalRV.System.Machine.surface_d3_bank == P3

/-- ⚠ `Parser.SysFile`, QUALIFIED.  This file opens `FormalRV.QParamSys` but the structure lives in
`QParamSys.Parser`, so a bare `SysFile` elaborates to something with no fields and every projection
below fails with "field notation operates on types of the form `C ...`" — twenty-nine errors, none
of which name the actual cause. -/
private def specAt (f : Parser.SysFile) : SysSpec :=
  specOf P3 f.env (resolved f)

/-! ★ THE SERIAL CORPUS, MEASURED.

⚠⚠ **`peak_routes` IS STILL A `1` AND THAT IS STILL THE VACUITY — BUT `peak_decoders` IS NOT.**  It
read `1` on every serial listing until `idle_extract` existed, and the `6` below is not concurrency:
it is ONE instruction whose `wDecodeAt` weight is its own declared patch count.  A patch holding
data is extracted and decoded EVERY ROUND, so a listing's real decoder demand is its live-patch
population and not the explicit `decode_syndrome` count — which is why the figure moved without the
schedule changing.  ★ `overlap = 0` beside it is what says the `6` is a maximum over one
instruction; the parallel listing's `4` is a maximum over four. -/
#guard (specAt djSys).peakDecode == 6
#guard (specAt djSys).peakRoute == 1
#guard (specAt djSys).overlap == 0
#guard (specAt groverSys).overlap == 0
#guard (specAt measAddSys).overlap == 0

/-! ★★ **BUT `peak_qubits` IS NOT VACUOUS ON A SERIAL LISTING, AND THAT IS THE ONE GENUINE SURPRISE
IN THIS SECTION.**  A qubit's lifetime runs from the `alloc_ancilla` that resets it to the
`consumes` that retires it, and that spans MANY serially-scheduled instructions — so liveness is not
a window-overlap property and survives serialisation.  `20_Grover` holds 1 439 qubits live at `n=4`
while never touching more than 11 at once. -/
#guard (specAt djSys).peakQubits == 58
#guard (specAt groverSys).peakQubits == 1439
#guard (specAt measAddSys).peakQubits == 566
#guard (specAt groverSys).peakWidth == 11

/-! ⚠ AND THE TWO ARE DIFFERENT QUESTIONS — sizing a board by the instantaneous WIDTH would
under-count `20_Grover` by a factor of 130. -/
#guard (specAt groverSys).peakQubits > 100 * (specAt groverSys).peakWidth

/-! ⚠⚠⚠ **THE BANDWIDTH COLUMN HAS COLLAPSED TO `1`, AND IT IS A UNIT DEFECT, NOT A MEASUREMENT.**

It read `24` on `10_DJ` and `32` on `20_Grover` under the cycle model, where a decode held `d = 3`
cycles and `opSyndromeRate` computed `⌈72/3⌉`.  A decode now holds `decoder_latency_ns = 10 000`,
and `opSyndromeRate` divides the SAME bit count by that NANOSECOND hold — so every decode in the
corpus ingests fewer bits than nanoseconds it holds and the ceiling is `1`.

⚠ THE KEY IS STILL CALLED `bandwidth_bits_us` AND THE FIGURE IS NOW BITS PER **NANOSECOND**.
`opSyndromeRate`'s own docstring says *"This is BITS per µs"* and reconciles it against
`Machine.syndromeBandwidth` on the assumption `1 cycle = 1 µs` — an assumption `opHoldNs` deleted.
The demand is therefore compared against `syndromeBandwidth: 1024` after being divided by 1000, so
the supply check on this one column is three orders of magnitude permissive.

★ PINNED AS THE MEASUREMENT IT IS rather than adjusted to look like the old one: `1` is what the
walk computes, and the note beside it is what says the number is not yet worth quoting. -/
/-! ✅ **8 bits/µs, NOT `1`.**  This was pinned at `1` and the `1` WAS THE DEFECT: `opSyndromeRate`
divided bits by a NANOSECOND hold under a key named `bandwidth_bits_us`, against a supply in
bits/µs — the column collapsed to 1 on every listing and the link was ~1000× under-sized. -/
#guard (specAt djSys).bandwidth == 8
#guard (specAt groverSys).bandwidth == 10

/-! ★ RUNTIME IS A TIME, WITH ITS UNIT — not a bare `Nat` of cycles.
⚠⚠ `.ns`, NOT `.us`.  `makespan` folds `opHoldNs`, so the value was ALWAYS nanoseconds and the
stamp said microseconds; every downstream `Time.toNs` of it was 1000× too large.  The unit is the
claim, and this is the pin that holds it. -/
#guard makespanTime P3 djSys.env (resolved djSys) == ⟨.lit 6766975, .ns⟩
#guard (makespanTime P3 djSys.env (resolved djSys)).unit == TimeUnit.ns

/-! ## §1c. ★★★ THE DEMAND/SUPPLY OBLIGATION, AND ITS BOUNDARY.

⚠⚠ **THE SUPPLY IS A `Machine` RECORD, NOT NUMBERS IN A TEXT FILE.**  If the `machine { … }` block
were derived from the listing, `demand ≤ supply` would be an equality by construction and would
refuse nothing.  `Machine.surface_d3` is fixed independently and the listings are held to it. -/

/-! ⚠⚠ **SIX ENTRIES, NOT FIVE.**  `max_parallel_gates` was declared in the LISTINGS' `resource`
block, where `overSupply` never looked it up — so the control-plane column was declared, printed,
and compared against nothing.  It is a machine SUPPLY and it belongs in `machineSupply`; pinning the
exact list is what makes a sixth key that goes missing again a build error. -/
#guard machineSupply FormalRV.System.Machine.surface_d3
         == [("qubits", 4096), ("decoders", 8), ("factories", 1),
             ("bandwidth", 1024), ("routes", 4), ("max_parallel_gates", 4)]

/-! ★ EVERY LISTING FITS. -/
#guard machineFits P3 groverSys.env (resolved groverSys)
         (machineSupply FormalRV.System.Machine.surface_d3)

/-! ⚠⚠⚠ **AND THE BOUNDARY, ON REAL CORPUS DATA.**  `20_Grover` holds 1 439 qubits live: it fits a
board of 1 439 and does NOT fit one of 1 438.  Without this, "passes" and "cannot fail" look
identical — which is the failure `reactionOK` was caught in until its own boundary was found.
⚠ IT WAS 1 297 BEFORE the corpus gained `idle_extract`; the instruction names a patch and the
liveness walk counts it. -/
#guard machineFits P3 groverSys.env (resolved groverSys) [("qubits", 1439)] == true
#guard machineFits P3 groverSys.env (resolved groverSys) [("qubits", 1438)] == false
#guard overSupply P3 groverSys.env (resolved groverSys) [("qubits", 1438)]
         == [("qubits", 1438, 1439)]

/-! ★ AND `bandwidth` REFUSES TOO — a supply column with no control is a column nobody has seen
bite.  ⚠ The boundary is at `1` rather than at `31/32` because the column collapsed; see §1b.
★ `max_parallel_gates`, the sixth key, gets its own boundary in §5b'' on `95_`, which is the only
listing that drives more than one gate at a time. -/
#guard machineFits P3 groverSys.env (resolved groverSys) [("bandwidth", 0)] == false
/-! ★ AND A SUPPLY OF 1 NO LONGER FITS — it did while the demand was mis-computed as 1, which is
what a 1000×-permissive column looks like from the outside: everything passes. -/
#guard machineFits P3 groverSys.env (resolved groverSys) [("bandwidth", 1)] == false

/-! ⚠⚠⚠ **A `runtime_us` CONTROL STOOD HERE AND IT WAS ASSERTING A REFUSAL THAT NO LONGER EXISTS.**

    #guard machineFits 3 groverSys.env (resolved groverSys) [("runtime_us", 1206887)] == false
    #guard machineFits 3 groverSys.env (resolved groverSys) [("runtime_us", 1206888)] == true

`overSupply` looks up ONLY the keys `supplyPairs` names, and `supplyPairs` has never named
`runtime_us` — `machineSupply`'s own docstring says why: *"a machine does not impose a deadline, a
MISSION does"*.  So `[("runtime_us", n)]` is an UNRECOGNISED key for every `n`, both lines are
`true`, and the `== false` on the first was a pin on a control that had already been deleted from
under it.  ★ DELETED rather than repaired to something that passes: a deadline check needs a
`supplyPairs` row before it can have a boundary, and inventing one here would put the mission back
into the machine. -/

/-! ⚠ AND AN ABSENT `machine` BLOCK PASSES VACUOUSLY — the same absent-declaration vacuity
`resourceKeysPresent` names, and `machineKeysPresent` is its companion. -/
#guard machineFits P3 groverSys.env (resolved groverSys) [] == true
#guard machineKeysPresent [] == []
#guard (machineKeysPresent (machineSupply FormalRV.System.Machine.surface_d3)).length == 6
/-! ⚠⚠ AND AN UNRECOGNISED SUPPLY KEY IS SILENTLY IGNORED — which is what the deleted `runtime_us`
control was actually observing.  Pinned in its place, as the LIMIT it is: a `machine { … }` block
may name a bound this checker does not know, and nothing says so. -/
#guard machineKeysPresent [("runtime_us", 1)] == []
#guard machineFits P3 groverSys.env (resolved groverSys) [("runtime_us", 0)] == true

/-! ## §1d. ★★★ THE PARALLEL LISTING — where three of the six columns stop being vacuous.

⚠ `95_ParallelExtraction_d3` schedules four disjoint patches at the SAME start time.  It violates
`serialFits` and `startsMonotone` DELIBERATELY — both are shape claims, not soundness requirements,
and `serialFits`' own docstring says a genuinely parallel listing should violate them. -/

#guard (specAt parSys).overlap == 212
#guard (specAt parSys).peakDecode == 4
#guard (specAt parSys).peakRoute == 4
#guard (specAt parSys).peakWidth == 20

/-! ★★ THE BANDWIDTH IS THE SUM OVER CONCURRENT DECODES, and that much is still hand-checkable:
four decodes, each ingesting 8 bits in a 10 000 ns window, `4 × ⌈8/10000⌉ = 4`.  On a serial listing
the same four decodes would peak at 1.
⚠ IT READ `12` UNDER THE CYCLE MODEL (`4 × ⌈8/3⌉`).  The SUM is the property being pinned; the
per-decode rate is the collapsed figure §1b names as a unit defect. -/
#guard (specAt parSys).bandwidth == 4
#guard (specAt parSys).bandwidth == 4 * 1

/-! ⚠⚠ AND IT IS *NOT* SERIAL — pinned, because a "parallel" listing that turned out to be serial
would make every number above vacuous again while looking exactly the same. -/
#guard serialFits P3 parSys.env (resolved parSys) == false
#guard startsMonotone P3 parSys.env (resolved parSys) == false

/-! ★★★ **BUT `siteExclusive` STILL HOLDS, AND THAT IS THE SOUNDNESS PROPERTY.**  Two operations may
not hold one qubit at once at ANY schedule shape.  On a serial listing it is implied by `serialFits`
and therefore never independently exercised; here it is the only thing standing between this
schedule and a physically impossible one. -/
#guard siteExclusive P3 parSys.env (resolved parSys) == true

/-! ⚠ AND IT REFUSES when the patches are NOT disjoint — the control that it is checking the sites
and not merely counting them. -/
/-! ⚠⚠ **THE TWO STARTS ARE `ns` AND 500 APART, AND THAT IS FORCED BY THE HOLD MODEL, NOT COSMETIC.**
They were `0 µs` and `1 µs`, which under `opHold d` (a route held `d + 3n` CYCLES) overlapped.  A
route now holds `route_latency_ns = 1000 ns`, so `0 µs` and `1 µs` are the half-open windows
`[0,1000)` and `[1000,2000)` — they TOUCH and the control would have been asserting a clash between
two operations that never coexist. -/
private def clash : SysProg :=
  Parser.spine [
    .op { kind := .route, qubits := [Site.ancAt (.lit 0), Site.dataAt (.lit 1)],
          startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .route, qubits := [Site.ancAt (.lit 0), Site.dataAt (.lit 2)],
          startAt := ⟨.lit 500, .ns⟩ } ]
#guard siteExclusive P3 litEnv clash == false
#guard peakOf wRoute (windows P3 litEnv clash) == 2

/-! ## §1d'. ★★★ `peak_factories` — THE LAST COLUMN, AND THE ONLY ONE NEEDING ITS OWN MACHINE.

⚠⚠ IT WAS VACUOUS ON THE WHOLE CORPUS.  The serial listings peak at ONE draw and
`95_ParallelExtraction_d3` draws none — and no schedule on a ONE-FACTORY device can ever peak above
one, so the column could not be exercised by scheduling alone.  `96_ParallelMagic_d3` targets
`Machine.surface_d3_bank` and draws four at once.

★ `surface_d3` WAS NOT WIDENED TO ACCOMMODATE IT.  A preset relaxed until a test passes is a preset
that has stopped refusing anything; the bank is a SECOND machine, differing in exactly one field. -/
#guard (specAt magSys).peakMagic == 4
#guard (specAt magSys).peakDecode == 4
#guard (specAt magSys).overlap == 9
#guard (specAt parSys).peakMagic == 0
#guard (specAt groverSys).peakMagic == 1

/-! ⚠⚠ AND IT FITS THE BANK BUT NOT THE PLAIN DEVICE — which is the whole reason there are two. -/
#guard machineFits P3 magSys.env (resolved magSys)
         (machineSupply FormalRV.System.Machine.surface_d3_bank) == true
#guard machineFits P3 magSys.env (resolved magSys)
         (machineSupply FormalRV.System.Machine.surface_d3) == false
#guard overSupply P3 magSys.env (resolved magSys)
         (machineSupply FormalRV.System.Machine.surface_d3) == [("factories", 1, 4)]

/-! ★ THE TWO PRESETS DIFFER IN EXACTLY ONE FIELD — so "it fits the bank" is a claim about the
factory count and nothing else. -/
#guard FormalRV.System.Machine.surface_d3_bank.factoryCount == 4
#guard FormalRV.System.Machine.surface_d3.factoryCount == 1
#guard FormalRV.System.Machine.surface_d3_bank.maxPatches
         == FormalRV.System.Machine.surface_d3.maxPatches

private def twoFactories : SysProg :=
  Parser.spine [
    .op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .us⟩ },
    .op { kind := .requestMagic 1, qubits := [Site.patchAt (.lit 1)], startAt := ⟨.lit 1, .us⟩ } ]
#guard peakOf wMagic (windows P3 litEnv twoFactories) == 2
#guard machineFits P3 litEnv twoFactories [("factories", 2)] == true
#guard machineFits P3 litEnv twoFactories [("factories", 1)] == false

/-! ## §1e. ★★ THE COMPOSITION LAW — why a gadget's peak is provable once.

⚠ A PEAK IS A MAXIMUM, NOT A SUM, and that is the whole reason these columns need a different
composition rule from `resource`.  Two fragments that do not overlap in time peak at the MAX of
their peaks; two that do overlap peak at no more than the SUM.  The second is what makes a gadget's
peak reusable at every call site without re-walking its body. -/

private def frag (t : Nat) : SysProg :=
  .op { kind := .decodeSyndrome (.lit 3), qubits := [Site.ancAt (.lit t)],
        startAt := ⟨.lit t, .us⟩ }

/-! ⚠⚠ **THE FRAGMENT SEPARATIONS MOVED FROM `3` TO `10`, AND THE REASON IS THE HOLD MODEL.**  A
decode used to hold `d = 3` cycles; it now holds `decoder_latency_ns = 10 000 ns = 10 µs`.  `frag 0`
and `frag 3` therefore OVERLAP under the atomic model, and the boundary control — which is about the
half-open interval and nothing else — has to be restated at the hold the model actually charges.
★ The three claims are unchanged; only the separation that realises each of them is. -/

/-! ★ DISJOINT IN TIME ⇒ THE MAX.  `frag 0` holds `[0,10) µs` and `frag 20` holds `[20,30) µs`. -/
#guard peakOf wDecode (windows P3 litEnv (Parser.spine [frag 0, frag 20])) == 1

/-! ★ OVERLAPPING ⇒ THE SUM, and never more.  `frag 0` and `frag 1` both hold at `t = 1 µs`. -/
#guard peakOf wDecode (windows P3 litEnv (Parser.spine [frag 0, frag 1])) == 2

/-! ⚠⚠ **AND THE HALF-OPEN BOUNDARY IS EXACT.**  `frag 0` holds `[0, 10) µs` and `frag 10` holds
`[10, 20) µs` — they touch and do NOT overlap.  Ordering starts before ends in the sweep would
report `2` here, which is to say it would make every back-to-back pair in every SERIAL listing look
parallel. -/
#guard peakOf wDecode (windows P3 litEnv (Parser.spine [frag 0, frag 10])) == 1
#guard overlapWitness (windows P3 litEnv (Parser.spine [frag 0, frag 10])) == 0
#guard overlapWitness (windows P3 litEnv (Parser.spine [frag 0, frag 9])) == 2

/-! ★ AND AN EMPTY SCHEDULE PEAKS AT ZERO — the base case a `foldl` seeded from the first element
would get wrong. -/
#guard peakOf wDecode [] == 0
#guard overlapWitness [] == 0

/-! ## §2. ⚠⚠⚠ THE COST IS ONLY MEANINGFUL ON THE **RESOLVED** PROGRAM — exhibited, not asserted.

This is the sharpest vacuity this layer has, and it is new with gadgets.  `opsOf` yields NOTHING for
a `.call`, so every column in `Spec.lean` is blind to work that sits inside a gadget.  A listing
whose program body is a single call therefore prices at almost nothing — and satisfies every
invariant by having nothing to check.

★ `resolve` is the cost identity and `hasCall` is the predicate that says which object you hold. -/

/-- The resolved program of each listing — what every figure below is taken on. -/
private def djR      : SysProg := resolved djSys
private def groverR  : SysProg := resolved groverSys
private def measR    : SysProg := resolved measAddSys
private def exDjR    : SysProg := resolved exDjSys
private def primerR  : SysProg := resolved primerSys

/-! ⚠⚠ **THE GAP, IN ONE PAIR OF NUMBERS.**  `30_MeasAdder`'s program body is an `idle_extract` and
ONE call.  Priced unresolved it costs **1** — `opsOf` yields no instruction for a `.call`, so the
whole computation contributes nothing and only the background line is counted.  Priced resolved it
costs 23 432.  A resource line taken on the unresolved body would have declared a program that does
nothing but protect its qubits, and every invariant over it would have been true.
⚠ IT READ `0` BEFORE the corpus gained `idle_extract`; the pair is now `1` against `23 432`, which
is the same three-and-a-half orders of magnitude and one instruction less rhetorical. -/
#guard (costOf measAddSys.body).ops == 1
#guard (costOf measR).ops == 23432
#guard measAddSys.body.hasCall == true
#guard measR.hasCall == false

/-! ★ AND `resolve` IS TOTAL ON THIS CORPUS — every call resolved, on every listing. -/
#guard djR.hasCall == false
#guard groverR.hasCall == false
#guard exDjR.hasCall == false
#guard primerR.hasCall == false

/-! ## §3. The counted cost, pinned.

⚠ `#guard`, not `rfl`: these walk long lists and the kernel need not reduce them.
⚠⚠ MEASURED, THEN WRITTEN DOWN — never guessed and never inherited from the emitter. -/

#guard (costOf djR).ops == 2050
#guard (costOf groverR).ops == 38880
#guard (costOf measR).ops == 23432
#guard (costOf primerR).ops == 0

/-! ★★★ **THE LOWERING IS REAL, AND THIS IS THE LINE THAT SAYS SO.**  `gate2q` was `0` on every
listing the old corpus shipped — the give-away that lattice surgery and syndrome extraction had NOT
been lowered.  A weight-`w` check emits `w` CNOTs, so a d=3 patch's eight checks emit 24 per round. -/
#guard (costOf djR).gate2q == 912
#guard (costOf groverR).gate2q == 17376
#guard (costOf measR).gate2q == 10464

/-! ★ AND THE HADAMARDS ARE THE X-CHECKS' `|+⟩` PREPARATIONS — exactly ONE PER X-CHECK, so
`gate1q` is a sixth of `gate2q` on this code: 4 X-checks of total weight 12, out of 24. -/
#guard (costOf djR).gate1q == 152
#guard (costOf djR).gate2q == 6 * (costOf djR).gate1q
#guard (costOf groverR).gate2q == 6 * (costOf groverR).gate1q

/-! ★★ THE SYSTEM CALLS THE `.qec` LAYER COULD ONLY DECLARE ARE NOW SCHEDULED.  Every ancilla is
reset by an `alloc_ancilla` naming it, and no two-qubit gate acts on qubits no `route` has brought
together. -/
#guard (costOf djR).allocs == 328
#guard (costOf djR).routes == 316
#guard (costOf djR).frameUpds == 12
#guard (costOf groverR).allocs == 6146
#guard (costOf groverR).routes == 5997

/-! ⚠ `syscalls` IS NOT `ops`, and the gap is the point: `opSyscalls` counts DRAWS FROM A SUPPLY, so
a `route` and an `alloc_ancilla` count ZERO — their cost is a LATENCY, charged by `opHold`. -/
#guard (costOf djR).syscalls == 26
#guard (costOf djR).syscalls != (costOf djR).ops
#guard (costOf groverR).syscalls == 468
#guard (costOf groverR).syscalls == (costOf groverR).decodes + (costOf groverR).magic

/-! ## §4. Timing — ATOMIC NANOSECONDS from the machine block, not surface-code cycles.

⚠ AT THE FILE'S OWN WITNESS POINT, and at the machine's own latencies.  A verdict computed at a
different parameter point than the one a listing was compiled at is the defect `system-layer` errata
already found once (a d=27 schedule priced as d=51). -/

#guard makespan P3 djSys.env djR == 6766975
#guard makespan P3 groverSys.env groverR == 99090900
#guard makespan P3 measAddSys.env measR == 26643075

/-! ## ⚠⚠⚠ **THE TWO EMITTERS NO LONGER AGREE ON WHAT ONE EXTRACTION ROUND COSTS, AND THAT WAS THE
ONLY INDEPENDENT CHECK THIS TIMING MODEL HAD.**

Both listings describe the SAME circuit — eight checks of the `[[9,1,3]]` rotated patch, serially —
and they now price it 16× apart:

| | one round | model |
|---|---|---|
| `10_DJ.sysprog`, `surfaceRound` (emitted by `emit_sysprog_from_qec.py`) | **15 700 ns** | atomic: `alloc 250, H 25, route 1000, CNOT 50, measure 550` |
| `90_PhysExtraction_d3.sysprog` (emitted by `scripts/EmitPhysExtraction.lean`) | **252 000 ns** | 252 surface-code CYCLES × 1000 ns |

★ THE `.qec` COMPILER MIGRATED TO THE ATOMIC MODEL AND THE LEAN EMITTER DID NOT.  `90_`'s figures
were converted by MULTIPLYING the old cycle counts by 1000, which preserves their internal
consistency — `gadgetSpansOK` and `serialFits` still pass on it, with slack — and destroys the
cross-emitter agreement.  The same is true of `95_` and `96_`, which were hand-written at cycle
granularity and scaled the same way.

⚠ SO THE AGREEMENT IS PINNED AS A **DISAGREEMENT**, both figures written out, rather than deleted.
`scripts/EmitPhysExtraction.lean` still writes `# schedule d=3 react=10` and the pre-migration
`# holds` table, so REGENERATING `90_` would undo its migration entirely — the emitter is the thing
to fix, and this is the pin that will fail when someone does. -/
#guard (physSys.body.periodOf).map (fun t => t.value.eval (fun _ => 0)) == some 252000
#guard (djSys.gadgets.find? (fun g => g.name == "surfaceRound")).map
         (fun g => g.span.value.eval (fun _ => 0)) == some 15700

/-! ★★★ **EVERY GADGET'S DECLARED SPAN COVERS ITS BODY** — the one number in a `.sysprog` that a
human supplies and nothing else derives.  An under-declared span mis-prices every call site, and
neither the caller (which cannot see the body) nor the body (which cannot see the caller) can catch
it. -/
#guard gadgetSpansOK P3 djSys.env djSys.gadgets
#guard gadgetSpansOK P3 groverSys.env groverSys.gadgets
#guard gadgetSpansOK P3 measAddSys.env measAddSys.gadgets
#guard gadgetSpansOK P3 primerSys.env primerSys.gadgets
#guard badSpans P3 djSys.env djSys.gadgets == []

/-! ## §5. The invariants hold — on the RESOLVED program. -/

#guard startsMonotone P3 djSys.env djR
#guard serialFits P3 djSys.env djR
#guard siteExclusive P3 djSys.env djR
#guard magicSupplyOK P3 1 djSys.env djR
-- ⚠ NO `react` ARGUMENT ANY MORE.  The reaction budget IS `P.decoderLatencyNs`, read from the
--   machine block, so a listing can no longer be checked against a budget its own machine denies.
#guard reactionOK P3 djSys.env djR

#guard startsMonotone P3 measAddSys.env measR
#guard serialFits P3 measAddSys.env measR
#guard magicSupplyOK P3 1 measAddSys.env measR

/-! ## §5b. ⚠⚠⚠ WHAT THOSE GREENS ARE WORTH — the vacuity table.

Every invariant is returned beside the number of instructions that could have violated it.  A `true`
whose witness is `0` is a claim about nothing. -/

/-! ⚠⚠ `adaptiveOps = 0` ON EVERY LISTING, so `reactionOK` above checked NOTHING.  The old corpus
carried 39/75/492/307 because `Compile.schedStmt` marks `measureSel`; the `.qec` surface has no
feed-forward construct reaching this compiler, so the check that distinguishes reaction-limited from
distillation-limited is vacuous again.  Stated rather than left to be inferred from a green tick. -/
#guard countAdaptive djR == 0
#guard countAdaptive groverR == 0
#guard countAdaptive measR == 0

/-! ★ AND `reactionOK` IS STILL SEEN TO REFUSE — on a constructed listing, since the corpus affords
no boundary.  Without this, `reactionOK` returning `true` unconditionally would be indistinguishable
from what §5 reports. -/
private def tightAdaptive : SysProg :=
  Parser.spine [
    .op { kind := .decodeSyndrome (.lit 3), qubits := [Site.patchAt (.lit 0)],
          startAt := ⟨.lit 0, .us⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 3, .us⟩,
          adaptive := true } ]

/-! ⚠⚠ **THE BUDGET IS NO LONGER AN ARGUMENT — IT IS `P.decoderLatencyNs`, AND SO IS THE DECODE'S
OWN HOLD.**  Moving one number moves both, and that is what makes the boundary below narrow rather
than a matter of dialling a free parameter: at a latency of `L` the decode occupies `[0, L)` and the
adaptive instruction at `3000 ns` is constrained only while `L ≤ 3000`; inside that band it is
afforded exactly when `L + L ≤ 3000`.  ★ So the two figures below are a REAL boundary and not two
points of a monotone family — at `L = 10000` (the machine's own) the check goes vacuously true again
because the decode has not even finished, which is why `P3` itself cannot exhibit the refusal. -/
private def reactLoose : SysParams := { P3 with decoderLatencyNs := 1000 }
private def reactTight : SysParams := { P3 with decoderLatencyNs := 2000 }

#guard countAdaptive tightAdaptive == 1
#guard reactionOK reactLoose litEnv tightAdaptive == true   -- 1000 + 1000 ≤ 3000 — afforded
#guard reactionOK reactTight litEnv tightAdaptive == false  -- 2000 + 2000 > 3000 — REFUSED
/-! ⚠ AND AT THE MACHINE'S OWN 10 µs REACTION IT IS TRUE **BY VACUITY** — the decode ends at
10 000 ns, after the adaptive instruction starts, so no decode is in scope to constrain it.  Pinned
so a green `reactionOK` at `P3` is not read as the boundary above. -/
#guard reactionOK P3 litEnv tightAdaptive == true

/-! ★★ `magicSupplyOK` CHECKS SOMETHING ON GROVER AND MEASADDER — 56 and 21 real draws. -/
#guard (costOf groverR).magic == 56
#guard (costOf measR).magic == 21
#guard (costOf djR).magic == 0        -- ⚠ so `magicSupplyOK` on DJ is vacuous, as it always was

/-! ## §5b'. ★★★ **EVERY LIVE LOGICAL QUBIT IS UNDER IDLE EXTRACTION** — and the control that says
the obligation can fail.

⚠⚠ A LOGICAL QUBIT IS NOT PROTECTED BY BEING ALLOCATED; IT IS PROTECTED BY BEING MEASURED.  A patch
holding data between operations is extracted and decoded every round, and until `idle_extract`
existed the corpus's decoder demand was under-reported by the whole live-patch population —
`20_Grover` claimed `peak_decoders: 1` while holding patches live throughout.

★ THE NEGATIVE CONTROL IS BUILT FROM THE ARTIFACT ITSELF.  `idleExtractOK` passes on all nine
shipped listings, which is exactly the shape of a check that cannot fail; `dropIdle` deletes the
listing's own idle extraction and the SAME predicate then refuses it.  A hand-built counterexample
would have been a claim about a fiction. -/
#guard idleExtractOK djSys.env djR == true
#guard idleExtractOK djSys.env (dropIdle djR) == false
#guard idleExtractOK groverSys.env groverR == true
#guard idleExtractOK groverSys.env (dropIdle groverR) == false

/-! ⚠ THE COMPANIONS.  `idleExtractOK` is REFUSAL-SATISFIABLE on a listing that names no patch, so
`patchesNamed` must be quoted beside it — and `dropIdle` leaves the patches named and the cover at
zero, which is what makes the refusal above about coverage rather than about an empty program. -/
#guard patchesNamed djSys.env djR > 0
#guard idleCover djSys.env djR > 0
#guard idleCover djSys.env (dropIdle djR) == 0
/-! ★★ **AND `dropIdle` TAKES NOTHING BUT THE COVER** — the SAME patches are still named after it,
so the refusal above is about COVERAGE and not about the control having emptied the program.  ⚠ That
is a real property of `dropIdle` and not an assumption: it replaces the `idle_extract` with `.skip`
and leaves every other instruction, and the listing's patches are named by its computation. -/
#guard patchesNamed djSys.env (dropIdle djR) == patchesNamed djSys.env djR
#guard uncoveredPatches djSys.env (dropIdle djR) == patchesNamed djSys.env djR
#guard uncoveredPatches djSys.env djR == 0

/-! ⚠⚠ **AND IT IS VACUOUS ON A PURELY PHYSICAL LISTING** — `90_PhysExtraction_d3` names `d[..]` and
`a[..]` and not one `q[..]`, so there is nothing to protect and the check passes by having nothing to
check.  Stated, because "passes" and "cannot fail" are the same tick otherwise. -/
#guard patchesNamed litEnv physSys.body == 0
#guard idleExtractOK litEnv physSys.body == true
#guard idleExtractOK litEnv (dropIdle physSys.body) == true   -- ⚠ still true: nothing was covered

/-! ## §5b''. ★★★ `peak_gates` — THE CONTROL-PLANE COLUMN, AND ITS SUPPLY.

⚠⚠ IT WAS DECLARED IN THE **`resource`** BLOCK, WHERE `overSupply` NEVER LOOKED IT UP.  A device
with four thousand patches may still drive only `k` gates in one instant, and until this column
became a `machineSupply` key a schedule firing every CNOT it owns at once passed every check. -/
#guard (specAt djSys).peakGates == 1
#guard (specAt groverSys).peakGates == 1
#guard (specAt parSys).peakGates == 4
#guard (specAt magSys).peakGates == 0

/-! ★★ AND IT SITS EXACTLY ON `surface_d3`'s CEILING, so the boundary is on real emitted text and not
on a constructed one: `95_ParallelExtraction_d3` fires four CNOTs at one instant against
`max_parallel_gates: 4`, and a supply of three refuses it. -/
#guard FormalRV.System.Machine.surface_d3.maxParallelGates == 4
#guard machineFits P3 parSys.env (resolved parSys) [("max_parallel_gates", 4)] == true
#guard machineFits P3 parSys.env (resolved parSys) [("max_parallel_gates", 3)] == false
#guard overSupply P3 parSys.env (resolved parSys) [("max_parallel_gates", 3)]
         == [("max_parallel_gates", 3, 4)]

/-! ## §5c. ★★ DECODE VOLUME IS STATED, NOT RECONSTRUCTED.

`SysOp.writes`/`reads` exist because a decoder's input size recomputed from `rounds × patches ×
checks_per_round` reports the MODEL's number whatever the program does — measurably so: the VM's
syndrome figure was *invariant to an 8× swing in decode volume*.  Every check now writes its own
parity bit and every decode names the band it ingests. -/

#guard (volumeOf djSys.env djR).declaring == 329
#guard (volumeOf djSys.env djR).readBits == 912
#guard (volumeOf djSys.env djR).writeBits == 304
#guard (volumeOf groverSys.env groverR).declaring == 6203
#guard (volumeOf groverSys.env groverR).readBits == 17376

/-! ★★ **THE BITS READ ARE THE CNOTs EMITTED**, and that is not a coincidence — it is the identity
that makes the volume figure evidence.  One CNOT per check per qubit in its support; one syndrome
bit per check per round.  The two are counted by DIFFERENT walks (`costOf` over opcodes,
`volumeOf` over declared bands) and they agree. -/
#guard (volumeOf djSys.env djR).readBits == (costOf djR).gate2q
#guard (volumeOf groverSys.env groverR).readBits == (costOf groverR).gate2q

/-! ⚠ AND WHAT IS WRITTEN IS NOT WHAT IS READ, unlike the old corpus.  A round writes 8 bits per
patch and a decode ingests all the rounds at once, so `readBits` is a multiple of `writeBits`. -/
#guard (volumeOf djSys.env djR).readBits == 3 * (volumeOf djSys.env djR).writeBits

/-! ⚠ THE COMPANION IS STILL MANDATORY.  `decode_bits: 0` is also what a listing declaring nothing
looks like, and the two are indistinguishable without the band count beside it. -/
#guard (volumeOf litEnv (Parser.spine
  [.op { kind := .decodeSyndrome (.lit 3), qubits := [], startAt := ⟨.lit 0, .us⟩ }])).readBits == 0
#guard (volumeOf litEnv (Parser.spine
  [.op { kind := .decodeSyndrome (.lit 3), qubits := [], startAt := ⟨.lit 0, .us⟩ }])).declaring == 0

/-! ## §5d. ★★★ THE LOOP CONSTRUCTOR IS ALIVE — the last of the four vacuities.

`forRange` — and `Schedule.body_fits_no_cross_trip_conflict`, the obligation its period carries — was
reached by NOTHING in the old corpus.  The listings were fully unrolled, which is exactly the failure
`SysProg.pretty` exists to prevent. -/

#guard countLoops djR == 30
#guard countLoops groverR == 424
#guard countLoops measR == 262
#guard Parser.countLoopsOf djSys.body == 3      -- ⚠ three in the TEXT; thirty after resolution

/-! ⚠⚠ THE LOOP ARM WAS DEAD CODE THAT COMPUTED A NUMBER, AND IT WAS WRONG.  `windows` took each
op's `startAt` as its absolute time, which inside a loop is the time RELATIVE TO A TRIP, so
`makespan` under-reported a looping schedule BY ITS TRIP COUNT.  Kept as a constructed control
because the corpus's loops are now real but their trip counts are parametric. -/

/-- A 4-trip loop, period 54: one merge and its decode per trip. -/
private def looped4 : SysProg :=
  .forRange "i" (.lit 0) (.lit 4) ⟨.lit 54, .us⟩ (Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.var "i")], startAt := ⟨.lit 0, .us⟩ },
    .op { kind := .decodeSyndrome (.lit 3), qubits := [Site.patchAt (.var "i")],
          startAt := ⟨.lit 27, .us⟩ } ])

/-! ★★ THE MAKESPAN IS THE WHOLE LOOP, NOT ONE TRIP: three trips of stride 54 µs, plus the last
trip's own extent (`27 µs + decoder_latency_ns = 37 000 ns`, since the decode outlasts the measure).
⚠ It read one trip's extent alone before this was fixed, with the trip offset dropped.
⚠⚠ AND THE ARITHMETIC IS IN **NANOSECONDS** NOW — `Time.toNs` converts the `µs`-written period and
starts, where `windows` used to read their numerals and discard the unit.  The same three numbers
under the old reading gave `3*54 + 30 = 192`, which was a µs figure wearing an ns label. -/
#guard makespan P3 litEnv looped4 == 199000
#guard makespan P3 litEnv looped4 == 3 * 54000 + 37000

/-! ⚠ `costOf` COUNTS THE BODY ONCE — a resource figure over a looping listing is PER TRIP.  That is
deliberate (the trip count is an `IdxExpr` and need not be a literal), and it is pinned so the
number is never read as a whole-program total. -/
#guard (costOf looped4).ops == 2
#guard countLoops looped4 == 1

/-! ★ A ZERO-TRIP LOOP OCCUPIES NO TIME — the `n = 0` arm, which a `(n-1)` written without the guard
would wrap around on `Nat`.  ★★ AND IT IS REACHED BY REAL TEXT NOW: an `if` compiles to a loop whose
trip count is an Iverson bracket, so a false guard IS a zero-trip loop. -/
#guard makespan P3 litEnv
  (.forRange "i" (.lit 0) (.lit 0) ⟨.lit 54, .us⟩
    (.op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .us⟩ })) == 0

/-! ⚠⚠ WHAT THE LOOP ARM DOES **NOT** CHECK.  `windows` visits ONE representative trip, so
`serialFits`/`siteExclusive` say nothing about conflicts BETWEEN trips — that is
`Schedule.body_fits_no_cross_trip_conflict`.  Enumerating every trip is not available: `hi` is an
`IdxExpr` and need not be a literal.  Pinned as a LIMIT, so a green result is not read as more. -/
#guard serialFits P3 litEnv looped4 == true
#guard (windows P3 litEnv looped4).length == 2   -- ⚠ TWO windows for a FOUR-trip loop

/-! ## §5e. ★★★ WHICH LEVEL THESE LISTINGS ARE ACTUALLY AT — PINNED, NOT ASSERTED.

⚠⚠ THE OLD CORPUS WAS **LOGICAL** AND PRESENTED AS SYSTEM-LEVEL: `physicalOps = 0` on every one.
These are lowered, and the census says so in numbers rather than in prose. -/

#guard logicalOps djR == 25 ∧ physicalOps djR == 2025
#guard logicalOps groverR == 411 ∧ physicalOps groverR == 38469
#guard logicalOps measR == 253 ∧ physicalOps measR == 23179

/-! ★ THE COLUMNS SUM TO `ops` — no instruction names no site at all.  ⚠ The old corpus had SIX that
did, from `PPMStmt.record` statements whose `stmtQubits` is empty. -/
#guard logicalOps djR + physicalOps djR + siteless djR == (costOf djR).ops
#guard siteless djR == 0
#guard siteless groverR == 0

/-! ⚠⚠ AND THEY ARE **MIXED**, NOT `fullyPhysical` — which is the honest answer and worth pinning.
A merge's `route` names the code PATCHES it joins (`q[..]`), because that is what a seam is between;
its extraction names physical data qubits and syndrome ancillas (`d[..]`, `a[..]`).  A listing in
which every site were physical would have lost the ability to say which patches a seam joined. -/
#guard fullyPhysical djR == false
#guard fullyPhysical physSys.body == true      -- ★ the one listing that is purely physical

/-! ★★ THE CONTROLS — the field DISCRIMINATES, it is not a constant. -/
private def physOp (k : SysOpKind) (qs : List Site) (t : Nat) : SysProg :=
  .op { kind := k, qubits := qs, startAt := ⟨.lit t, .us⟩ }

private def physFragment : SysProg :=
  Parser.spine [
    physOp .allocAncilla [Site.ancAt (.lit 0)] 0,
    physOp .route [Site.ancAt (.lit 0), Site.dataAt (.lit 1)] 4,
    physOp (.gate2q 0) [Site.ancAt (.lit 0), Site.dataAt (.lit 1)] 16 ]

#guard physicalOps physFragment == 3
#guard logicalOps physFragment == 0
#guard fullyPhysical physFragment == true
#guard (costOf physFragment).gate2q == 1 ∧ (costOf physFragment).routes == 1

/-! ⚠ A MIXED listing is neither — so `fullyPhysical` is not merely "has a physical op". -/
#guard fullyPhysical (Parser.spine [physOp .route [Site.ancAt (.lit 0), Site.dataAt (.lit 0)] 1,
                                    physOp (.measure 0) [Site.patchAt (.lit 0)] 8]) == false

/-! ⚠ AN EMPTY PROGRAM IS NOT A LOWERED PROGRAM. -/
#guard fullyPhysical .skip == false

/-! ## §6. ★★ THE PARAMETER POINT IS IN THE FILE, AND `hasFreeIndex` IS ITS CONTROL.

⚠⚠ **THIS WALKED `opsOf` AND SO COULD NOT SEE A LOOP BOUND.**  `for r in 0 ..< R` answered `false`,
`litEnv` sent `R` to `0`, and a parametric listing was priced at `span = 0` — the construct most
likely to be mispriced was the one the control was blind to. -/

#guard hasFreeIndex (.forRange "r" (.lit 0) (.var "R") ⟨.lit 252, .us⟩
        (.op { kind := .measure 0, qubits := [Site.ancAt (.lit 0)], startAt := ⟨.lit 0, .us⟩ }))
       == true
/-! ★ AND A LOOP WITH LITERAL BOUNDS IS NOT FLAGGED — so the check is about FREE indices, not loops. -/
#guard hasFreeIndex (.forRange "r" (.lit 0) (.lit 27) ⟨.lit 252, .us⟩
        (.op { kind := .measure 0, qubits := [Site.ancAt (.lit 0)], startAt := ⟨.lit 0, .us⟩ }))
       == false

/-! ⚠⚠⚠ **AN UPSTREAM DEFECT, PROPAGATED FAITHFULLY AND PINNED SO IT IS NOT MISTAKEN FOR OURS.**

`10_DJ.qec` and `20_Grover.qec` address `Q[ancPatch0][0]`, and `ancPatch0` is declared NOWHERE —
not in `params`, not as a gadget formal.  `check_gadget_body_scope.py` exists for exactly this class
("a free name in a gadget body elaborates to `0`", i.e. a SILENTLY WRONG CIRCUIT).  The compiler
carries the name through rather than resolving it to `0`, so the defect stays VISIBLE at this layer
instead of becoming a plausible number.  ★ `Qbase`/`T0base` do NOT survive — the register formals are
substituted correctly, which is what makes this a source defect and not a substitution bug. -/
#guard hasFreeIndex djR == true

/-! ## §7. ⚠⚠ THE NEGATIVE CONTROLS — the checker really refuses.

One key perturbed at a time, and on more than one key, so the check is not merely looking at the
first. -/

#guard specSysCostOK djR [("ops", 2050)] == true
#guard specSysCostOK djR [("ops", 2051)] == false
#guard specSysCostOK djR [("measures", 303)] == false
#guard specSysCostOK djR [("gate2q", 911)] == false
#guard specSysCostOK djR [("syscalls", 2050)] == false
#guard specSysCostOK djR [("magic", 1)] == false
#guard specSysCostOK measR [("magic", 20)] == false
#guard specSysCostOK measR [("magic", 21)] == true
#guard specSysCostOK djR [("ops", 2050), ("measures", 1)] == false

/-! ⚠ AND THE VOLUME KEYS REFUSE TOO — a column added without a control is a column that has never
been seen to check anything. -/
#guard specSysCostOK djR [("decode_bits", 912)] == true
#guard specSysCostOK djR [("decode_bits", 911)] == false
#guard specSysCostOK djR [("bands_declared", 329)] == true
#guard specSysCostOK djR [("bands_declared", 0)] == false

/-! ★★ AND SO DO THE **STRUCTURE** KEYS, which are new.  Without a control, `gadgets`/`call_sites`/
`nodes` would be three more numbers nobody had seen refuse anything. -/
#guard specSysFileOK djSys [("gadgets", 17)] == true
#guard specSysFileOK djSys [("gadgets", 16)] == false
#guard specSysFileOK djSys [("call_sites", 20)] == true
#guard specSysFileOK djSys [("call_sites", 19)] == false
#guard specSysFileOK djSys [("nodes", 1327)] == true
#guard specSysFileOK djSys [("nodes", 1326)] == false

/-! ★★★ **AND THE STRUCTURE KEYS ARE WHAT TELL A GADGET-STRUCTURED LISTING FROM AN INLINED ONE.**
`10_DJ` and `ex_DJ` compile the SAME `program` block and have IDENTICAL resource in every counted
key — `ex_DJ.qec` simply has one gadget where `10_DJ.qec` has twelve, eleven of which its program
never calls.  Only the structure keys can see the difference. -/
#guard (costOf djR).ops == (costOf exDjR).ops
#guard (costOf djR).gate2q == (costOf exDjR).gate2q
#guard djSys.gadgets.length == 17 ∧ exDjSys.gadgets.length == 5
#guard specSysFileOK exDjSys [("nodes", 318)] == true
#guard specSysFileOK exDjSys [("nodes", 1327)] == false   -- ⚠ `10_DJ`'s figure, refused here

/-! ⚠ AND THE INVARIANTS REFUSE.  A schedule whose time runs backwards, and one that overlaps a
site, are REJECTED — without these, `startsMonotone` returning `true` unconditionally would pass
every check in §5. -/

private def badTime : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 100, .us⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .us⟩ } ]

/-! ⚠⚠ **`ns`, AND 100 APART.**  A measurement holds `measure_ns = 550 ns`, so the old `0 µs` / `1 µs`
pair no longer overlaps at all and this control — the only place `serialFits` and `siteExclusive` are
seen to say `false` on a constructed program — would have been asserting an overlap that the hold
model does not produce. -/
private def badOverlap : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 3)], startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 3)], startAt := ⟨.lit 100, .ns⟩ } ]

#guard startsMonotone P3 litEnv badTime == false
#guard serialFits P3 litEnv badOverlap == false
#guard siteExclusive P3 litEnv badOverlap == false

/-! ⚠ …AND `siteExclusive` IS NOT JUST `serialFits` IN DISGUISE: two overlapping windows on
DIFFERENT sites are exclusive-OK while still failing the serial check. -/
private def parallelOK : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 3)], startAt := ⟨.lit 0, .ns⟩ },
    .op { kind := .measure 0, qubits := [Site.patchAt (.lit 4)], startAt := ⟨.lit 100, .ns⟩ } ]

#guard siteExclusive P3 litEnv parallelOK == true
#guard serialFits P3 litEnv parallelOK == false

/-! ⚠ AND MAGIC SUPPLY REFUSES. -/
private def magicHungry : SysProg :=
  Parser.spine ((List.range 30).map (fun i =>
    (.op { kind := .requestMagic 0, qubits := [Site.patchAt (.lit 0)],
           startAt := ⟨.lit (i * 30), .us⟩ } : SysProg)))

#guard (costOf magicHungry).magic == 30

/-! ⚠⚠⚠ **AND THE BUILT-IN PERIOD NO LONGER REFUSES IT — `distillPeriod := 135` IS IN *CYCLES* AND
`makespan` IS IN *NANOSECONDS*.**  `magicSupplyOK` divides one by the other, so a 1.005 ms schedule
is credited with `1005000/135 = 7444` distillation slots for the 30 states it draws.  The control
below USED to read `false` and now reads `true`: not because the schedule changed, but because the
timing model moved to atomic nanoseconds and this one constant did not come with it.

★ PINNED AS THE DEFECT IT IS, not repaired here.  `magicSupplyOKAt` already takes the period and
`distillOf` already reads `magic_state_latency_ns` from the machine block — the fix is to route
`verdictOf` through them, which is a change to `Spec.lean`'s obligation and not to its pins. -/
/-! ✅★★ **`magicSupplyOK` REFUSES AGAIN.**  Pinned `== true` while it divided a NANOSECOND makespan
by `distillPeriod := 135` CYCLES — crediting a 1 ms schedule with 7 444 distillation slots against
30 draws.  It now divides by `P.magicLatencyNs`, read from the machine block, so the period and the
makespan are the same kind of number and a hungry fixture is REFUSED.
⚠ THE PIN FLIPPED `true` → `false`, WHICH IS THE EVIDENCE.  A check that had silently stopped
  refusing leaves every guard about it reading green. -/
#guard magicSupplyOK P3 1 litEnv magicHungry == false          -- ⚠ 1000× PERMISSIVE, see above

/-! ★★ **AND AT THE MACHINE'S OWN FACTORY PERIOD IT STILL REFUSES** — which is what says the check
has teeth and only its constant is wrong.  `magic_state_latency_ns = 135 000`, so a 1.005 ms
schedule affords `7` states on one factory and the listing draws 30. -/
#guard magicSupplyOKAt P3 1 P3.magicLatencyNs litEnv magicHungry == false
#guard magicSupplyOKAt P3 1000 P3.magicLatencyNs litEnv magicHungry == true

/-! ★★★ AND `gadgetSpansOK` REFUSES — the check on the one human-supplied number.  Without this
control it would be a predicate nobody had seen say `false`. -/
/-! ⚠⚠⚠ **THE SPAN IS WRITTEN IN `ns` HERE, AND THAT IS NOT A STYLE CHOICE — `gadgetSpanOK` READS
`g.span.value.eval env` AND DISCARDS THE UNIT.**  A body priced in nanoseconds by `opHoldNs` is
compared against the bare NUMERAL of the declared span, so `spans 6 µs` is read as `6`.  Every
shipped listing writes its spans in `ns` (`spans 15700 ns`), so nothing in the corpus is mis-read
today — and a listing that wrote `µs` would be refused for a body it comfortably covers.  ★ This is
the same defect `windows` had until `Time.toNs` was wired in, in the one place it was not.  Pinned
below rather than fixed here: the repair belongs to `Spec.lean`. -/
private def shortSpan : SysGadget :=
  { name := "underDeclared", formals := [], span := ⟨.lit 1000, .ns⟩,
    body := Parser.spine [
      .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩ },
      .op { kind := .measure 0, qubits := [Site.patchAt (.lit 0)], startAt := ⟨.lit 3000, .ns⟩ } ] }

private def honestSpan : SysGadget := { shortSpan with name := "honest", span := ⟨.lit 3550, .ns⟩ }

#guard gadgetSpansOK P3 litEnv [shortSpan] == false
#guard gadgetSpansOK P3 litEnv [honestSpan] == true
#guard badSpans P3 litEnv [shortSpan] == [("underDeclared", 1000, 3550)]
/-! ★ AND SLACK IS ACCEPTED — the check is `≤`, because over-declaring only over-charges. -/
#guard gadgetSpansOK P3 litEnv [{ shortSpan with name := "slack", span := ⟨.lit 600000, .ns⟩ }] == true

/-! ✅★★ **THE UNIT-BLINDNESS IS FIXED, AND THIS FIXTURE IS WHAT PROVES IT.**  The same span written
in µs is now READ AS A TIME: `4 µs` = 4 000 ns, which covers the 3 550 ns body, so the gadget is
ACCEPTED.  It used to be refused — `gadgetSpanOK` compared against `g.span.value.eval`, the
NUMERAL, exactly as `windows` did with `startAt`, and this guard was pinned `== false` to record
the defect.  `Time.toNs` is wired in now.
⚠ THE PIN FLIPPED FROM `false` TO `true` AND THAT IS THE POINT: a fixture that exhibits a defect
  must change when the defect is fixed, or it was never about the defect. -/
#guard gadgetSpansOK P3 litEnv [{ shortSpan with name := "microseconds", span := ⟨.lit 4, .us⟩ }]
       == true
/-! ★ AND A µs SPAN THAT IS GENUINELY SHORT IS STILL REFUSED — the fix converts, it does not excuse. -/
#guard gadgetSpansOK P3 litEnv [{ shortSpan with name := "shortUs", span := ⟨.lit 3, .us⟩ }]
       == false

/-! ## §8. ⚠ THE VACUITY, NAMED.

A listing writing NO `resource` line satisfies the obligation.  That is not a defect in the checker
— it is why `resourceKeysPresent` must be quoted beside it, and why §1 reports `20/20 keys checked`
rather than a bare tick. -/

#guard specSysCostOK djR [] == true
#guard specSysFileOK djSys [] == true
#guard resourceKeysPresent [] == []
#guard (resourceKeysPresent [("ops", 2049), ("magic", 0)]).length == 2
#guard keyNames.length == 20

/-! ## §9. ★★★ THE SPECS AS **THEOREMS** — not `#guard`s.

Everything above this line is a `#guard`: an evaluation at elaboration that yields no `Prop`, that no
other proof can cite, and that no `#verify_clean` axiom check ever sees.  For a layer whose whole
claim is "this schedule fits that machine", that is the weaker of the two things one can have.

## ⚠⚠⚠ WHY IT WAS ONLY `#guard`s, MEASURED RATHER THAN ASSUMED

`rfl`, `decide` and `decide +kernel` all failed on every spec statement, and the reason was NOT
size — it was that two definitions did not REDUCE:

1. **`resolve` was compiled by WELL-FOUNDED RECURSION**, by accident.  It matched on `(fuel,
   program)` together with `.seq a b => .seq (resolve G (f+1) a) (resolve G (f+1) b)`: terminating,
   but the fuel does not decrease and the program is not the recursion argument.  `#print axioms
   resolve` showed `Classical.choice` — the tell.  Split into `resolveStep` (structural on the
   program) and `resolve` (structural on the fuel), it is `[propext]` and reduces.
2. **`List.mergeSort` DOES NOT REDUCE IN THE KERNEL.**  Not at scale — `decide +kernel` fails on
   `[3,1,2].mergeSort (· ≤ ·) = [1,2,3]`.  Replaced by the structural `sortBy`.

★ With both fixed, the obligations below are ordinary kernel-checked theorems.  ⚠ Their axiom list
is `[propext, Classical.choice, Quot.sound]` — inherited from `opsOf`/`costOf`, which remain
worklist walks for stack safety — and critically it does **NOT** contain `ofReduceBool`, so these
are not `native_decide` in disguise.

## ⚠ THE CEILING, STATED

These are the two PARALLEL listings (8 and 212 instructions).  `ex_DJ` at 2 049 resolved
instructions does **not** go through the kernel and stays a `#guard`; `20_Grover` at 38 879 is far
beyond it.  So the specs are PROVED where the interesting columns live and CHECKED everywhere else,
and this note is what keeps the difference visible. -/

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 4000000 in
/-- **★★★ FOUR FACTORY DRAWS AT ONCE — as a theorem.**  The column that was vacuous on the entire
corpus until `96_` existed. -/
theorem magic_peak_is_four :
    (specOfHeader magSys P3).peakMagic = 4 := by decide +kernel

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 4000000 in
/-- **★★★ AND IT FITS THE FACTORY BANK.**  `demand ≤ supply`, where the supply is a `Machine`
record and not a number in the text. -/
theorem magic_fits_the_bank :
    machineFitsFile magSys P3 (machineSupply FormalRV.System.Machine.surface_d3_bank) = true := by decide +kernel

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 4000000 in
/-- **★★★ AND IT DOES NOT FIT THE ONE-FACTORY DEVICE — the REFUSAL, as a theorem.**

⚠ THIS IS THE ONE THAT MATTERS.  A fit-check that has only ever been seen to SUCCEED is
indistinguishable from one that cannot fail; this proves it refuses, on real emitted text, against a
preset chosen independently of the listing. -/
theorem magic_does_not_fit_one_factory :
    machineFitsFile magSys P3 (machineSupply FormalRV.System.Machine.surface_d3) = false := by decide +kernel

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 4000000 in
/-- **★★★ FOUR CONCURRENT DECODER LANES — as a theorem.**  On every serial listing this figure is
`1`, a maximum over one instruction. -/
theorem parallel_peak_decoders_is_four :
    (specOfHeader parSys P3).peakDecode = 4 := by decide +kernel

/-- ⚠⚠ **AND THIS IS THE DISTANCE THOSE FIGURES ARE AT — READ FROM THE LISTING, NOT ASSUMED.**
The theorems above mention no machine constant; this says which one the artifact declares, so a
reader can see the value without it being part of any claim. -/
theorem magic_declares_its_distance : magSys.header.d = some 3 := by rfl
theorem parallel_declares_its_distance : parSys.header.d = some 3 := by rfl

#verify_clean magic_declares_its_distance
#verify_clean parallel_declares_its_distance
#verify_clean magic_peak_is_four
#verify_clean magic_fits_the_bank
#verify_clean magic_does_not_fit_one_factory
#verify_clean parallel_peak_decoders_is_four

end FormalRV.QParamSpecSys.Pins
