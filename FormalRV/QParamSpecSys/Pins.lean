/-
  FormalRV.QParamSpecSys.Pins
  ───────────────────────────
  **THE SYSTEM-LEVEL OBLIGATION, RUN.**

  `QParamSys` holds a listing to its STRUCTURE (it parses, and re-prints character-for-character).
  `QParamSpecSys` holds it to its RESOURCE and its SYSTEM INVARIANTS: every key a `.sysprog` writes
  in `resource { … }` equals what the parse counts, and the schedule fits.

  ⚠⚠ **READ §5 BEFORE QUOTING ANY GREEN RESULT FROM THIS FILE.**  Four of the five invariants are
  satisfied on the shipped corpus by having nothing to check, and one of those vacuities is a real
  gap in the artifact rather than a property of the algorithm: every listing but DJ and Grover
  claims magic states in its own header that it never schedules.

  ★ THE NUMBERS CROSS-VALIDATE ACROSS FOUR LAYERS.  The PPM statement counts measured independently
  in earlier work — DJ 95, Grover 88, MeasAdder 378, Lookup 328 — appear here as exactly one
  `measure` and one `decode_syndrome` per PPM statement.  Nothing in this file was transcribed from
  those; the agreement is what makes it evidence.
-/
import FormalRV.QParamSpecSys.Check
import FormalRV.QParamSys.ExampleCorpus

namespace FormalRV.QParamSpecSys.Pins

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSpecSys
open FormalRV.QParamSys.ExampleCorpus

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
#guard costOf measAddSys.body == ⟨756, 378, 378, 0, 0, 0, 0, 0, 0, 0, 0, 378⟩
#guard costOf lookupSys.body  == ⟨656, 328, 328, 0, 0, 0, 0, 0, 0, 0, 0, 328⟩

/-! ★ ONE `measure` AND ONE `decode_syndrome` PER PPM STATEMENT — the cross-layer identity, stated
as an equation rather than left for a reader to notice. -/
#guard (costOf djSys.body).measures == 95   ∧ (costOf djSys.body).decodes == 95
#guard (costOf groverSys.body).measures == 88 ∧ (costOf groverSys.body).decodes == 88
#guard (costOf measAddSys.body).measures == 378 ∧ (costOf measAddSys.body).decodes == 378
#guard (costOf lookupSys.body).measures == 328 ∧ (costOf lookupSys.body).decodes == 328

/-! ⚠ `syscalls` IS NOT `ops`, and the gap is the point: `opSyscalls` counts DRAWS FROM A SUPPLY, so
a `measure` costs none and only the decode does.  `System/Compile.lean` records that counting
routes and resets here would make `sched_matches_compiled` false. -/
#guard (costOf djSys.body).syscalls == 95
#guard (costOf djSys.body).ops == 190
#guard (costOf djSys.body).syscalls != (costOf djSys.body).ops

/-! ## §3. Timing — reused from `System/Compile.lean`, not re-derived. -/

#guard makespan 27 litEnv djSys.body      == 5130
#guard makespan 27 litEnv groverSys.body  == 4752
#guard makespan 27 litEnv measAddSys.body == 20412
#guard makespan 27 litEnv lookupSys.body  == 17712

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

#guard startsMonotone 27 litEnv lookupSys.body
#guard serialFits 27 litEnv lookupSys.body
#guard siteExclusive 27 litEnv lookupSys.body

/-! ## §5. ⚠⚠⚠ WHAT THOSE GREENS ARE WORTH — the vacuity table.

Every witness below is the number of instructions that COULD have falsified the matching invariant.
Four of the five are zero on this corpus. -/

#guard witnessOf litEnv djSys.body      == ⟨190, 0, 0, 0, 0⟩
#guard witnessOf litEnv groverSys.body  == ⟨176, 0, 0, 0, 0⟩
#guard witnessOf litEnv measAddSys.body == ⟨756, 0, 0, 0, 0⟩
#guard witnessOf litEnv lookupSys.body  == ⟨656, 0, 0, 0, 0⟩

/-! ⚠ `magicSupplyOK` CHECKED NOTHING — no listing draws a magic state. -/
#guard (costOf measAddSys.body).magic == 0

/-! ⚠ `reactionOK` CHECKED NOTHING — no instruction in the corpus is `adaptive`, so the check that
distinguishes GE2021's reaction-limited regime from its distillation-limited one distinguishes
nothing here. -/
#guard countAdaptive lookupSys.body == 0

/-! ⚠⚠ DECODE VOLUME IS ZERO-INFORMATION — not one instruction declares a record band, so the
decoder's input size is once again a reconstruction from machine parameters, which is precisely the
defect `SysProg.writes`/`reads` were added to remove. -/
#guard volumeOf litEnv djSys.body == ⟨0, 0, 0, 0⟩
#guard volumeOf litEnv lookupSys.body == ⟨0, 0, 0, 0⟩

/-! ⚠⚠ AND THE LOOPS ARE GONE.  `forRange` — and the affine-schedule obligation it carries — is
exercised by NOTHING in this corpus.  `60_GE2021.sysprog` is 9,350 fully-unrolled instructions,
which is the artifact `SysProg.pretty` exists to prevent. -/
#guard countLoops measAddSys.body == 0
#guard measAddSys.body.periodOf == none

/-! ## §6. ⚠⚠⚠ THE CROSS-LAYER DIVERGENCE — MAGIC IS CLAIMED AND NOT SCHEDULED.

Each listing's own header records what the PPM program it was compiled from required.  For four of
the six, the listing schedules NONE of it.  So `resource { magic: 0 }` is a TRUE statement about an
INCOMPLETE schedule, and every downstream distillation figure computed from these listings is a
figure for a computation that never asks for a magic state.

★ DJ and Grover are the controls: they genuinely need none, and there the two agree. -/

#guard djSys.header.claimedMagic      == some 0    ∧ (costOf djSys.body).magic == 0
#guard groverSys.header.claimedMagic  == some 0    ∧ (costOf groverSys.body).magic == 0
#guard measAddSys.header.claimedMagic == some 21   ∧ (costOf measAddSys.body).magic == 0
#guard lookupSys.header.claimedMagic  == some 21   ∧ (costOf lookupSys.body).magic == 0

/-! ⚠ AND `claimedMeas` IS NOT THE SYSTEM-LEVEL `measures` COUNT.  The header's "Logical
measurements" is `countMeas` over the PPM program — a different quantity under a confusingly
similar name.  Pinned so the two are never read as the same number. -/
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
#guard specSysCostOK djSys.body [("ops", 190), ("measures", 1)] == false

/-! ⚠ AND THE INVARIANTS REFUSE.  A schedule whose time runs backwards, and one that overlaps a
site, are REJECTED — without these, `startsMonotone` returning `true` unconditionally would pass
every check in §4. -/

private def badTime : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [.lit 0], startAt := ⟨.lit 100, .cycles⟩ },
    .op { kind := .measure 0, qubits := [.lit 0], startAt := ⟨.lit 0, .cycles⟩ } ]

private def badOverlap : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [.lit 3], startAt := ⟨.lit 0, .cycles⟩ },
    .op { kind := .measure 0, qubits := [.lit 3], startAt := ⟨.lit 1, .cycles⟩ } ]

#guard startsMonotone 27 litEnv badTime == false
#guard serialFits 27 litEnv badOverlap == false
#guard siteExclusive 27 litEnv badOverlap == false

/-! ⚠ …AND `siteExclusive` IS NOT JUST `serialFits` IN DISGUISE: two overlapping windows on
DIFFERENT sites are exclusive-OK while still failing the serial check. -/
private def parallelOK : SysProg :=
  Parser.spine [
    .op { kind := .measure 0, qubits := [.lit 3], startAt := ⟨.lit 0, .cycles⟩ },
    .op { kind := .measure 0, qubits := [.lit 4], startAt := ⟨.lit 1, .cycles⟩ } ]

#guard siteExclusive 27 litEnv parallelOK == true
#guard serialFits 27 litEnv parallelOK == false

/-! ⚠ AND MAGIC SUPPLY REFUSES.  30 draws in a 135-cycle span with one factory is one state of
supply — the check is not satisfied by arithmetic that always succeeds. -/
private def magicHungry : SysProg :=
  Parser.spine ((List.range 30).map (fun i =>
    (.op { kind := .requestMagic 0, qubits := [.lit 0], startAt := ⟨.lit (i * 30), .cycles⟩ } : SysProg)))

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
