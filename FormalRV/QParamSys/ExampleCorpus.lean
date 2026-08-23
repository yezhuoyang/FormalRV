/-
  FormalRV.QParamSys.ExampleCorpus
  ────────────────────────────────
  **THE SIX SHIPPED LISTINGS, READ BACK.**

  `FormalRV/System/Exercises/*.sysprog` were EMITTED by `scripts/EmitSysExercises.lean` and, until
  `QParamSys.Parser` existed, never read by anything in Lean.  This file binds each one as the parse
  of its own text and holds it to what that text says.

  ⚠⚠ **WHAT THE CORPUS DOES NOT EXERCISE — read this before quoting any number below.**

  A census of all six listings finds exactly TWO of the ten opcodes, in strict alternation:

        8149 × measure        8149 × decode_syndrome

  and NO `for`, NO `->`/`<-` record bands, NO `consumes`, NO `adaptive`, NO magic, NO gates.  Three
  consequences, none of them cosmetic:

  1. ⚠⚠ **THE LISTINGS ARE FULLY UNROLLED.**  `60_GE2021.sysprog` is 9,361 lines.  That is exactly
     the failure `SysProg.pretty` was built to prevent — its own docstring says *"This is the
     property the FTQ-VM's `DEVICE-PROGRAM 1.0` lacked: it had no loop, so `ge2021_probe.dp` lists
     all 135 decode rounds line by line, and an RSA-scale listing is unwritable."*  Loops survive
     from `.prog` all the way to PPM and are lost at the system layer, so the `forRange`
     constructor — and `Schedule.body_fits_no_cross_trip_conflict`, the obligation it carries — is
     dead on this corpus.  `RoundTrip.lean §4` is the only thing exercising it.

  2. ⚠⚠ **DECODE VOLUME IS ZERO-INFORMATION HERE.**  `writes`/`reads` exist because, as
     `SysProg.lean` records, *"the VM's syndrome figure was invariant to an 8× swing in decode
     volume"* when the quantity was reconstructed from machine parameters instead of stated.  Not
     one instruction in this corpus declares a band, so any decode-bit total over it is a
     reconstruction again — which is why `QParamSpecSys` reports `decodeBits` and
     `bandsDeclared` TOGETHER and refuses to let the first be quoted without the second.

  3. ⚠ **SEVEN OPCODES ARE UNTESTED BY THE CORPUS.**  Their reader is tested in `RoundTrip.lean §1`
     instead, on hand-built programs.  A claim that "the parser handles the system layer" rests on
     that file, not on this one.

  What this file DOES establish is scale and fidelity: 15,000+ real emitted lines are read back and
  re-printed character-for-character by `#sys_roundtrip`.
-/
import FormalRV.QParamSys.FromSys

namespace FormalRV.QParamSys.ExampleCorpus

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

set_option maxRecDepth 1000000

/-! ## §1. ★★ THE TEXT COMES BACK — every listing, character for character.

⚠ THIS IS THE LOAD-BEARING CHECK IN THIS FILE.  It runs at elaboration and throws; a `#guard` that
merely compared node counts would pass on a reader that silently dropped clauses. -/

#sys_roundtrip "FormalRV/System/Exercises/10_DJ.sysprog"
#sys_roundtrip "FormalRV/System/Exercises/20_Grover.sysprog"
#sys_roundtrip "FormalRV/System/Exercises/30_MeasAdder.sysprog"
#sys_roundtrip "FormalRV/System/Exercises/40_Lookup.sysprog"
#sys_roundtrip "FormalRV/System/Exercises/60_GE2021.sysprog"
#sys_roundtrip "FormalRV/System/Exercises/70_Gidney2025.sysprog"

/-! ## §2. The bindings. -/

sys_def djSys       from "FormalRV/System/Exercises/10_DJ.sysprog"
sys_def groverSys   from "FormalRV/System/Exercises/20_Grover.sysprog"
sys_def measAddSys  from "FormalRV/System/Exercises/30_MeasAdder.sysprog"
sys_def lookupSys   from "FormalRV/System/Exercises/40_Lookup.sysprog"
-- ⚠⚠ `60_GE2021` AND `70_Gidney2025` ARE NOT BOUND AS TERMS, and the reason is a hard limit, not
--    a choice: `sys_def` reflects the program through `ToExpr`, and an 18,699-node right-nested
--    `seq` spine overflows the elaborator's stack (Windows `0xC0000409`).  ⚠ THIS COSTS NOTHING
--    THAT MATTERS HERE — §1 already reads BOTH files and re-prints them character-for-character;
--    `#sys_roundtrip` streams and stores nothing.  `QParamSpecSys` prices them the same way, with
--    `#sys_resource` rather than a bound term.
--    ★ The real fix is upstream: a listing that kept its LOOPS would be a few hundred nodes at any
--    scale, which is the whole point of `forRange`.  See the header note.

/-! ## §3. The machine parameter point, read off the header comments.

⚠ These are `#` lines to the printer and DATA to every reader — the VM parses them, and
`QParamSpecSys` cannot state a factory-supply or backlog invariant without them.  A listing that
carried no `d` would make every downstream distance claim unfalsifiable. -/

#guard djSys.header.d == some 27
#guard djSys.header.react == some 10
#guard djSys.header.factories == some 1
#guard groverSys.header.d == some 27
#guard measAddSys.header.d == some 27
#guard lookupSys.header.d == some 27

/-! ⚠ The `# holds` table is the COMPILER'S OWN opcode→cycles map, not a transcription. -/
#guard djSys.header.holds.length == 8
#guard (djSys.header.holds.find? (fun p => p.1 == "measure")).map Prod.snd == some 27
#guard (djSys.header.holds.find? (fun p => p.1 == "decode_syndrome")).map Prod.snd == some 27
#guard (djSys.header.holds.find? (fun p => p.1 == "gate1q")).map Prod.snd == some 1

/-! ## §4. Sizes — measured, not inherited.

⚠ `nodes` counts `seq` nodes too, so an `n`-instruction straight-line program has `2n - 1` nodes.
The instruction counts are in `QParamSpecSys/Pins.lean`, off the resource walk. -/

#guard djSys.body.nodes == 379
#guard groverSys.body.nodes == 351
#guard measAddSys.body.nodes == 1553
#guard lookupSys.body.nodes == 1353

/-! ## §5. ⚠ THE DEAD CONSTRUCTOR, PINNED AS DEAD.

`periodOf` answers only for a program that IS a top-level loop.  Every listing in this corpus is a
straight-line `seq` spine, so it answers `none` on all of them — and the affine-schedule machinery
downstream of `forRange` never runs.  Recorded here so the gap is visible rather than inferred. -/

#guard djSys.body.periodOf == none
#guard groverSys.body.periodOf == none
#guard measAddSys.body.periodOf == none
#guard lookupSys.body.periodOf == none

end FormalRV.QParamSys.ExampleCorpus
