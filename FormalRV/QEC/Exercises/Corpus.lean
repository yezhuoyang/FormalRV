/-
  FormalRV.QEC.Exercises.Corpus
  ─────────────────────────────
  **THE COMPILED CORPUS, BOUND — each constant IS the parse of its `.qec` file.**

  `FormalRV/QEC/Exercises/*.qec` are GENERATED (`scripts/EmitQecExercises.lean`) from the `.prog`
  corpus, down the whole chain: `.prog → Circ → PPMSymN → PPM → Gidney21.compileToQEC` at d = 27.

  ⚠⚠ **WITHOUT THIS FILE THEY WERE DOCUMENTS, NOT PARSES.**  The emitter parses its own output, but
  that check lives in a script nobody runs on a build.  `FormalRV/QParamQEC/ExampleCorpus.lean`
  binds all eight hand-written examples with `qec_def`; the generated four were bound by nothing, so
  a regeneration that silently broke them would have gone unnoticed until someone opened one.
  Binding them makes the build the check — the project's standing rule that the obligation must BE
  the parse.

  ⚠ WHAT A BINDING DOES AND DOES NOT ESTABLISH.  It proves the file PARSES, which for this grammar
  means: the `[[n,k,d]]` matches the CONSTRUCTED code, a merged block's `n` equals its operands'
  data qubits, every `extract` range is exactly `rounds × checks`, and the `program[q:,c:,anc:]`
  header matches the body.  It does NOT check the `anc:` convention (§ the file headers), and it
  says nothing about the MIXED-AXIS measurements those files carry as comments — the `.qec` `merge`
  production is single-axis, so those never became statements to check.
-/
import FormalRV.QParamQEC.FromQec

-- ⚠ `qec_def` REFLECTS the parsed statements into a Lean term, and the two large programs
--   (6880 and 3682 statements) exceed the default recursion limit while doing it.  The files
--   PARSE fine at runtime; it is the reflection that needs the room.
set_option maxRecDepth 100000

namespace FormalRV.QEC.Exercises

open FormalRV.QEC.Kernel FormalRV.QParamQEC FormalRV.PPM.Prog

qec_def dj        from "FormalRV/QEC/Exercises/10_DJ.qec"
qec_def grover    from "FormalRV/QEC/Exercises/20_Grover.qec"
qec_def measAdder from "FormalRV/QEC/Exercises/30_MeasAdder.qec"
qec_def lookup    from "FormalRV/QEC/Exercises/40_Lookup.qec"
qec_def ge2021    from "FormalRV/QEC/Exercises/60_GE2021.qec"
qec_def gidney25  from "FormalRV/QEC/Exercises/70_Gidney2025.qec"

/-! ## §1. ★ THE BINDINGS ARE NOT EMPTY.

A `qec_def` that silently produced `[]` would satisfy any theorem that never pinned it — the
failure mode this project keeps meeting.  Each program is pinned to a nonzero statement count. -/

theorem dj_is_not_empty        : dj ≠ []        := by decide
theorem grover_is_not_empty    : grover ≠ []    := by decide
theorem measAdder_is_not_empty : measAdder ≠ [] := by decide
theorem lookup_is_not_empty    : lookup ≠ []    := by decide

/-! ## §2. ★★ THE STATEMENT COUNTS, PINNED.

⚠ These are the numbers a REGENERATION must reproduce.  If the emitter drifts — a different
parameter point, a changed lowering, a merge that stops being expressible — the count moves and
this file goes red, which is the whole reason to write them down.  `#guard` rather than `rfl`:
these are large lists and the kernel need not reduce them. -/

#guard dj.length        == 124
#guard grover.length    == 124
#guard measAdder.length == 561
#guard lookup.length    == 603
#guard ge2021.length    == 7258
#guard gidney25.length  == 3773

/-! ★ THE FOUR THAT MOVED, AND BY EXACTLY THEIR MAGIC COUNT.

`measAdder` 540 → 561, `lookup` 582 → 603, `ge2021` 6880 → 7258, `gidney25` 3682 → 3773 — a delta
of 21, 21, 378 and 91, which is precisely each program's T/CCZ injection count.  Until the `.qec`
grammar gained a `syscall magic` production those draws had no statement to be, so `QECStmt.magic`
was a node no file could contain and `QECCost.magic` a column that could only read 0.

⚠ `dj` and `grover` DID NOT MOVE, and that is the control: they draw no magic, so a change that
touched anything else would have shown up here. -/
#guard measAdder.length == 540 + 21
#guard lookup.length    == 582 + 21
#guard ge2021.length    == 6880 + 378
#guard gidney25.length  == 3682 + 91

end FormalRV.QEC.Exercises
