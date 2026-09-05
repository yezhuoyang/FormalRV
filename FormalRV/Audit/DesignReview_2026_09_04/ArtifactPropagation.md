# Generated artifact propagation after source corrections

This records the bounded propagation work performed during the Hoare migration. No compiler
source was edited. The existing workspace contained substantial prior compiler and artifact
changes, so a regenerated file cannot be assumed to differ only because of this migration.

## Successfully synchronized source-to-PPM artifacts

The following exact inherited/generated deltas were applied, then checked against the existing
OCaml generator from the repository root:

```text
./compiler/_build/default/bin/main.exe progc --check 70_Gidney2025 80_CainXu2026
```

- Gidney2025: `gLoop2Step.assumes` now names the two zero work rails before the data rail.
- Gidney–Ekerå: the canonical shared top specification now inherits
  `tSize = 2^(wExp + wMul)` into `60_GE2021.qppm`.
- Both table-driven papers also inherit the accessed-entry fit requirement
  `∀ a < 2*numMults*numWinMul*tSize . T[a] < 2^W`. This bounds table values without
  inventing their modular-arithmetic contents.
- Cain–Xu: program quantum width is `ctrlWire+1`; all generated program record bases use that
  width; the top specification includes `ctrlWire + 1 + recSlots ≤ dim`; the IQFT workspace
  ordering follows its corrected source; and `tSize` is `2^(wExp + wMul)`.

Result after the initial layout/source synchronization: **2 byte-identical, 0 differ,
0 refused**. After the subsequent `tSize` correction, a separate Cain–Xu check again reported
**1 byte-identical, 0 differ, 0 refused**. These are generator consistency checks, not a
semantic compiler-correctness theorem or independent agreement with the Lean emitter.

A final check covered all three paper artifacts after the GE shared-source split and table-size
correction:

```text
./compiler/_build/default/bin/main.exe progc --check 60_GE2021 70_Gidney2025 80_CainXu2026

60_GE2021      OK  1768 lines
70_Gidney2025  OK  2567 lines
80_CainXu2026  OK  3389 lines
3 byte-identical, 0 differ, 0 refused
```

Before synchronization, GE's sole reported difference was the inherited `tSize` clause at
`.qppm:1740`; the files had equal line counts. After that clause was synchronized, complete
byte equality established that the source split introduced no other generated program,
gadget, definition, or specification changes. No GE QEC/system artifact was edited during
this check, and no Lean/Lake build was run.

After the subsequent accessed-entry fit clause was added to both sources, each `.qppm` gained
exactly that inherited requirement line. The all-three check above was repeated and still
reported complete byte equality. The adjacent corrected source comments do not alter generated
program or gadget code.

## Cain–Xu QEC/system regeneration attempted, not installed

Live `Audit/CainXu2026/80_CainXu2026.qec` and `.sysprog` were copied with the corrected `.qppm`
into this staging directory:

```text
C:/Users/yezhu/AppData/Local/Temp/formalrv-cx-layout-stage-20260905
```

The existing supported generator was run as follows, preserving its existing handling of
authored machine/spec/witness regions:

```text
./compiler/_build/default/bin/main.exe lower <staging-directory> --write --force
./compiler/_build/default/bin/main.exe lower <staging-directory>
```

The first command generated both files without a named refusal. The second reported
**2 unchanged, 0 differ, 0 refused**, establishing reproducibility for these staged outputs.
Generation logs remain in `generate.log` in that directory.

However, the generated outputs failed the Lean reader check:

```text
LEAN_NUM_THREADS=2 lake env lean --run <staging-directory>/CheckCxArtifacts.lean <staging-directory>

QEC REFUSED: line 19: expected `gadget name(formals):`
SYSTEM REFUSED: `witness` binds `dim`, which no `params` line declares
```

The probe imports `QParamQEC.File`, `QParamQEC.Render`, and `QParamSys.Parser`; it parses the
actual staged files and would test QEC render/reparse stability if the first parse succeeded.
It exits nonzero on either refusal. No compiler-generated output was accepted merely because
the driver returned zero.

The first QEC gadget is emitted with a width-decorated header beginning
`gadget qclaInitG[LogicData: ...]`, which the built file reader refuses. The system generator
preserves the authored witness containing `dim`, but its regenerated `params` line no longer
declares `dim`. These are generator/reader or metadata propagation defects; this task did not
patch their implementations or silently drop the authored witness.

## Control exposed pre-existing generator drift

To distinguish the authorized layout change from other changes, the staged input's runtime
program quantum width and record-base expressions were restored to their old `dim` values in
a separate `baseline/` directory. The live source and artifact were not altered by this control.
The current generator was then run on that input using the original stored QEC/system files as
the metadata source.

Even this old-layout control changes **290 QEC lines** compared with the stored QEC artifact.
An early difference replaces a linear lookup-related allocation expression with an exponential
expression involving `2^(wExp+wMul-1+1)`. The system output changes from 16,299 to 16,460 lines;
its header counters include `frame_updates: 1053 → 709`, `idle_extracts: 604 → 609`, and
`decodes: 1641 → 1646`. These changes therefore are not caused solely by the new quantum width.

Installing this output would mix the requested layout propagation with pre-existing compiler
drift and would install files their Lean readers reject. Under the instruction to propagate
only reproducible supported deltas and avoid unrelated lower-layer repairs, both live QEC and
system artifacts remain unchanged. In particular, the live QEC program header at line 4219
still uses `LogicData: dim`; it must be treated as stale with respect to the corrected source.

The remaining work is to reconcile the generator with the actual QEC/system readers, preserve
authored metadata consistently, review the older generator drift, and then regenerate and
validate both downstream artifacts. No claim that the full pipeline is current is justified yet.
