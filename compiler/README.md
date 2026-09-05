# `qppmc` — the OCaml compiler

The current QPPM-to-QEC surgery design, Lean proof boundaries, and regression commands are
documented in [Compile/README.md](../FormalRV/Compile/README.md). In particular, the canonical
merged code is a construction over distinct operand blocks with explicit ancilla preparation;
an ideal instrument proof is not an end-to-end proof of this OCaml executable or a proof of
fault-tolerant QLDPC surgery.

Two front ends, one binary.

```
qppmc progc [--check] [--write] [names...]   .prog  -> .qppm      (new, 2026-09-01)
qppmc qec    <in.qppm> [-d N] [-o out.qec]   .qppm  -> .qec       (rule table R1)
qppmc census <in.qppm>                       source arm census
qppmc corpus <dir>                           R1 over every .qppm
```

## Building

⚠ **opam is installed per-user via winget and its switch is NOT on the default `PATH`.**
Without the environment `dune build` reports `Program ocamlc not found`, which reads like a
missing dependency rather than a missing path entry.

```sh
. compiler/ocamlenv.sh          # from the repo root
cd compiler && dune build
```

## `progc` — `.prog` → `.qppm`

### What it is

A faithful port of the Lean pipeline:

| stage | Lean | OCaml |
|---|---|---|
| `use` expansion | `Core/SourceLoad.expandUses` | `progc.ml` §1 |
| parse `.prog` | `QParamSpec/Parser.lean` | `prog.ml` §5 |
| `#rec` / §9.6 rebase | `Parser.resolveRecArgs` | `progc.ml` §3–§4 |
| lower to PPM | `Descent/CoherentPPM.toQParamPPMAST` | `ppmc.ml` §1–§5 |
| Clifford merge | `QParamPPM/RotMerge` + `PauliAlgebra` | `ppmc.ml` §2–§3 |
| resource count | `countsWith` + `buildMemo` | `ppmc.ml` §6, `progc.ml` §5 |
| print | `QParamPPM/Render.lean` | `ppmc.ml` §7 |
| assemble | `scripts/EmitQppmExamples.lean` | `progc.ml` §6 |

### ⚠⚠⚠ AND SINCE 2026-09-04 IT NO LONGER TESTS AGREEMENT — ONLY IDEMPOTENCE

`--check` compares against the artifact ON DISK.  The September 4 example review
(`FormalRV/Audit/ExamplePipelineReview_2026_09_04/`) named three defects in this file — literal
`m[]` record indices, a body footprint priced with `eval0`, and `trips * body` applied to a body
that mentions its binder — and fixing them changed the emitted text.  The artifacts were
regenerated FROM THIS COMPILER, so the 22/22 below is now this compiler against its own output.

★ THE LEAN EMITTER IS THE ONE THAT IS BEHIND.  `scripts/EmitQppmExamples.lean` still produces the
old text, defects included, so re-running it would REVERT three findings.  Do not treat a
divergence between the two as evidence about this side until that emitter carries the same three
fixes; `FIXES.md` in the review folder lists them and the Lean reader arms the lower two layers
now need.

### ★★★ The acceptance test is BYTE IDENTITY, and nothing else would do

A `.qppm` is an **input to proofs** — `qppm_spec_def` reads it off disk, and
`Examples/<Example>/ArtifactIsTheCompilation.lean` and each rung's
`Examples/<Rung>/PPMSpecSat.lean` `decide` against it. So a one-character difference
is a different program and every theorem about it is about something else. `--check` diffs
against the shipped artifact and reports the **first divergent line with both sides**; a diff
with no location is not a diagnosis.

```
$ ./compiler/_build/default/bin/main.exe progc --check
  ...
  20 byte-identical, 0 differ, 2 refused
```

⚠ **The two refusals are real and named, not silent.** `50_Shor` and `ex_Shor` contain a
quantum control over a gadget CALL, which needs the control pre-pass
(`elimCtrlG` / `ctlClose`, `FormalRV/Audit/Vanilla/CtrlDescend.lean`). That pass takes a **slot
table that is an INPUT, not a derivation** — at the naive value the inner copy address collides
with the outer and the emitted instruction becomes `CX q q`, which CLEARS the wire and silently
zeroes the control. Porting it means porting that hand-validated table, so `progc` refuses those
two by name rather than emitting something plausible. Use the Lean emitter for them.

⚠ **Nothing is written unless the compiler's own `.qppm` reader takes it back**, with the same
gadget count. Not ceremony: a printer that emits text its own reader rejects makes an artifact
nobody can round-trip, and a gadget COUNT alone is blind to a statement dropped *inside* a
gadget — the defect that once cost all fourteen artifacts lines while every count stayed right.

### Speed

Measured on the full 22-unit corpus, warm:

| | wall clock |
|---|---|
| `lake env lean --run scripts/EmitQppmExamples.lean` | **36.5 s** |
| `qppmc progc --check` (compiles **and** byte-compares) | **0.28 s** |

≈ **130×**. ⚠ **The speed-up is not from doing less.** The site counter is threaded exactly as
the Lean emitter threads it, the Clifford merge stops at exactly the same undecidable pairs, and
the resource count folds in exactly the same places — which is what byte identity on 20 of 22
artifacts demonstrates. The difference is that this is compiled native code and the Lean emitter
runs in Lean's interpreter.

### Four things that cost a debugging cycle each

1. **`c: K` carries `#rec + K`.** `parseGadgetHead` bases the declared record width the same way
   it bases the slots, so a program prints `c: <qubits>+K` and a gadget prints `c: K`. Parsing
   `K` bare made every program header differ.
2. **`(e >> k) % 2 = 0` is the SAME predicate with the polarity bit set.** `GPred` has no
   negation; `not` is realised by swapping the branches of the `ite` it guards.
3. **There is no `Circ.callRev` constructor.** A reversed call is a call to `!rev!g` — the
   direction rides on the NAME, so it survives substitution, placement, `peval` and fuel
   exhaustion, the four places an `inv` node could be separated from its body.
4. **`≠`/`≤`/`≥` round-tripped through latin-1 and double-encoded**, so the replace never fired
   and every `if i ≠ 0:` in the corpus was refused. The source now uses ASCII escapes.
