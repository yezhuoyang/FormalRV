# `FormalRV/Examples/` — one folder per example

Every example owns a folder holding **its own** artifacts and **its own** proofs:

```
Examples/<Example>/
  <nn>_<Name>.prog      the source program
  <nn>_<Name>.qppm      the Pauli-product artifact compiled from it
  <nn>_<Name>.qec       the logical QEC program
  <nn>_<Name>.sysprog   the physical system program
  ArtifactIsTheCompilation.lean   this example's .qppm IS its .prog compiled
  SpecTargets.lean                this example's obligations + non-vacuity witnesses
  Proof.lean / Resource.lean      the correctness and cost columns
```

Nothing here is shared between examples. Facts true of *every* PPM program live in
`FormalRV/QParamPPM/` (e.g. `CallArgs.lean`); facts true of *every* spec live in
`FormalRV/QParamSpec/Basis/`. `FormalRV/Audit/` is a separate lane and is not part of this tree.

## QPPM to QEC validation

The OCaml compiler in `../../compiler/` preserves symbolic indices, gadget calls,
and loops. Both source `Meas` (Z) and `measP` remain nondestructive measurements,
including a one-factor product. Their QEC expansion declares the surgery data ancilla, its `|+>`
preparation, fresh check ancillas, outcome bands, and parent-code syndrome
extraction. A merged type depends on the measured operator and the **distinct
parent blocks**, including when two logical factors occupy one block.

The executable regression `../../compiler/test/surgery_semantics.ml` interprets
the actual emitted merge/split circuit and compares both outcome-conditioned,
unnormalised density matrices against the ideal Lüders instrument. Maximally
entangled reference qubits test preservation of quantum information as well as
outcome probabilities. Coverage includes all nine two-factor X/Y/Z products,
singleton measurements, the sign of Steane logical Y, and distinct logical
indices within an LP2 block. Actual T/T-dagger injection circuits are checked
under the ideal magic-state syscall contract, and encoded Y preparation is
checked against code stabilizers and spectator logicals. Preparation and
wrong-axis mutations must fail.
Separate descriptor checks verify explicit preparation and disjoint ancilla
bands. Run from the compiler directory after loading `ocamlenv.sh`:

```sh
dune runtest
dune exec test/qec_corpus.exe -- ../FormalRV/Examples
```

The R1 corpus command parses and compiles source files without expanding physical
schedules or replacing generated artifacts. The main compiler's `corpus` command
also runs the more expensive downstream physical and resource checks.
An existing `.qec` or `.sysprog` can predate the current compiler: its presence
does not certify regeneration or correctness. To review a fresh pair, use
`qec <source.qppm> -o <temporary-output.qec>` before updating checked-in files.

These numerical tests establish regression evidence for the ideal local
measurement circuit. They do not prove an OCaml implementation correct in Lean,
nor establish a fault-tolerant distance for arbitrary merged codes. Lean's
canonical product development is in `../Compile/CanonicalProduct.lean`; each
theorem must be read with its hypotheses. See [the current compilation review](../Compile/README.md)
for the precise boundary of the proof and outstanding compiler obligations.
The artifact equations below concern
the separate `.prog` to `.qppm` boundary.

The September 2026 R1 corpus review covers 24 positive sources and five `Bad`
negative controls. Negative controls may compile because their intended error
belongs to a higher-level specification; they never acquire generated artifacts
through `qec_corpus --write`. Generated `.qec` siblings are refreshed separately
from `.sysprog` snapshots and the hand-authored `QECLanguage/` examples.

---

## The artifact equation

Each `ArtifactIsTheCompilation.lean` states, for its own example,

```lean
(compilePPM <the .prog's circuit>).map railNorm = some <the .qppm's program>
```

Both sides are **parses of files on disk**, so this is not a theorem about a Lean look-alike. It
says the artifact IS the compiler's output; it does **not** say the compiler is correct — that is
the second half (`CompilerCorrect.lean`, `QuarterRotGeneralAxis.lean`), and the two must not be
conflated, because a faithful transcription of a wrong compiler would satisfy every one of them.

`01_primer`, `cuccaro`, `gidney` and `modmult` are **libraries**: their program is `.nop` on both
sides, so the program-level equation holds vacuously. It is deliberately **not stated** for them —
a vacuous `rfl` next to real theorems is how a corpus comes to look uniformly proved. The
gadget-level equation is owed. See `Primer/ArtifactIsTheCompilation.lean` §1.

---

## ✅ The record-base defect — diagnosed and closed

**Two of these equations were `decide`-REFUTED.** The diagnosis was neither of the two readings
originally offered, and the third one is the interesting one.

**★★★★ THE EMITTER AND THE THEOREM READ THE `.prog` THROUGH DIFFERENT DOORS.**
`Exercise.Parser.parseChecked` — which `prog_def` uses, hence the left side — is `parseFile` PLUS
`resolveRecArgs`, the `00_GRAMMAR.md` §9.6 resolution of a call's record-base argument from
SURFACE to PHYSICAL. `scripts/EmitQppmExamples.lean` called bare `parseFile`, so for every program
whose top-level call passes a record base, the artifact on the right was compiled from a
**different circuit** than the one `prog_def` binds. Measured by
`scripts/DiffCompiledArtifact.lean`, which walks both terms and names each divergence:

| unit | call | argument | artifact held | resolved circuit holds |
|---|---|---|---|---|
| `30_MeasAdder` | `gidneyAddMeasured` | `cb` | `0` | `3*n` |
| `40_Lookup` | `unaryQROMCoh` | `cb` | `0` | `ctlW + 1` |
| `80_CainXu2026` | `cxModExp`, `cxExpMeasure` | `cb` | `0` | `dim`, … |
| `ex_MeasAdder` | `gidneyAddMeasured` | `cb` | `0` | `3*n` |

Every one is the callee's declared `q:` width — exactly what §9.6 says the elaborator adds.

**⚠⚠ IT WAS NOT A `railNorm` GAP**, and `railNorm` being DJ-shaped was the wrong suspect. The
differ reports the two terms with identical leaf counts, identical `.app` spines and identical
constructor histograms; the whole divergence is ONE `GExpr` inside ONE `.call`. A normalisation
cannot be missing when nothing about the shape differs.

**★ AND IT WAS INVISIBLE ON EXACTLY THE TWO FILES THAT HAD THEOREMS.** `10_DJ` and `20_Grover`
pass no record base at all, so `rebaseRecArgs` is the identity on them and they were never
affected. The defect lived precisely where nothing looked — which is why the sweep is over the
whole corpus and not over the units named in a handoff.

**⚠⚠ THE ARTIFACT COULD NOT HAVE RESOLVED IT LATER.** A `.qppm` gadget header is
`gadget name(params):` with NO `[q: …, c: …]` widths (`Render.lean`: *"a library has no width"*),
so `recBaseTable` is not computable on that rail. A surface base written into a `.qppm` is
UNRECOVERABLE — which is what makes this a defect in the artifact, not a difference of convention
between the two rails.

⇒ Fixed at the emitter (one `resolveRecArgs` application), the four artifacts re-emitted, and the
two refuted equations now hold. Each is pinned **at the value** as well as at the equation, in
`MeasAdder/` and `Lookup/` §2 — because an equation between two things that moved together is not
evidence that either is right.

---

## ⚠ What is still outstanding — the three the sweep did not close

`scripts/DiffCompiledArtifact.lean` runs all fifteen units. Twelve satisfy the equation (four of
them vacuously, as above — the differ labels them rather than counting them). Three do not, for
three DIFFERENT reasons, and they must not be lumped together:

* **`60_GE2021` — `parseChecked` REFUSES THE SOURCE.** `gadget gExpWindowRead`: *"`when
  c[recBase+u]:` reads a slot no `measure` writes"*. ⚠⚠ THE EMITTER SHIPPED AN ARTIFACT ANYWAY,
  because `parseFile` does not run `checkFile` — so the wrong door was also emitting artifacts
  from `.prog` files the checker rejects. That is a second consequence of the same defect and it
  is NOT fixed by the `resolveRecArgs` line: it needs the source repaired.
* **`70_Gidney2025` — STALE, and neither parse matches.** The artifact carries the free name `cb`
  where BOTH parses of the current source carry `top`; that is drift from an older `.prog`, not
  the record-base defect. ⚠ NOT re-emitted: `70_Gidney2025.prog` is dirty against HEAD, so
  re-emitting would bake another lane's half-finished edit into a derived artifact — the hazard
  `EmitQppmExamples.lean`'s own docstring names.
* **`ex_Lookup` — the record-base defect, but its source is dirty too.** Same one-argument
  signature as the four that were fixed; left for whoever owns that lane to re-emit.

⇒ These three are a re-emission and a source repair, not a theory question.
