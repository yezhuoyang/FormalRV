# Handoff — close the remaining QUANTUM gaps in `Gidney2025Direct.lean`

## Scope (owner-set, non-negotiable)

This layer expresses the **parametric quantum circuit** of Gidney 2025 (arXiv 2505.15917).

- **OUT of scope, never a gap:** classical post-processing — lattice/CVP recovery of the short
  discrete log, factor extraction, multi-shot aggregation, post-selection. A previous session
  built `Gidney2025Shor.lean` for this; it was deleted. Do not rebuild it.
- **IN scope:** classical *feedforward inside the circuit* — `cif`, deferred measurement, and the
  adaptive angles of the semiclassical QFT are quantum-circuit syntax.

"Full Shor" here = the full quantum circuit from |0…0⟩: input superposition → modular
exponentiation → frequency-basis readout, every wire and gate parametric.

## State of the object

`FormalRV/Shor/Program/Gidney2025Direct.lean` (~2760 lines, **63 `#guard`, 0 theorems**).
Build: `LEAN_NUM_THREADS=2 lake build FormalRV.Shor.Program.Gidney2025Direct` — **~20 minutes**.

**What holds** (adversarially audited 2026-07-28, 7 lenses; do not re-litigate):
- `gApproxModexp` is a statement-for-statement transcription of the paper's shipped
  `Library/2505.15917/source/assets/gen/detailed_example_code.py` (354 lines). All seven functions
  match in order.
- The circuit is genuinely parametric (`|P|`, `m`, windows, `D`, `ell`, `f` are `GExpr`s), with
  band disjointness checked on a grid including the real RSA-2048 tuple.
- The AST cost walk is real: six per-prime numbers reproduce from the walk at `rsaD`.
- The keystone modular adder is gate-for-gate `GidneyModAddReg.gidneyModAddRegMeasured`.

**Load-bearing observation:** every defect ever found in this file is in code that was *assembled
by analogy*; the *transcribed* half has held under four audits. Prefer transcription.

## The four gaps

### G1 — X-basis measurement (faithfulness, highest confidence of being wrong)
Every `mx_rz` / `del_measure_x` in the python is transcribed as Z-basis `Circ.mz`
(measure-and-reset). `main.tex:1289-1291` is explicit these are **X-basis**.
Sites: `Gidney2025Direct.lean` lines 588, 696, 735, 737, 763, 772, 828, 835, 904, 906, 1039.
**Reuse, do not invent:** `ge2021Unlookup` (`GidneyPrograms.lean:574-600`) is the paper-faithful
X-basis measurement-based uncompute with the outcome-conditioned phase fixup, already in this
repo and currently unused here. `GidneyPrograms.lean:1792` has its structural guard to copy.
Note `GidneyPrograms.lean:1768-1772` calls Z-basis-in-this-position fatal.

### G2 — Ekerå–Håstad two-base structure
Single base `gBase = 2` (`Gidney2025Vocab.lean:184`); there is no `h = g^(N-1)`, so the `g^x · h^y`
structure of `main.tex:835` is absent. The register split is 50/50 (`("mx", m - m/2), ("my", m/2)`
in `layoutD`) where `main.tex:830-831` requires 1152/128 at RSA-2048.
This is mostly a **residue-DATA** change: a second `dTable` for `h`, and `gOnePrime` driving both.
See `Gidney2025Vocab.lean` `dTableOf` / `rootTableOf`.

### G3 — Adaptive angles (a genuine LANGUAGE gap, and the most interesting one)
`("QftC", fun k => (k * 2654435761) % 1048576)` (`Gidney2025Direct.lean:560`) is a Knuth hash
standing in for the merged-rotation constants, consumed at line 965. It has the **wrong arity**:
an adaptive angle is a function of `(k, measurement record)`, and `GExpr.eval` is pure over
`(VarEnv, ArrEnv)` with no classical-slot reader — so **no `ArrEnv` instantiation can ever supply
it.** `main.tex:1598-1615` is the target: `n-1` merged rotations with adaptively determined angles.
Design note: threading classical state into `GExpr.eval` is invasive (it is used everywhere).
A `Circ`-level node — "add the classical register at `src` into the quantum register at `dst`" —
is the cheaper cut: it needs one `runAt` arm, one `cost?` arm (= adder cost), and leaves `GExpr`
untouched. Decide deliberately and say why in the file.

### G4 — Two vacuous guards, and one register nobody reads
- The flagship end-to-end guard and the unloop3 circuit-vs-model guard both read `Q_dlog` /
  `Q_helper`, which `mzDescending` forces to 0 **unconditionally** — a program doing no table
  arithmetic passes them. So §0's "all six functions have circuit == model" is **5 of 6**.
- **`Q_result` is never read after `gApproxModexp` or `gShor` by any guard.** Add that read,
  against a model composed from this file's own already-verified `pyLoop*` functions. Expect it
  to FAIL at first — that is the point; diagnose rather than weaken the model.

## The DSL has four silent-failure modes — obligations already exist, keep them green

Every lookup in `GateLang` is total, so a wiring mistake changes meaning while value guards pass:

| mode | mechanism | what it cost us |
|---|---|---|
| 1 | unbound **variable** → `GExpr.eval` `.getD 0` | vent read band 0 |
| 2 | unbound **array** → `.idx` returns `0` | loop2/unloop2 ran at modulus 0 = identities |
| 3 | wrong **arity** → `Circ.call` zips, TRUNCATING | guards silently dropped args |
| 4 | **unused param** → nothing checks it | `ventC` dead; readout never touched the gradient |

Guards `MODE 1`–`MODE 4` are at `Gidney2025Direct.lean:2720-2755` and run over the **top-level**
defs too (`gOnePrime` is not a `GadgetDef`). MODE 4 has a documented allowlist for params whose
deadness is *forced* by the DSL — adding to it requires stating why in the same commit.

## Method (this is where the previous session lost its time)

1. **Read the reference end to end before writing anything.** The python for circuit structure;
   `main.tex` for anything the python does not contain (the readout).
2. **Survey the repo for the object first.** `ge2021Unlookup`, `GidneyModAddReg`,
   `Gidney2025Paper`'s fixtures all exist. Note the trap: `Gidney2025Paper.lean:567` binds `"Pf"`
   to a fixture `[7,11,13,17]`, which silently poisoned this file's driver for months.
3. **Fix the defect CLASS, not the instance.** Modes 2 and 4 above were sitting in plain sight
   after mode 1 was found and patched instance-by-instance.
4. **Every guard needs an oracle independent of the code.** A guard bound to the code's own
   encoding cannot fail. Two were removed for this: `t == 159` against a body that literally
   emitted 159 `Rz`, and "readout adds zero rotations" against a stub that had none.
5. **Sweep, don't test one pair.** A single `ventOff` pair coincided and "failed" a correct
   circuit. Assert `parameter ↦ circuit` is non-constant.
6. **Phases are invisible to `runOn`** (no amplitudes; `H`/`Rz` are the identity). For anything
   phase-only, guard the **emitted gates** — count, target wires, controlling slots — plus a
   negative control. §6 of the file has the template.
7. **Use the Lean LSP tools** (`lean_diagnostic_messages`, `lean_multi_attempt`, `lean_run_code`)
   for feedback. A 20-minute `lake build` per one-line syntax error is the single biggest
   avoidable cost. Batch edits; build once.
8. **When scripting edits, anchor and assert the replacement count.** Two gadgets in this file
   have byte-identical `params` lines; an unanchored replace hit the wrong one and produced a
   false "FIXED" report.
9. **Verify the edit landed before reporting it.** Prefer a guard that proves the new parameter
   is load-bearing over reading the diff.

## Definition of done

- All four gaps closed or explicitly, precisely scoped as open in the file header.
- `MODE 1`–`4` green; no new allowlist entries without a stated reason.
- `Q_result` read end-to-end against a `pyLoop*`-composed model.
- No guard that cannot fail. No claim in a docstring that a guard does not establish.
- Header updated: it currently carries a `⚠⚠⚠ VERDICT` block — keep it honest, do not delete it.
