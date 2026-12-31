# `.prog` → `.qppm`: the pass chain

[Documentation guide](../README.md) · [Compiler](../../compiler/README.md) ·
[Lean side](../../FormalRV/Descent/README.md) · [Pass proofs](../../FormalRV/Descent/Passes/README.md) ·
[`.qppm` → `.qec`](QPPM_TO_QEC_PASSES.md) · [`.prog` grammar](../../FormalRV/QParamSpec/QParam/GRAMMAR.md)

The first compiler stage turns a circuit program (`.prog`) into a program of Pauli-product measurements
(`.qppm`): gates become Pauli rotations, rotations become measurements on prepared `|Y+>` and `|T>` states, and
corrections become Pauli frames. Loops, branches and calls stay. The stage is a chain of passes with one job
each. The passes that carry the quantum content are written twice, in OCaml and in Lean, and the Lean form is
proved. This document gives the chain, the rules of each pass, the options, and what the theorems say.

## 1. The commands

| Command | What it compiles |
|---|---|
| `prepare_qppm --source input.prog -o output.qppm` | One source with the default rules. No specification of logical errors is printed. |
| `qppmc progc [--check\|--write\|--out DIR] [--ccz] [--ccx] [--accx] [UNIT…]` (`bin/main.ml`) | Units of the corpus, each with the Toffoli form of the table in §4. `--check` compares with the stored artifact line by line. |
| `prepare_mapped_qppm SOURCE.prog [option] -o OUTPUT.qppm` (`analysis/system_sensitivity`) | One source whose calls may have non-affine placements, with a Toffoli form chosen on the command line. |
| `prog_passes check\|wf\|recsort\|dump` | The checks of the chain, the diagnostics of P1, and every intermediate program as text. |

A command writes a file only if the whole program compiles and the result parses again. A compile certifies
neither meaning nor resources.

## 2. The chain

| Pass | Job | OCaml (`compiler/lib/prog_to_qppm/`) | Lean (`FormalRV/Descent/Passes/`) |
|---|---|---|---|
| P0 load | Reads the file with those it uses, and parses | `prog_load.ml`, `lib/syntax/prog_{lexer,parser,blocks}.ml` | The `.prog` reader of `QParamSpec` |
| P1 check | Refuses an ill-formed source | `prog_check.ml` | None; admission is proved instead (§5) |
| P2b control | Copies a gadget for each control over it and each placement that is not a shift | `gadget_copy.ml`, `ctrl_elim.ml` | `P2b/`, `P2bContract/`: `ctrlElim_sound`, for `ctrl_elim.ml` |
| P2a bases | Gives each gadget its own record base | `progc.ml` (`resolve_bases`, `resolve_rec_args`) | The `.prog` reader |
| P2c reversal | Writes out reversed calls | `reversal.ml` | The `.prog` reader |
| P3 dictionary | Gates to Pauli rotations, grouped in runs | `pass_dict.ml` | `Rules`: `dict_iff`, `dict_gate` |
| P4 merge | Merges Clifford rotations inside a run | `pass_merge.ml` | `QParamPPM/RotMergeSoundness`: `mergeCliffords_denoteSeq` |
| P5 select | One template per rotation | `pass_select.ml` | `Rules`: `select_iff`; the capsules of `Observable/` |
| P6 allocate | Ancilla sites and records for each template | `pass_alloc.ml` | `Allocation`: `Alloc.fits`; `AllocFunction`: `alloc_sound`, `compile_no_reuse` |
| P7 count | The `resource` rows | `ppmc.ml` (`counts_with`), `noise_count.ml` | `Noise/NoiseRender`: `renderLin_sound`, for the error counts |
| P8 emit | Carries the specification over and prints | `progc.ml` (`assemble`) | `SpecText`: `transportRow`, checked per artifact |

`Passes.to_ppm` is the composition of P3 to P6 and runs on every body. Between P3 and P6 the control structure
does not change, so the intermediate programs share one skeleton (`pass_ir.ml`) with different leaves: runs of
rotations after P3 and P4, lists of templates after P5. P4 and P5 rewrite leaves only.

A *run* is a longest straight-line sequence of rotations. Measurements, guards, branches, loops, placements and
calls end a run. No rotation moves across the end of a run.

## 3. The passes

### 3.1 P1: well-formedness

P1 exists because later passes would accept these mistakes silently: an unbound name evaluates to 0, a call of
an undefined gadget costs nothing, and `CX(i, i)` would tell P4 that `i ≠ i`. An error refuses the program, with
every error named. An obligation is a condition for the specification or the proof to establish.

| Rule | Refuses |
|---|---|
| `W-Expr` | An unbound variable, an undeclared array |
| `W-Gate` | A gate with two equal operands. Two symbolic operands give the obligation `a != b`. |
| `W-Loop` | A loop binder in its own lower bound. Shadowing is a warning. |
| `W-Call` | An undefined gadget, a wrong number of arguments, a table that has not one entry for each wire of the gadget |
| `W-Ctrl` | A control over a measurement or a guarded body; a control that is an operand of its body |
| `W-Unit` | A gadget or formal declared twice, a reserved name (`!…`, `#…`, `rv_…`, `__…`) |
| `W-Band` | A wire or a record slot outside the declared `q: W` or `c: K` at every size (`Register_range.outside`) |
| `W-Once` | A record slot written twice: two writes in sequence, or a slot that does not depend on the variable of a loop of at least two trips |
| `R-Use`, `R-None`, `R-One`, `R-All` | A gadget with a record in a fixed slot, with two record-base formals, or with a record index that is not relative to its base |
| `C-Slot`, `C-Outer`, `C-Gate` | For the units with reserved slots (P2b): a control slot that names one wire twice, lies outside the register, or meets a body wire |

P1 runs again on the output of P2 (`check_elaborated`). A message begins with the file and the line of the statement,
or of the unit that it is about.

### 3.2 P2: elaboration

- **P2b: controls and placements** (`gadget_copy.ml`), first. A gadget that is called under a control, or at a placement
  that is not a shift, is copied: the copy has the wires of the caller in its body and takes what it needs as formals,
  the control wire, the numbers of the placement and the first scratch wire. Under a control, `X` becomes `CX`, `CX`
  becomes `CCX`, `CCX` becomes three Toffolis through a scratch wire, `H` becomes two conjugations around a controlled
  phase, and a control inside becomes the conjunction of the two on a scratch wire. A controlled `Rz` stays, because P3
  has a rule for it. The scratch wires are added to the register of the program, above its own, and end in `|0⟩`.
- **P2a: records.** `c[r + k]` in a gadget is relative to the formal `r` that P1 finds to be the record base. The
  program passes the base of its own record register there.
- **P2c: inverses** (`reversal.ml`). `uncompute g` becomes a call to `!rev!g`, whose body is the inverse of the body of
  `g`, exact up to a global phase: the inverse of `Rz` is the same `Rz` between two `X`.

The Shor example has scratch wires in its own registers, at places that its proof fixes, and is compiled with these
(`ctrl_elim.ml`; `Progc.reserves_slots`). `ctrlElim_sound` (`P2bContract/ProgramMain`) proves for them that the
eliminated program and the program as written have equal channels on every state in which the added wires are clean. Its
hypotheses about slots and wires are decidable at a parameter point. `shor_artifact_means_source`
(`Examples/Shor/SourceContract.lean`) is the instance.

P2 refuses the inverse of a gadget that measures, and a gadget that calls itself under a control or at a placement that
is not a shift. The random programs of `compiler/test/fuzz` run through every rule here, before and after compilation.

### 3.3 P3: the gate dictionary

A rotation `(s, e, P)` is `exp(∓iπ/2^e · P)` on a Pauli product `P`, with sign `s`. `Rz(q, k)` is the negative
rotation about `Z_q` at depth `k + 1`.

| Gate | Rotations |
|---|---|
| `X(q)` | `(+, 1, X_q)` |
| `H(q)` | `(+, 2, Z_q)`, `(+, 2, X_q)`, `(+, 2, Z_q)` |
| `CX(c, t)` | `(+, 2, Z_c X_t)`, `(−, 2, Z_c)`, `(−, 2, X_t)` |
| `CCX(a, b, t)` | `H(t)`, then `ccz(a, b, t)`, then `H(t)` |
| `ccz(a, b, c)` | Seven at depth 3: `+Z_a`, `+Z_b`, `+Z_c`, `−Z_a Z_b`, `−Z_a Z_c`, `−Z_b Z_c`, `+Z_a Z_b Z_c` |
| `Rz(q, k)` | `(−, k+1, Z_q)` |
| `ctrl a: Rz(b, k)` | `(−, k+2, Z_a)`, `(−, k+2, Z_b)`, `(+, k+2, Z_a Z_b)` |

Each gate also records that its operands are distinct, which P4 uses. `dict_gate` links the rule to the source
gate; each row is a matrix identity up to a global phase. A control over anything else is refused here; P2b has
removed those that it can.

### 3.4 P4: the Clifford merge

Inside a run, at depth 2 and then at depth 1:

- two equal rotations at depth `e` become one at depth `e − 1`;
- two opposite rotations cancel;
- a rotation may pass another one only if the two products are known to commute.

The commutation test has three answers. Whether two symbolic wires are equal may be unknown; the answer is then
"unknown", and an unknown pair blocks the move. Depth 3 is never merged, because that would change the T count.
`mergeCliffords_denoteSeq` proves that the product of the run is unchanged, when the recorded distinctness facts
hold at the parameter point.

### 3.5 P5: selection

| Rotation | Template | Ancillas | Records |
|---|---|---|---|
| depth 0 | Nothing (global phase) | 0 | 0 |
| depth 1 | A Pauli frame | 0 | 0 |
| depth 2 | `\|Y+>` teleportation | 1 | 2 |
| depth 3 | `\|T>` injection with a guarded quarter rotation; a negative one has a second quarter | 3 | 4, or 6 if negative |
| depth 4 and more, or a symbolic depth | A synthesis request `ppmrot`, with error `synthEps[e]` | In its own band | In its own band |

The depth is decided by its value: `k + 1` with `k = 1` is depth 2. The optional rules of §4 select a template
for a whole Toffoli.

The contract of a template does not depend on its place: on fresh clean sites it realizes its rotation and
leaves the rest of its sites as junk. The Clifford and T templates are exact, and a synthesis request is exact
up to the policy of §6.

### 3.6 P6: allocation

P6 is the only pass that creates a resource index. It carries a cursor: the next free ancilla site and the next
free record.

| Item | Rule |
|---|---|
| Block of templates | Each template takes the sites after the one before it. |
| Guard, placement | The body starts at the cursor and hands its cursor on. |
| Branch | Both arms start at the cursor; the widths of both arms are added. |
| Call | The callee has its own sites; the cursor does not move. |
| Loop | The body is laid out at `cursor + (v − lo) · W`, where `W` bounds the use of one trip. |
| Record parity | One record for the parity, then the guarded body ([RECORD_PARITY_GUARD.md](RECORD_PARITY_GUARD.md)). |

`Alloc.fits` and `compile_no_reuse` prove the allocation theorem: in every execution, no ancilla site is
prepared twice and no record is written twice. `boundOver_spec` (`Interval`) proves that the pitch `W` bounds
every trip. This theorem is what lets the templates compose, since each one leaves junk on its own sites.

P6 refuses a loop whose lower bound names its binder, a binder that occurs in the cursor, and a trip width for
which no bound over the range is known.

### 3.7 P7 and P8: counts and specification

P7 adds to each unit a row `resource { meas: …, frame: …, magicT: …, synthEps: … }`. The program row also states
what kind of number this is: `exact`, `upper` (a guard or a branch was charged in full), `lower-bound` (a
recursion was cut), `unknown` (both), or `library-no-entry-point`.

P8 copies every specification block of the source. With an error bound `E`, the assertion and the outcomes
become

```
ensures   A  within ||Tr_anc(.)||_1 <= E
outcomes  Pr[ P ] ≥ q - E
```

where `≤ q` becomes `≤ q + E` and `= q` becomes both bounds; `≠` is refused. `prepare_qppm` prints the
older form `within ||.|| <= E` and no logical-error term.

The Lean command `#spec_text_transport` (`SpecText`) checks for a stored artifact that every row is the source
row changed in this way.

### Example

The primer's [`kickbackCX`](../../FormalRV/Examples/Primer/primer.prog/kickbackCX.prog):

```
gadget kickbackCX[q: max(ctl, tgt) + 1](ctl, tgt):
  CX(ctl, tgt)
```

P3 gives the three rotations of `CX`. P4 changes nothing. P5 selects three `|Y+>` teleportations. P6 gives
them the sites 0, 1, 2 and the records 0 to 5. The
[output](../../FormalRV/Examples/Primer/primer.qppm/kickbackCX.qppm) ends with the negative rotation about
`X_t`:

```
  prepare |Y+> -> anc[2]
  measure X q[tgt] Z anc[2] -> m[4]
  measure X anc[2] -> m[5]
  when m[4]:
    frame X q[tgt]
  when m[5]:
    frame X q[tgt]
  frame X q[tgt]
```

Its specification has the assertion of the source, `(-1)^v * ( |v⟩_q[ctl] ⊗ |−⟩_q[tgt] )`, with the bound of
the logical errors, and the row `resource { meas: 6, frame: 8, magicT: 0, synthEps: 0 }`.

## 4. Options

The default is one injection per T rotation. The options below replace the seven injections of a Toffoli, or
change the source before P3. The rules `S-…` are in [CCZ_SELECTION_PASS.md](CCZ_SELECTION_PASS.md).

| Option | Command | What it does | Refuses, or does not check |
|---|---|---|---|
| `--ccz` | `qppmc progc` | `S-CCZ`: the seven rotations of `ccz` through one `\|CCZ>` | Leaves a window whose wires are not known to be distinct |
| `--ccx` | `qppmc progc`, `prepare_mapped_qppm` | `S-CCX`: a whole Toffoli through one `\|CCZ>` | Leaves a Toffoli whose window P4 has opened |
| `--ccx-open` | `prepare_mapped_qppm` | Also the open window (`S-CCX-OPEN`) | |
| `--accx` | `qppmc progc` | `S-ACCX`: a whole Toffoli through one `\|AutoCCZ>` | Wins over `--ccx`; leaves an open window |
| `--accx-open` | `prepare_mapped_qppm` | Also the open window (`S-ACCX-OPEN`) | |
| `--and-open` | `prepare_mapped_qppm` | `S-AND`: a Toffoli as an AND into a clean target, with products of Z letters only | Does not check that the target is `\|0>` |
| `--jones` | `prepare_mapped_qppm` | Jones's four-T Toffoli (`jones_toffoli.ml`) | Exclusive with the forms above; refuses a source gadget with the helper's name |
| `--pbc` | `prepare_mapped_qppm` | Moves Clifford frames through the program ([CLIFFORD_FRAME_PBC.md](CLIFFORD_FRAME_PBC.md)) | Needs `--jones` |

`Progc.uses_tof` fixes the form of the corpus units: `CainXu2026` uses `S-CCX` with open windows, `GE2021` and
`Gidney2025` use `S-ACCX` with open windows, and every other unit uses none. `prepare_qppm` does not read this
table.

**Non-affine placements.** The chain places a call by a shift. `prepare_mapped_qppm` first inlines each call
whose placement is another arithmetic map (`map_inline.ml`). It refuses a placement given by a table and an
unbounded recursion. The Lean mirror is `MapInline/`; `mapInline_gAt` proves that every command of the inlined
source is one of the source.

## 5. What is proved

Lean gives a `.qppm` program a channel at each parameter point (`groundDenote`), for a machine layout with a
data region, fresh ancillas and fresh records. The end-to-end theorems compare it with the channel of the
source.

| Theorem | Covers |
|---|---|
| `ground_endpoint` (`Ground/GroundEndpoint`) | A body without calls and synthesis requests; exact |
| `ground_endpoint_calls`, `ground_endpoint_synth` (`Ground/GroundProgram`) | Calls; synthesis under any certified policy |
| `ground_endpoint_mixed` (`Ground/GroundMixed`) | Runs that mix exact templates and synthesis requests |
| `ground_endpoint_ct`, `ground_endpoint_mixed_ct` | The same under the Clifford+T policy, with no synthesis hypothesis |
| `endpoint_spec` (`Ground/GroundSpec`) | The specification of the source holds of the artifact, within the error |

The relation is an *observable capsule* (`OCapsule`): on inputs clean on the fresh sites, no observable on the
data tells the two channels apart by more than `ε`, and `ε` is the sum of the errors of the synthesis requests.
Guards need no extra care, because the errors are measured on data observables and add.

`TraceNormRow` (`TraceNormSpec`) is the meaning of the printed row, and `dClose_iff_traceNormLe` (`TraceNorm`)
shows that the two forms of the bound are equivalent. There is no factor for the dimension.

To use these theorems for one artifact, three facts are needed.

| Fact | How it is established |
|---|---|
| The stored artifact is the output of the Lean chain | A kernel equation, `program_is_the_compilation` and `gadgets_are_the_compilation`, in the `ArtifactIsTheCompilation` module of the audit or example. A pin states the same options as the OCaml compile. |
| The source is admitted: gates on distinct data wires, records in range, calls admitted | At one point by evaluation (`admitLB`). At every point by contracts: each gadget has a precondition, `callK_admit` (`Admit/AdmitContract`) closes calls, and each body gives linear obligations. |
| No callee reads as a global a name that its caller binds | `gadgetsOKB`, a computation over the library (`NoCapture`) |

`dj_artifact_means_source` (`Examples/DJ/GroundEndpoint.lean`) is the whole argument for a small program at
one point. `artifact_meets_printed_spec` (`Semantic/Compilation/PrintedSpec.lean` of the audits of
GidneyEkera2021, CainXu2026 and Gidney2025) is the theorem about a printed program row. The hypotheses that
remain for a paper are in the `Semantic/Compilation/README.md` of its audit.

## 6. The Clifford+T policy

A rotation at depth 4 or more is a request. `ctPolicy` (`CliffordT/CliffordTPolicy`) answers it.

| Depth `e` | Realization | Error (`ctDepthEps`) |
|---|---|---|
| 0 to 3 | The exact template | 0 |
| 4 to 32 | A Clifford+T word found by `gridsynth`, for each sign | At most `10⁻⁹`, a certified bound per word |
| above 32 | Nothing: the rotation is dropped | `2x(x + 1)` with `x = π/2^e` |

The words and their bounds are data in `CliffordT/CliffordTCerts.lean`. The kernel evaluates each word in exact
arithmetic and checks its bound (`ct_cert_checked`), so the program that found the words is not trusted.
`ctEps_le` gives the uniform bound `2·10⁻⁹` per request. The error is a bound on data observables, and errors of
several requests add.

The number of requests is computed before the program is unfolded: `countOf_sound` and `reqOf_sound` (`Budget/`)
bound the budget by an expression in the parameters. The context of a row binds `synthEps[d]`, and the theorems
ask that it is at least the certified error at depth `d`. In a windowed readout of an exponent of a few thousand
bits, almost all requests are deeper than 32 and are dropped, so the depth-dependent bound is much smaller than
the uniform one.

[`scripts/cliffordt/`](../../scripts/cliffordt/README.md) generates the words and checks them numerically by
means that are independent of the proof: matrices at high precision, simulation of compiled circuits, and
mutated circuits that the simulation must reject.

### Logical errors on every row

`qppmc progc` and `prepare_mapped_qppm` print a `noise` block and a logical-error term in every specification
row:

```
noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
        prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
        idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
        frame                      : Φ~ = Φ
        N_L = 0
        N_T = 0
        N_I = V
        NL_kickbackCX(ctl, tgt) = 9
        NT_kickbackCX(ctl, tgt) = 0
```

(from the [primer](../../FormalRV/Examples/Primer/primer.qppm/primer.qppm), a library without a program body).
A row of gadget `g` then reads

```
ensures   A  within ||Tr_anc(.)||_1 <= E_g + 2 * (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)
outcomes  Pr[ P ] ≥ q - E_g - (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)
```

- `NL_g` counts logical measurements and `|Y+>` preparations, and `NT_g` counts magic states. A guarded body is
  counted in full. A synthesis request of depth `d` counts `synthBits[d]` and `tSynth[d]`. `renderLin_sound`
  proves that the printed expression is at least the count of the unfolded program.
- `N_I` is the free quantity `V`, because a `.qppm` has no time. The schedule bounds it.
- The model of the errors is in [LOGICAL_NOISE_LOCATIONS.md](LOGICAL_NOISE_LOCATIONS.md). The theorem that adds
  them is `LocatedAs.close` (`Noise/LocatedNoise`).
- `gadget_row_located` (`GadgetRow`) proves the row of a compiled gadget from the row of its source, when the
  call is admitted and fits. The source row is a hypothesis: the audits prove it in this strength for few
  gadgets.
- The kernel compares the printed block with Lean's own rendering of the parsed artifact, so an error in the
  OCaml counter fails a proof and cannot loosen a bound.

## 7. Limits

1. P1 has no Lean counterpart. Its obligations `a != b` are printed by `prog_passes wf`, not discharged.
2. The theorems start from the parsed source and end at the parsed artifact. The two readers are trusted.
3. `ppm_ssa.ml` checks the allocation theorem on ground programs. It is a test of the OCaml, not a proof.
4. The rows `resource { … }` of P7 are proved for the examples that say so, not by the chain.
5. The certified words end at depth 32. A symbolic depth is a request, whatever its value.
6. The copies of P2b (`gadget_copy.ml`) and the inverse of a rotation in P2c have no Lean theorem. Random programs
   test them (`compiler/test/fuzz`). The theorem is about the reserved slots of the Shor examples, which come from a
   fixed table (`Ctrl_elim.slots`); P1 checks a table entry and does not choose one.

## 8. Checks

```sh
cd compiler && dune test                              # among others test/frontend and test/fuzz: corner cases and
                                                      # random programs, run before and after compilation
compiler/_build/default/bin/main.exe progc --check    # every corpus unit against its stored artifact
compiler/_build/default/bin/prog_passes.exe check     # runs are maximal, artifacts are line-identical
lake build FormalRV.Descent.Passes.Ground.GroundSpec  # the endpoint and its specification form
lake build FormalRV.Targets.All                       # the pins and the audits' theorems
```

`progc`, `prog_passes` and `prepare_mapped_qppm` print every index in a verified normal form and need the
normalizer `nexpr_canon` (`lake build nexpr_canon`). `prepare_qppm` does not use it, so its output can hold an
index such as `c[1+0]`.
