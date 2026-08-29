# PLAN — migrating GE2021, Gidney 2025, QCLA and the lowered stack onto the new logic-level syntax

**Scope.** The owner's five rules — declared qubit width, declared classical width, mandatory
`@map` on every call, only `if` (compile-time) / `when` (run-time), and pretty-printing at every
level — applied to the two parametric Gidney programs, the QCLA/Cain–Xu sibling, and the lowered
programs.

**Bottom line.** Rules 1, 2 and 4 are cheap and **term-preserving**. Rule 3 is the whole project:
it is *unsatisfiable* for both Gidney programs as written. Rule 5 is currently *unrecoverable* —
the three scripts that print the top-level programs do not build. And **the tree is red right now**,
as direct fallout of the syntax change.

So: **QCLA first** (the only mechanically portable target), **GE2021/Gidney last**, and the first
term-changing step is Phase 5 — not earlier.

---

## 0. Measured baseline — the tree is RED at `ba9258b3`

`lake build` fails in two places, both caused by the logic-level change:

| module | error | consequence |
|---|---|---|
| `FormalRV/System/ShorToQec.lean:65` | `lowerG : GExpr → IdxExpr` has no `.ifLt` arm — `GExpr.ifLt` was added by `2707ddde` for multi-band wire maps (`GateLang.lean:71`) | **7 theorems fall to `sorryAx`**: `lower_shorProgram`, `control_becomes_exponent_wire`, `lowered_bounds_are_faithful`, `shorQec_is_not_skip`, `lowered_toffoli_costs`, `lowered_extractionOK`, `lowerG_discards_mod` |
| `FormalRV/Shor/Program/GidneyWeld.lean` | 7 `Expression` errors at `:328,332,336,348,452,457,463` | blocks `scripts/EmitGidneyPrograms.lean` and `scripts/print_ge2021.lean` from running at all |

⚠ **The `ifLt` silent-drop hazard.** `ifLt` is handled in only 10 files. `ShorToQec.lowerG` already
sends `div`/`mod`/`idx` to `.lit 0` as a documented lossy arm — "fixing" the build with
`| .ifLt _ _ _ _ => .lit 0` would **silently discard band selection at the QEC lowering**. Three
further `GExpr` recursions compile only because they have catch-alls and must be audited:
`Descent/PushEmbed.lean:83`, `ProgramAdapters/SignedCallSiteTransport.lean:64`,
`ProgramAdapters/VanillaManifest.lean:47`.

**Nothing else in this plan starts until the baseline is green and `ifLt` is handled deliberately
at every site.**

---

## 1. The one hard blocker — rule 3 is unsatisfiable as written

```lean
Circ.mz     q     = measure q q   ⨾ cif q   (X q)     -- GateLang.lean:491
Circ.mzInto q rec = measure q rec ⨾ cif rec (X q)     -- GateLang.lean:522  ← the fix, already written
```

`mz` writes the outcome onto **the measured qubit's own wire**. The grammar resolves a program's
`c[k]` to `qubits + k` (`FormalRV/QParamSpec/Parser.lean:675-682`) — records sit immediately above the data
band, disjoint by construction — so `c[k]` can never equal a data wire. A faithful transcription of
`mz q` has nowhere to put the slot index.

**`Circ.mz` is inexpressible in the new grammar.** That is not a parser gap to widen; `mzInto` is
the corrected form and the repo already migrated 10 of 19 frozen sites to it on 2026-08-18/19.

Measured `mz`-family sites in the migration targets:

| file | sites | frozen? |
|---|---:|---|
| `GE2021Paper.lean` | 1 (program level, `:1291`) | no |
| `Gidney2025Direct.lean` | 5 | no |
| `Gidney2025Vocab.lean` | 7 | no |
| `GidneyPrograms.lean` | 13 | **yes** — 23 importing modules |
| `QCLA.lean` | **0** | — |

**QCLA has zero measurements.** That is why it is the pilot: it is the only target for which rule 3
is vacuously satisfied and the port is mechanical.

---

## 2. Decisions needed before any line is written

| # | Question | Recommendation | Why |
|---|---|---|---|
| **D1** | Does a FormalRV program become a `.prog` file? | **Yes, but only after the parser moves out of `FormalRV/QParamSpec/`.** | `Exercise` imports `FormalRV`, never the reverse, and `prog_def` hard-codes `readFile ("Exercise/" ++ p)` (`FromProg.lean:125`). Also Lake tracks *imports*, not file reads — a `.prog` edit replays a stale olean. At GE2021's fan-in that has no workaround. |
| **D2** | Shared/frozen gadgets: duplicate into each `.prog`, or add an `include`? | **Duplicate first.** The parser has **no include mechanism** (verified). | `Shor.prog` already inlines its whole tree. But fix `gadgetsAgree` first — it compares name/params/body only (`ProgramsQ.lean:47-51`), so three copies could declare three different `q:` and nothing would notice. |
| **D3** | How is the QCLA shadowing expressed? | **Keep environment composition in Lean.** `prog_env` the library; leave the shim as a Lean function. | `ge2021FullShorQCLA : Circ := GE2021Paper.ge2021FullShor` — *the same constant* (`GE2021QCLA.lean:109`). The entire 600→888 Toffoli / 901→917 wire argument rests on that identity. Two `.prog` files are two constants and the identity is gone. |
| **D4** | Does `when` need an `else:` branch? | **No — decide it shut and pin the refusal.** | Zero sites in any target need it. Widening `Circ.cif` invalidates every induction over it. |
| **D5** | **[OWNER]** Is `ge2021IdealQFTFullShor` in scope? | **Recommend yes**, same phase as GE2021. | A *fourth* GE2021-family program the brief didn't name — the coherent-QFT sibling that the four `ge2021_*.sysprog` listings, the CainXu LP crosscheck and the EH analysis ride on. Leaving it in Lean splits a two-program comparison across two source formats. |
| **D6** | **[OWNER]** Which Gidney 2025 program? | **`gShor`, and retire `gidney2025FullShor`.** | The only *printed* Gidney artifact dumps `gidney2025FullShor`, whose 7 gadgets are all dead relative to `gShor`. Migrating the printed one migrates dead code. |
| **D7** | **[OWNER]** Does rule 5 mean "printed", or "printed **and round-trips**"? | **Recommend "printed"**, with round-trip required only at `.prog` level. | A Lean `.sysprog` parser has never existed, and building one destroys the independence the FTQ-VM cross-check rests on. This is the difference between days and months. |
| **D8** | Record convention at program level | **Records above the whole machine; every in-gadget measurement takes an explicit `cb` base parameter.** | The parser makes a program's `c[k]` *equal* `(q: expression) + k`. GE2021's `recBase = 500` inside a 901-wire machine cannot be declared without moving the record wires. **This is the term-changing decision.** |
| **D9** | `.sysprog` dialect | **Freeze it.** Emit new declarations as `#` comments. | Nine Python modules and 26 listings depend on an anchored-regex parser that raises on anything else. |

---

## 3. Phases

Phases 0–4 are **term-preserving** — no `Circ` moves, no proof re-opens. **Phase 5 is where proofs
re-open.** That boundary is the plan's spine.

### Phase 0 — Green the baseline, repair docs and gates  ·  *2–3 days, 0 rebuild*
Fix `ShorToQec.lowerG` and `GidneyWeld`; audit all four `GExpr` recursions for `ifLt` (deliberate
arm, never a catch-all). Fix `LANGUAGE.md`, which is stale in ~13 places (§1.1 header keywords,
§3's "no second index" — both contradicted by the shipped `.prog` files). Fix
`scripts/check_one_grammar.py:41,47,48`, a **CI gate** that instructs authors to write three
constructs that are now hard parse errors. Widen the gate globs to `**/*.prog` **before** the parser
moves, or step one of the migration silently disables the gate.

### Phase 1 — Repair the surface toolchain  ·  *3–5 days, 38 modules*
- `Show.renderFile` corrupts `c:` on **all five shipped files** (prints `f.records` raw without
  `dropRecBaseE`), and `roundTrips` compares 5 of `ProgFile`'s 7 fields, which is why it is silent.
- **Refuse a block whose body parses to `Circ.skip`.** A one-space indentation slip escapes a loop,
  `checkFile` accepts, the census is unchanged, `roundTrips` is true, and the printer *reproduces
  the slip*. A factor-`n` resource error with a green build — and we are about to hand-transcribe
  ~200 gadget bodies. **Highest-value item in the plan.**
- Refuse duplicate gadget names, unbound variables, and `>1 @` per call.
- Pin decided/residual obligation counts in `ParserCheck` — rule 1 is otherwise enforced for only
  57 of 332 wire positions.

### Phase 2 — Move the parser, make `.prog` a real Lake input  ·  *3–5 days*
`FormalRV/QParamSpec/{Parser,Show,FromProg}.lean` → `FormalRV/QParam/Surface/`; `lakefile.toml` → `lakefile.lean`
with `.prog` `inputFile` targets; add `prog_decls` so a Lean theorem can *name* a declared width.

### Phase 3 — Rebuild the top-level printers; publish the placement ledger  ·  *2–3 days*
Delete the three broken emitters, re-emit through `Show.renderFile`, add a CI step that regenerates
and `git diff --exit-code`s every dump (both `PROGRAM_*_EXACT.txt` are stale). Ship
`check_placement_ledger.py` and rename the four `gc`-style helpers to `atId` — **state plainly that
migrating at parity takes the at-identity ledger from 57 to 415 call sites.** Rule 2 is being
satisfied *syntactically*; say so rather than implying the wiring became explicit.

### Phase 4 — **PILOT: `QCLA.prog`**  ·  *1–2 weeks, 10 modules (0.4%)*
29 gadgets, 48 explicit `@ id()`, 29 declared `q:`, `c: 0` everywhere, zero measurements. Ship with
`theorem qcla_gadgets_unchanged … := rfl` proving the file *is* the existing Lean env, term-exactly.
Plus the two cheap lowered headers (`QecProgS`, `QECProg`) — pure printer work, zero risk.

**Phase 4b (independent of the migration):** add a `Circ.footprint` containment `#guard` as a
mandatory acceptance criterion for any gadget substitution, and derive `fullAncBase` from
`Circ.wireBound` instead of the literal `901`. *Honest note: neither `q:` nor `@map` would have
caught the QCLA carry-in defect* — both adders occupy the same span; the divergence is in what is
*read*. Do not sell the syntax as the cure for it.

### Phase 5 — ⚠ **FIRST TERM-CHANGING STEP: the record convention**  ·  *3–5 weeks*
`Circ.mz q` → `Circ.mzInto q rec` with an explicit `cb` base threaded by the caller. Start at
`ProgramAdapters/GE2021/Readout/Bodies.lean` (one `rfl` anchor, one disjointness side condition) —
**not** on the frozen library. Then the frozen sites (`GidneyPrograms.lean`, 23 importers, batch
every touch into one edit), then GE2021's program-level `mz`, then Gidney's 12.

Two checker negotiations to expect: the semiclassical-QFT ladder (`for t < i: when c[t]:`) is
refused because slot comparison is syntactic — downgrade to a residual obligation when symbolic;
and Gidney's deliberate read of an unwritten slot needs an explicit `zero` literal.

**Gate:** the ~200 in-file `#guard`s in GE2021Paper (112) and Gidney2025Direct (88) fail loudly at
the definition site. **Plus** promote `.recycle_design/validate_gadgets_{channel,qft_modexp}.py`
into CI — they simulate the instantiated gadgets and are the *only* thing that catches a
count-preserving wire-index typo. Every other gate in this plan is structural.

### Phase 6 — `GE2021.prog`, `GE2021IdealQFT.prog`, `Gidney2025.prog`  ·  *3–4 weeks*
The circuit is 26% of `GE2021Paper.lean` (531 of 2079 lines) and 16% of `Gidney2025Direct.lean`.
Everything else stays in Lean and cannot move: `ArrEnv` tables (Nat→Nat functions), the `VarEnv`
layouts, the welds, 200 `#guard`s. Accept in writing the loss of 37 `GadgetDef.doc` strings and all
comments on re-print.

---

## 4. Risk register (top 5)

| # | Risk | Mitigation |
|---|---|---|
| R1 | **Indentation slip silently empties a loop** — accepted by the checker, reproduced by the printer, factor-`n` resource error, green build. Transcribing ~200 bodies is exactly the exposure. | Phase 1 refusal + per-gadget `rfl` weld (term-exact, where `roundTrips` is only `nSeq`-exact). |
| R2 | **Every gate is structural.** A mis-typed wire base that preserves gate counts passes all of them. | Promote the two numerical validators into CI in Phase 5; make simulation the per-gadget acceptance criterion. |
| R3 | **Migration performed, not enforced** — four hardcoded program lists and no lakefile globs. | Phase 0 bidirectional enumeration; Phase 2 lakefile. |
| R4 | **Step one disables the gate** — moving the parser voids two of `check_one_grammar.py`'s three rules while it prints a hardcoded "1 parser, 1 printer". | Phase 0 strictly before Phase 2; assert real counts. |
| R5 | **`ifLt` catch-alls silently discard band selection** at three lowering sites. | Phase 0 audit; deliberate arm or explicit refusal, never a default. |

---

## 5. What I would NOT do

- **Real `@map` placement.** It requires rewriting callee bodies to local wires — changes the `Circ`
  term for every gadget and re-opens the largest proof column in the repo. It is also blocked by the
  printer: a non-shift map prints as `<<UNPRINTABLE>>`, which does not parse, so rules 2 and 5 are in
  direct conflict until that lands. Separate project.
- **Adding width fields to `GadgetDef`.** A `GateLang` edit is ~510 downstream modules / ~40 min.
  The parser already holds widths at zero rebuild cost — that is what the five live files do.
- **Migrating `gidney2025FullShor`** (all 7 gadgets dead) or the **13 dead GE2021 weld ladders**
  (`ge2021FullShor` reaches 8 of 21).
- **`Gadgets.lean`.** Its 22 names appear in neither target's reachable set. Leaving it alone keeps a
  301-module closure out of the blast radius.
- **Re-dialecting `.sysprog`, QASM or Stim.** External validators are the whole value.
- **Retiring `Circ.render`.** Not on the critical path; breaks four `#guard`s that assert legacy
  strings character-for-character.
- **Building `Circ → QEC` arrows for GE2021/Gidney.** `lowerCirc` is hardcoded to vanilla Shor
  (`| .call _ _ _ => .skip`) and `Circ.rots?` refuses the measured fragment by pinned `rfl`.
  **There is no lowered GE2021 or Gidney program to migrate.** Say so explicitly rather than letting
  "all the lowered programs" be read as a commitment to build one.

---

## 6. Shortest path to a demonstrable first result — ~2 weeks

Phase 0 → Phase 1 → **Phase 4's QCLA slice only**, keeping `QCLA.prog` under `Exercise/programs/`
and letting `Exercise` own the `prog_env`. One PR delivers: a real `.prog` with 29 gadgets and 29
declared widths; a `rfl` proving it *is* the existing env; a `ParserCheck` row pinning census,
placement and — for the first time — decided/residual counts; and a parser that now refuses the
empty-loop slip before it can corrupt the next 200 bodies.

Total rebuild: **0.4% of the library. Zero proofs re-open.**
