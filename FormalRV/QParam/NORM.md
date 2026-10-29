# THE NORM FOR `Circ`  —  ONE PATH, AND THE CHECKER THAT ENFORCES IT

`Circ` (`FormalRV/QParam/GateLang/CircAndGadgets.lean`) accumulated **sixteen semantic
interpretations**. None arrived by a bad decision: each was a locally reasonable shortcut by
someone who needed a property the existing path could not reach (`dSem` exists because
`Circ.denote` erases `H`; `toEGate` exists because `dSem` did not fit; …). Two of them are now
**proved to disagree** — `dSem_denote_diverge_at_cif`, `FormalRV/Audit/Gidney2025/Semantic/Composition/TwoSemanticsBridge.lean`.
The consequence is that *"the program is correct"* stopped being falsifiable: there is always some
rail on which it is.

*(Correction of record: "sixteen" is a family-level count. Mechanically there were **42 declarations
in 19 families** when the allowlist was written. On 2026-10-10 the checker finds **47**: 27 of the
39 lines the list then had are live (the other 12 named rails that are gone, and were deleted), and
20 rails were in the tree without a line; see §5 and §6.)*

## 1. THE CANONICAL PATH

```
  Circ (parametric)
     |  elab   = Circ.instantiate            FormalRV/QParam/GateLang/CostAndInstantiation.lean   (alias: elabAt, FormalRV/QParam/Elab.lean)
     v          THE language semantics. Circ → Circ. Structure only: no state, no matrix,
  Circ (ground)  no probability. Rules: FormalRV/QParam/Elab.lean  (49 theorems, EXIT=0).
     |  lower  = Circ.toBaseCom              FormalRV/Shor/Program/GateLangLower.lean
     v          THE single lowering. The only one covering the whole language
  BaseCom dim    (H, Rz, measure, cif). `Circ.toGate?` is NOT a rival: `toBaseCom` calls it
     |           internally for the `.ctrl` arm (Circ.toBaseCom in FormalRV/Shor/Program/GateLangLower.lean) — a HELPER INSIDE
     |  state    the canonical lowering.
     v         = the TARGET's own semantics: `c_eval` (density), `uc_eval` (measurement-free
  matrix/state  fragment). NOT the language's business.
```

Order is load-bearing: `toBaseCom` **refuses** `.call` / `.inv` / `.prim`
(`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`), so elaboration must run first. `lower ∘ elab`, never `lower` alone.

## 2. THE RULE

> **A theorem about a program is stated about `Circ.toBaseCom … (Circ.instantiate … p)` and proved
> from Layer-1 rules (`FormalRV/QParam/Elab.lean`) plus facts about the target — and NO FUNCTION MAY
> BE DEFINED FROM `Circ` DIRECTLY TO ANYTHING QUANTUM.**

Anything quantum means: a state, a matrix, a density operator, a superoperator, a probability
(`ℝ`/`ℂ`), a distribution, a bit-function `Nat → Bool`, or a rival target IR (`BaseCom`, `BaseUCom`,
`Gate`, `EGate`, `Instr`, `PPMProg`, `QecProgS`, `LProg`, …). Static analyses of the *syntax*
(`cost?`, `wires`, `footprint`, `freeVars`, `hasCall`, `callsWellFormed`, `wireBound`) and
transformations (`instantiate`, `expand`, `substE`, `reverse`, `pushEmbed`) are **not** semantics
and are not restricted — their results are `Bool` / `Nat` / `List Nat` / `Cost` / `Circ`.

## 3. THE MERGE RULE — the one that was violated sixteen times

If the canonical path cannot express what you need, **you extend the canonical path.** Adding a
parallel rail is forbidden. Concretely, in order of preference:

1. prove a new Layer-1 rule in `FormalRV/QParam/Elab.lean`;
2. extend `Circ.toBaseCom` (a new arm, or a lemma about an existing one);
3. add the missing arrow on the **target** side and use it from the canonical path.

**The known gap that pushes people off-path:** there is no `Com → BaseUCom` extractor, so a purely
unitary circuit can currently only be spoken about through the density semantics. That single
missing arrow is why unitary statements went elsewhere (`denoteU`, `toEGate`, `Circ.toGate`).
Building it is a **merge** — it absorbs what those rails provided — not a new path.

If you genuinely cannot merge, that is a design decision to be taken explicitly and in the open:
see §5. It is not something to do quietly at 3am because a proof would not close.

## 4. NAMING

* Rules about the path: `elab_*` (Layer 1) and `lower_*` (Layer 2). Existing: `elab_seq`,
  `elab_forRange`, `elab_call`, `ground_of_elab`, `elab_saturates`.
* Gadget theorems: `<gadget>_<property>` — e.g. `adder_correct`, `mzCell_release`.
* No ad-hoc abbreviations and **no private semantics names**. `dSem` is the anti-pattern: a
  three-letter name, local to one file, for a whole rival meaning of the language. A new *name* for
  an existing rail is itself a violation and the checker flags it (rule C).

## 5. THE LEGACY ALLOWLIST — `FormalRV/QParam/SEMANTICS_ALLOWLIST.txt`

One file, 47 entries (2026-10-10): every `Circ → semantics` function in the tree today, each tagged
`CANONICAL` / `CANONICAL-HELPER` / `LEGACY` with the reason it exists, or `UNREVIEWED`: the 20 rails
that were in the tree without a line, recorded so that the list is the tree and not yet accepted or
refused by the owner. **It may only ever shrink.**
Two ratchets enforce that: a stale entry (one that no longer names a live rail) fails the build, so
deleting a rail forces deleting its line; and the entry count is budgeted by `budget` in the
checker's `CARRIERS`, so growing the allowlist takes a visible edit to a second file.

The `.qppm` AST has the same list, `FormalRV/QParamPPM/SEMANTICS_ALLOWLIST.txt` (30 entries, first
recorded 2026-10-10): every `QParamPPMAST → semantics` function. The checker runs once per carrier.

## 6. THE CHECKER — `scripts/checks/check_semantics_rails.py`

```
python3 scripts/checks/check_semantics_rails.py          # exit 1 on any new rail — FAILS THE BUILD
python3 scripts/checks/check_semantics_rails.py --list   # every hit, allowlisted ones included
```

Run with the other duplication guards by `scripts/check_duplication.py`, which is the job
`duplication-guards` of `.github/workflows/lean_action_ci.yml` (every push and PR; it needs no Lean
build). It **fails**, it does not warn: `Circ.callsWellFormed` is advisory and was ignored for
exactly that reason. Three detection rules, each with an attributable negative control:

| rule | catches |
|---|---|
| A | `def`/`abbrev`/`instance` taking a circuit as **data** and returning a semantic target |
| B | the same shape hidden as a **structure field** (`run : Circ → … → PPMProg`) |
| C | an untyped **alias** of an allowlisted rail (`def dSem' := Circ.denote`), compared on the rail's qualified name |

The script **self-tests before every run** (6 positives it must catch, 12 negatives it must not, and
7 alias samples); if the detector is broken it exits 2 rather than passing silently.

**Calibration against the current tree** (this is the tuning, stated so the next person can trust
it). When it was tuned: 2 270 modules scanned, 496 in the `Circ` import closure, 42 hits, 0 false
positives. On 2026-10-10: 5 148 modules, 3 576 in the `Circ` import closure, **47 hits**; 2 089 in the
`QParamPPMAST` closure, **30 hits** (the 20 `UNREVIEWED` lines and the `.qppm` list have not been
reviewed for false positives). Tuned in five places, each because the untuned version produced false
positives — and a checker with false positives gets disabled by the next person:

1. **Import filter.** `FormalRV/QEC/FrontendAlgebraic.lean` defines an unrelated
   `abbrev Circ := List Nat` (a circulant index list). A file is in scope only if it transitively
   imports `FormalRV.QParam.GateLang`. Without this: ~20 false positives in `QEC/`.
2. **"Takes a circuit as *data*."** A binder that merely *mentions* a circuit inside a hypothesis
   (`(hg : (Circ.expand …).toGate? … = some g)`) does not count. Without this the per-gadget
   certificate constructors (`accYSwapGCircuitCert`, `accYSwapGAtom`, `accYSwapGRealized`) fire.
3. **Result-type head, not token match.** `Gate.WellTyped dim g` contains `Gate` but is a `Prop`;
   the semantic test peels `Option`/`List`/arrows to the *head* symbol, so it is not a hit.
4. **`List Bool` and `Nat → Bool` are state carriers, `Bool` and `List Nat` are not.** This is what
   separates `Circ.runOn` (a run) from the 80 `Bool`-valued and 20 `List Nat`-valued analyses.
5. **Rule C on the qualified name.** Comparing the last name component reported every definition
   that begins with some `….lower` as an alias of the listed `FormalRV.QParamPPM.lower`: 28 false
   positives (`.qppm` → `.qec` lowerings). An alias target must be a dotted suffix of the rail's
   namespace and name; a name without a dot counts only inside the rail's namespace or module.

Not scanned: `scripts/*.lean` (dump tools outside the library, which emit listings by design).
Known limit: an untyped `def` whose body is an *expression* over a rail, rather than a bare alias,
is not caught by rule C. Tighten it if it is ever used.
