# EXPIRY REGISTER — ONE QParam LANGUAGE, ONE SEMANTICS, NO DUPLICATION

**Measured 2026-08-21.** Answers the owner's directive: *"there might be some language we should
expire … make sure there is only one QParam language, one unique Semantic. Never, ever allow
Duplication."*

Liveness = files under `FormalRV/` mentioning the name, **excluding its defining module**.

---

## §1 ⚠ `GExpr` CANNOT BE EXPIRED — IT **IS** THE QParam LANGUAGE

The question was whether `GExpr` is still needed now that QParam is the language. Measured:

| declaration | file:line | users |
|---|---|---|
| `Circ` — **the QParam circuit language**, what `.prog` parses to | `Shor/Program/GateLang.lean:401` | — |
| `GExpr` — its index expressions | `Shor/Program/GateLang.lean:40` | **335** |
| `MapExpr` — its placement maps | `Shor/Program/GateLang.lean:280` | **198** |
| `GPred` — its predicates | `Shor/Program/GateLang.lean:169` | **86** |

`Circ` and `GExpr` are **in the same file**. `GExpr` is not a rival to QParam — it is QParam's own
expression layer. **Expiring `GExpr` would expire QParam.**

### ★★ But the directive still bites, and the real defect is that THE FILE IS MISFILED

QParam's core language lives at **`FormalRV/Shor/Program/GateLang.lean`** — a *program-specific*
directory named for one algorithm — when it is the repository's universal circuit language. That
misfiling is **exactly** what makes ruling R-2 unimplementable:

* `scripts/check_layering.py:90` — `("R2", "FormalRV/QEC/**/*.lean", ("FormalRV.Shor.",
  "FormalRV.Audit."), ())` — forbids QEC from importing `FormalRV.Shor.*`, **no exceptions**.
* It does **not** forbid `FormalRV.QParam.*`.

⇒ **Neither the layering rule nor R-2 was wrong. The file is in the wrong place.** Move QParam's
language (`Circ`, `GExpr`, `GPred`, `MapExpr`) from `FormalRV/Shor/Program/GateLang.lean` to
`FormalRV/QParam/`, and **`IdxExpr` (56 users) can then be deleted** — the duplication R-2 ordered
removed, removed for real rather than excepted.

⚠ **Cost:** a 569-module reverse closure; ~40 min rebuild (the 18 h figure is refuted). `GateLang.lean`
is a **contended** file — needs Agent A's agreement before it moves. **Not started.**

---

## §2 ONE SEMANTICS — 36 OF 39 ARE ALREADY LABELLED LEGACY

`FormalRV/QParam/SEMANTICS_ALLOWLIST.txt`, by status:

| status | count | which |
|---|---|---|
| **CANONICAL** | 2 | `Circ.toBaseCom` (THE lowering — the only one covering `H`/`Rz`/`measure`/`cif`) · `circUnitary?` (`rfl`-definitionally a composition of the other two, not a new meaning) |
| CANONICAL-HELPER | 1 | `Circ.toGate?` (`toBaseCom` calls it for the `.ctrl` arm) |
| **LEGACY** | **36** | every other `Circ` semantics in the tree |

⇒ **The "one unique semantics" is `Circ.toBaseCom`.** The repo already knows this and has 36
duplicates on a shrink-only ratchet (`ALLOWLIST_BUDGET = 39`, exactly the entry count, so a new rail
is a violation the moment it is written). ★ The register below is the plan for driving 36 → 0.

⚠ The ratchet is only sound because the gate was repaired this session — it had been blanket-failing
since the `Lang/` → `QParam/` rename and could not discriminate anything (commit `53bc0805`).

---

## §3 THE REGISTER — VERIFIED STATUS, NOT ASPIRATION

| # | candidate | users | verdict |
|---|---|---|---|
| 1 | **`IdxExpr`** (`QEC/Parametric/Syntax.lean:42`) | 56 | **EXPIRE** — blocked on §1's move. This is R-2's target |
| 2 | **`QecProg`/`QecStmt`** (`QEC/Parametric/Lower.lean:134,156`) | **1** (`Cnot.lean`) | **EXPIRE** — blocked on the `QecStmtS` widening, itself blocked on the `QECProg` fork (`LAYER_SYNTAX_CENSUS.md` §3c) |
| 3 | **`PPMSymN`** (0) **or** `PPMSym` (7) | 0 / 7 | **ONE MUST GO.** `PPMSymN` is more expressive; `PPMSym` holds the commuting square and `toPPMSym_elab_magicT`. Decided by whether those proofs transfer — not by constructor count |
| 4 | `PhysProgS` (`QEC/Parametric/PhysProg.lean:63`) | 1 | **EXPIRE candidate** — near-dead, my column, unverified |
| 5 | `BatchProg` (`QEC/Semantics/BatchCompile.lean:53`) | 1 | **EXPIRE candidate** — near-dead, my column, unverified |
| 6 | `GCirc` (`QEC/Semantics/GadgetCirc.lean:64`) | 1 | **EXPIRE candidate** — near-dead, my column, unverified |
| 7 | `SProp'` (`QParamSpec/QParamExpr.lean:307`) vs `SProp` (`Core/SpecAst.lean:138`) | — | **EXPIRE `SProp'`** — `SpecAst` is the live rail. ⚠ **Agent A's column** |
| 8 | 5 more PPM rivals — `PPMProgN` (10), `LProg` (3), `PPMProgram` (6), `StabProgram` (5), `MagicPPMProgram` | | **EXPIRE** — each needs its content re-homed first; `LAYER_SYNTAX_CENSUS.md` §1 |
| 9 | `abbrev Circ := List Nat` (`QEC/FrontendAlgebraic.lean:129`) | — | **RENAME to `Circulant`** — not a rival IR, but it shadows QParam's flagship type name inside `QEC/` |

### ⚠ One entry the allowlist gets WRONG — do not act on it as written

`SEMANTICS_ALLOWLIST.txt:40` says of `denoteU`: *"THAT GAP IS NOW CLOSED … this line is RETIRABLE —
**delete `DenoteU.lean`** and this entry together."*

**The function is retirable; the FILE is not.** `denoteProbU` lives in the same module and has a
live **code** use — `FormalRV/QParamSpec/ShorSlots.lean:434`, inside a theorem statement, plus the
`open` at `:124`. Deleting `DenoteU.lean` breaks it. ⚠ And `ShorSlots.lean` is **Agent A's column**.

⇒ Correct sequence: migrate `denoteProbU`'s consumer to the canonical rail **first**, then delete
the file and shrink `ALLOWLIST_BUDGET` 39 → 38. ★ Same lesson as everywhere else in this tree: the
comment is a claim; the liveness count is the fact.

---

## §3b THE `IdxExpr` MERGE, RECONNED — ⚠ AND THE PLAN HAS THE SAFETY ARGUMENT BACKWARDS

**The move landed 2026-08-21** (`FormalRV/Shor/Program/GateLang.lean` →
`FormalRV/QParam/GateLang.lean`, namespace deliberately unchanged), so R2 no longer blocks QEC from
importing the QParam language. Recon on what deleting `IdxExpr` actually costs:

**Structurally clean — `GExpr` is a strict superset.**

| `IdxExpr` (6) | `lit` `var` `add` `sub` `mul` `pow` |
|---|---|
| `GExpr` (10) | the same six, **plus** `div` `mod` `idx` `ifLt` |

**Arithmetically identical** on all six shared arms: both are `Nat`, both use truncated subtraction,
`+ * ^` agree constructor for constructor. ⇒ The merge does **not** change what any existing
expression denotes.

### ⚠ But the environments differ in TYPE, and the plan's safety claim is inverted

| | environment | unbound name |
|---|---|---|
| `IdxExpr.eval` | `String → Nat` — a **total function** | ⚠ no such case *in `eval`*; the caller's function decides |
| `GExpr.eval` | `VarEnv` = assoc list, `ArrEnv` | **silent `0`** — `((env.find? …).map (·.2)).getD 0` |

The plan's R-3 sting section (§3.0) argues that adopting the top-layer language *removes* "the silent
0 for an unbound name and truncated subtraction". **Measured, that is backwards on both counts:**
`GExpr` **has** the silent `0`, and it **has** truncated subtraction — identically to `IdxExpr`.
Merging therefore changes neither, and the top-layer language is not the safer one here.

⚠ In practice the difference is smaller than the types suggest: the QEC envs are *finite*.
`ShorIndexed.envI R N A T` binds exactly four names and returns `0` otherwise — the same silent `0`,
just written at the call site instead of inside `eval`. So each site converts to a 4-entry `VarEnv`.

**Cost:** 56 users, by directory — `QEC/Kernel` **26** · `QEC/Semantics` 10 · `QEC/Parametric` 10 ·
`System` 6 · `Audit/CainXu2026` 3 · `Audit/GE2021` 1. Only the QEC ones were ever blocked; `System/`
and `Audit/` are unconstrained by R1/R2. ⇒ **Bulk of the work is `QEC/Kernel`.**

⚠ **Do not "solve" the env mismatch by adding a `GExpr.evalF (env : String → Nat)`.** That is a
second evaluator for one language — the duplication this register exists to prevent. Convert the
call sites.

## §4 THE RULE THIS REGISTER ENFORCES

Two clauses, both already machine-checked, and neither currently enough on its own:

1. **`check_semantics_rails.py`** — a new `Circ` semantics is a violation the moment it is written
   (budget == entry count). ✅ green with proved teeth as of `53bc0805`.
2. **`check_one_grammar.py`** — one parser, one printer. ✅ green (5 `.prog`, 1 parser, 1 printer).
   ⚠ **But it does not scan the lower layers at all** (plan §3.1). Until it does, PPM/QEC/System can
   grow rival grammars without tripping anything — which is how 8 PPM and 8 QEC syntaxes accumulated.

⇒ **The highest-leverage anti-duplication work is not a deletion — it is widening
`check_one_grammar.py` to police PPM, QEC and System.** A register decays; a ratchet does not.
⚠ `scripts/check_*.py` is contended.
