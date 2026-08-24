# THE SINGLE PLAN — `.qec` GAINS LOOPS, GADGETS, CONDITIONALS AND A FACTORY, WITH ZERO NEW PROGRAM IR

**Base: `mirror`** (`.qec` becomes the `.qppm` surface with QEC leaves). **Grafted:** the one-trip-`forRange` call encoding and the Iverson-bracket `if` from `resource`; the point-form `resource at { … }` claim, the routing of every column through the already-proved kernel walks, and the layer-neutral `parseIdx` move from `minimal`.

> ⚠⚠ **NAME CORRECTION, LOAD-BEARING.** All three investigators wrote `KProg`/`KStmt`. **Those types do not exist.** The tree's names are `FormalRV.QEC.Kernel.QECProg` and `QECStmt` (`FormalRV/QEC/Kernel/Syntax.lean:163`, `:241`), and `scripts/check_one_syntax_per_layer.py:107` baselines them under those names (verified: `QEC=15`, green, no `NEW` marks). Every identifier below is the real one. `shorKProg` (`ShorD25.lean:109`) is a *value* name, not a type.

---

## 0. WHAT WAS DROPPED, AND WHY

| Dropped | From | Reason (judge finding, re-verified) |
|---|---|---|
| `QECCostE` — `IdxExpr`-valued cost + `cb.mentions v` uniformity guard | mirror | `RegionE.sizeE (.rect _ _ w) = w` (verified `Kernel/Syntax.lean:99`), so `alloc anc[5*i,5*i+5)` has width `.sub (.add (.mul 5 i) 5) (.mul 5 i)`, which **syntactically mentions `i`**. No `IdxExpr` normaliser exists anywhere. The guard errors on 6 of mirror's own 15 examples. **Replaced by point-form `Nat` claims** — no symbolic cost algebra is needed at all. |
| Three new `QECProg` constructors (`ite`, `when`, `call`) | mirror | 28 exhaustive matchers + 5 structural theorems + `ShorD25.Column` (verified: `val`/`seq_add`/`loop_exact` only — a new arm leaves every instance silently unconstrained). All three are encodable in `forRange`. |
| `KGadgetEnv` / `KProg.expand` / fuel / `callsRemaining` | mirror | Subsumed by the one-trip-`forRange` call. No inliner, no fuel, no substitution lemma, nothing that can run out. |
| `KStmt.decode` arity change (`-> m[e]`) + `when m[e]:` block | mirror | ~10 sites for a slot register that is not needed: `condMerge`'s `sel` selects a **syndrome bit `c[k]`**, which already exists. Feed-forward is checkable at parse without touching the IR. |
| `decide` on `QECProg`/`QECStmt` equality | mirror, resource | Verified: `deriving Repr, Inhabited` only (`Syntax.lean:217`, `:247`) — no `DecidableEq`. Every pin is on `costOf` (which derives it) or `QECProg.nodes`. |
| "move `parseBlock` to `SourceLoad.lean`" | mirror | Verified: `parseBlock` is inside a `mutual` with `parseStmt` (`QParamPPM/File.lean:63`). Not liftable. `.qec` gets QParamSys's **non-mutual accumulator** shape instead. |
| `alloc → .rect (.lit 0) …` (row-0 conflation) | mirror | Two coordinate spaces merged. Replaced by a **declared three-band convention** (row 0 data / row 1 ancilla / row 2 routing) with pairwise disjointness actually checked. |
| `ancilla` as a single cumulative key | mirror | A freed region is priced again. **Two keys: `ancTiles` (cumulative, = the `anc:` header) and `peakTiles` (`maxOver`).** |
| `factories:` count as an `idx`, split on `"x"` | mirror | Inherits and *widens* the `parseFamily` `x`-sigil hazard. Count is a **`Nat` numeral**, split on `" x "`. |
| `synBits` key | resource | Verified: `QECStmt.extract` carries `(rounds : IdxExpr)` and nothing else. A `Column` is a stateless fold with no source of `checkCount`. **Undefinable.** |
| `nz(e)` / `zr(e)` surface syntax | resource | Verified `QParamSpec/Parser.lean:765-770`: the program dialect **throws** on any `name(args)` except `max`/`min`. Point-form Nat claims remove the need entirely. |
| `bands:` declaration section | resource | A whole second declaration language, with `fixed`-band index brittleness. `c[<idx>,<idx>)` plus a **pairwise-disjointness check at every declared point** does the same job and closes U8. |
| `assume:` as the only address bound | resource | Its negative control (`assumes.isEmpty`) is defeated by `assume: 0 <= 0`. Replaced by **evaluation of `addrOK` at every declared point**, non-vacuous because ≥2 distinct points are a parse condition. |
| `callCount` / `loopCount` pins | resource | Unstatable: a call *is* a `forRange`, by design. Replaced by `QECProg.nodes` + `costOf` equalities. |
| `ex21_spec_ok : Resource.SyscallSpecOK` | minimal | Verified `Resource.lean:84-87`: `factory_pos : ∀ k, 0 < S.magicTiles k` quantifies over **both** `MagicKind` arms. A single-species file cannot satisfy it. Replaced by `FactoryDeclOK` over *declared* banks. |
| `alloc` emitting with no `free` | minimal | `progAllocs`/`progFrees` exist as a balance pair. **Solved by the two-form `alloc`** (below) — which also makes the whole change purely additive for 01–09. |
| `merges := tgts.length` for a batch | minimal (flaw 6) | Real conflict: `Spec.stmtCost` says `tgts.length`, `Resource.stmtMerges` says `1`, `Resource.stmtPPMs` says `tgts.length`. **Resolved by shipping both columns** — `merges` (seams) and `ppms` (products). `Spec.lean`'s stated intent ("make batching visible in the number") is served by `ppms`. Flagged as a deliberate re-baseline. |
| Gadget-argument capture left to a comment | minimal (flaw 7) | Fixed structurally by the **argument-snapshot encoding** (§2.3). |
| `IdxExpr.div` / `.mod` in Milestone A | mirror, resource, minimal | Deferred to **Milestone B**. Verified blast radius: 8 exhaustive `IdxExpr` matchers (`Parametric/Syntax.lean:54,68`; `QParamSpecSys/Spec.lean:452`; `System/Compile.lean:169,181,190`; `Shor/ProgramAdapters/Equiv.lean:290`; `System/ShorToQec.lean:70`) plus the `parseIdx` lexer. Nothing in the Milestone-A curriculum needs them; **`GPred.testBit` transport does**, and that is the trigger. |

### The one decision that makes everything additive

**`alloc` has two forms and they may not be mixed in one file.**

- `alloc anc[lo,hi)` — the **existing flat line**, unchanged, emits **no** `QECStmt`, header accounting only. → *01–09 are byte-identical, `cnotQec_length = 10` holds, `cnotQec_shape` holds, `#guard (costOf djBody).allocs == 0` holds.*
- `alloc anc[lo,hi):` **with a trailing colon and a block** — NEW. Emits `.alloc (.rect (.lit 1) lo (hi-lo))` … body … `.free`. Balance-zero by construction. This is the form that makes `allocs`, `frees`, `ancTiles`, `peakTiles` live.

---

## 1. THE FINAL `.qec` GRAMMAR

### 1.0 Lexical

```
splitLines  — CRLF-tolerant (a rewritten listing once differed by an invisible \r)
clean l     = ((l.splitOn "#").headD "").trim          -- `#` to EOL, anywhere
indentOf l  = number of LEADING SPACES (raw, NOT /2 — no odd-indent truncation)
layout src  = [(lineNo, indentOf raw, clean raw) | clean raw ≠ ""]
Lines       = List (Nat × Nat × String)
block(ind)  = every following line with indent STRICTLY greater than `ind`
```

The one contract every block-opening production must honour, copied from `QParamPPM/File.lean:277-304`: **the statement reader returns the UNCONSUMED remainder.** Violating it truncated all fourteen `.qppm` artifacts while a tally stayed exactly right.

Reader shape is `QParamSys/Parser.lean:372-397` — a single `partial def parseBlockAcc` with an **accumulator**, plus `spine` built by `foldl` **from the end** (`:357`). Not `QParamPPM`'s mutual/`foldr` pair: at corpus scale the naive form overflows the elaborator, and that file records the measurement.

### 1.1 File

```
file          ::= paramsLine? codesSection factoriesSection? gadgetDecl* programSection resourceBlock*
```

### 1.2 Declaration sections

```
paramsLine    ::= "params" IDENT ("," IDENT)*
```
```
params  n
params  n, s
```

```
codesSection  ::= "codes:" NEWLINE (INDENT famLine)+          -- UNCHANGED from 01–09
famLine       ::= IDENT ":" NAT " x " ctor "[[" NAT "," NAT "," (NAT|"?") "]]"
ctor          ::= "rotatedSurface" | "steane" | "lp39"        -- CLOSED registry
```

```
factoriesSection ::= "factories:" NEWLINE (INDENT bankLine)+
bankLine      ::= IDENT ":" NAT " x " species " tiles=" NAT " period=" NAT
species       ::= "|T>" | "|CCZ>"
```
```
factories:
  TF : 4 x |T> tiles=12 period=6
```
⚠ The count is a **`Nat` numeral** and the split is on `" x "` (spaces), so the `parseFamily` `x`-sigil hazard is not widened. REFUSED at parse: `count = 0`, `tiles = 0`, `period = 0`, or two banks of one species with different `period`.

```
gadgetDecl    ::= "gadget" IDENT "(" IDENT ("," IDENT)* ")" ":" NEWLINE block
```
Header split on the **first** `(` with the remainder rejoined (`QParamPPM/File.lean:288-293` — "the NINTH occurrence of this defect class"). A gadget may call only gadgets declared **earlier** (this is what makes expansion terminate; `.qppm`'s self-recursive `unaryQROMSegCoh` expanded forever). Every free name in a gadget body must be one of its own formals — a free name that elaborates to something is the `check_gadget_body_scope.py` defect class. A formal may not collide with a `params:` name.

### 1.3 Program header

```
programSection ::= "program[" field ("," field)* "]:" NEWLINE block
field         ::= ("q" | "c" | "anc" | "fac") ":" idx
```
`q:`, `c:`, `anc:` mandatory. `fac:` required **iff** `factories:` is present, forbidden otherwise. Every field is an `idx`. The `","` split is depth-aware (currently equivalent — `IdxExpr` has no comma-bearing form — but the split is where `.qppm` broke).

### 1.4 Index expressions — ONE reader

```
idx           ::= <IdxExpr>     -- FormalRV.QEC.Parametric.IdxRead.parseIdx
                                --   digits | ident | ( ) | + - * ^   (precedence climbing)
```
Pinned as the exact inverse of `IdxExpr.fmt` by the pins that move with it (`QParamSys/RoundTrip.lean:114-131`). **`.qec` gets no index parser of its own.**

### 1.5 Statements — dispatch order is literal-prefix, first match wins

```
stmt ::= allocScoped | allocFlat | freeS | requestS | releaseS | magicS
       | extractS | decodeS | forS | ifS
       | condMergeS | batchS | mergeS | splitS
       | callS
```

| # | production | builds |
|---|---|---|
| 1 | `alloc anc[` idx `,` idx `):` + block | `.alloc (.rect (.lit 1) lo (hi-lo))` ⋯ `.free` |
| 2 | `alloc anc[` idx `,` idx `)` | **nothing** (header accounting only — 01–09) |
| 3 | `free` | `.free` (bare form, only inside a gadget that also allocs bare) |
| 4 | `syscall request route[` idx `,` idx `,` idx `)` | `.request (.rect (.lit 2) col0 w)` |
| 5 | `syscall release` | `.release` |
| 6 | `syscall magic ` species ` x` idx | `.magic kind count` |
| 7 | `extract ` addr ` rounds=` idx ` -> ` crange | `.extract rounds` |
| 8 | `decode rounds=` idx ` ` crange | `.decode rounds` |
| 9 | `for ` idx ` <= ` IDENT ` < ` idx `:` + block | `.forRange v lo hi body` |
| 10 | `if ` guard `:` + block [`else:` + block] | see §2.2 |
| 11 | codeparams IDENT ` = when parity[` cslot (`,` cslot)* `] merge ` factors ` : ` factors ` with anc[`…`)` | `.condMerge sel tgtT tgtE` |
| 12 | codeparams IDENT ` = mergeBatch ` factors (` & ` factors)+ ` with anc[`…`)` | `.mergeBatch tgts` |
| 13 | codeparams IDENT ` = merge ` factors ` with anc[`…`)` | `.mergeOp tgt` |
| 14 | factors (` & ` factors)* ` = split ` IDENT | `.split` |
| 15 | IDENT `(` idx (`,` idx)* `)` | see §2.3 |
| — | anything else | `error "line N: unknown statement"` |

```
guard         ::= idx relop idx
relop         ::= "<=" | ">=" | "!=" | "<" | ">" | "="        -- two-char forms tested FIRST
addr          ::= IDENT "[" idx "]" "[" idx "]"
factor        ::= ("X"|"Z"|"Y") "[" addr "]"
factors       ::= factor (" " factor)*                        -- one shared axis (commonAxis)
crange        ::= "c[" idx "," idx ")"
cslot         ::= "c[" idx "]"
codeparams    ::= IDENT "[[" NAT "," NAT "," (NAT|"?") "]]"
```

**Ordering constraints, each a real shadowing hazard.** (1) before (2): the scoped form ends `):` and the flat form ends `)`. (6) `syscall magic ` before any bare `syscall `. (9)/(10) before (15). (11)/(12)/(13) before (15) — (15) matches "anything ending in `)`", the reason `.qppm` tests `gate `/`rot ` first (`File.lean:104-105`). `" = merge "` carries a trailing space so `= mergeBatch` cannot shadow it; the order is fixed anyway and the reason is written down.

**Splits that must be keyword-based, not space-based.** `extract` splits on the literal `" rounds="` and `" -> "`; `decode` splits on `" rounds="` and then the first `" c["`. An `IdxExpr` may contain spaces (`a - b`), so the old `splitOn " "` yields four parts. `parseFactors` cuts **before each `X`/`Y`/`Z` at bracket depth 0** (`QParamPPM/Parser.lean:77-85`), replacing today's `splitOn " "`.

**`else:` must sit at exactly the `if`'s indent.** A dedented `else:` is a parse error, not a silently detached block.

### 1.6 The resource claim

```
resourceBlock ::= "resource at {" binding ("," binding)* "}:" NEWLINE (INDENT kvLine)+
                | "resource:" NEWLINE (INDENT kvLine)+          -- ground files only
binding       ::= IDENT ":" NAT
kvLine        ::= kv ("," kv)*
kv            ::= key ":" NAT                                   -- ⚠ NAT, NOT idx
key           ::= "merges"|"ppms"|"splits"|"extracts"|"rounds"|"decodes"|"decodeRounds"
                | "allocs"|"frees"|"ancTiles"|"peakTiles"
                | "magicDraws"|"magicStates"|"factoryTiles"|"syscalls"
```
```
resource at { n: 4 }:
  merges: 4, ppms: 4, splits: 4, extracts: 4, rounds: 12
  decodes: 4, decodeRounds: 12, allocs: 4, frees: 4, ancTiles: 20
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 4
```

**Values are numerals at a named parameter point.** This is the decision that removes, in one stroke: the need for an `IdxExpr`-valued cost function (none exists in the tree and building one is real mathematics); the need for `nz(…)` surface syntax (which the shared expression reader refuses); and the ceiling-vs-exact confusion. Parametric statements are **theorems in Pins**, via `Column.loop_uniform` — which is where they belong under *spec orthogonal to proof*.

### 1.7 Parse conditions

Everything 01–09 already enforces (C1–C29) is retained; those that were whole-file `Nat` arithmetic are now **evaluated at every declared point**. New conditions:

| | condition | closes |
|---|---|---|
| P1 | `params ≠ [] → claims.length ≥ 2`, points pairwise distinct | the "claimless parametric file passes everything" vacuity |
| P2 | every `params:` name bound by every point; no extra bindings | makes `envOf`'s `.getD 0` unreachable |
| P3 | a `resource` block that exists must write **all fifteen** keys | absent-key vacuity |
| P4 | `progAllocs env p == progFrees env p` at every point | board balance |
| P5 | live `anc[lo,hi)` ranges pairwise disjoint, per `if`-branch, at every point | **U10** |
| P6 | `c[lo,hi)` ranges written by distinct extracts pairwise disjoint, per branch, at every point | **U8** (asserted in prose at `09:6-8`, never checked) |
| P7 | every `when parity[c[k]]` bit lies inside a range a **preceding** `decode` covered | feed-forward discipline, from a file |
| P8 | every `syscall magic |K>` has a declared bank of species `K` | magic stops being free |
| P9 | every non-`#` loop has a positive trip count at every point | a 0-trip loop passes all 15 keys at 0 |
| P10 | the two `alloc` forms are not mixed in one file | — |
| P11 | `mergeBatch` targets have pairwise-disjoint logical support | `Syscall.PPMContract.batchDisjoint`, at the surface |
| P12 | `when parity` branches name the **same** address list; only axes differ | makes `evalStmt`'s union-grounding **exact**, not an over-approximation |

---

## 2. THE THREE DESUGARINGS — ZERO NEW CONSTRUCTORS

### 2.1 `for` — direct
`for lo <= v < hi:` → `.forRange v lo hi (spine body)`. `QECProg.forRange` was never absent from the IR; it was unreachable from this surface.

### 2.2 `if` — a `forRange` with a 0/1 bound
`IdxExpr.eval`'s `.sub` is `Nat` monus (verified `Parametric/Syntax.lean:58`), so, using only `lit`/`add`/`sub`:

```
ltI x y  =  1 - (1 - (y - x))          eqI x y  =  1 - ((x - y) + (y - x))
leI x y  =  ltI x (y + 1)              neI x y  =  1 - eqI x y
gtI x y  =  ltI y x                    geI x y  =  leI y x
```
Both truth tables check out at every argument. Then

```
if g:  A          →  .forRange ("#g" ++ ln) (.lit 0) g A
if g:  A else: B  →  .seq (that) (.forRange ("#e" ++ ln) (.lit 0) (.sub (.lit 1) g) B)
```
The binder starts with `#`, which `clean` strips as a comment, so **no source line can name it and no user index can capture it** — the same unwritable-binder device as `.qppm`'s `idxVar = "#i"`. It is also the discriminator P9 uses to exempt guards from the must-run rule.

Cost law: `cost(if g: A) = g.eval env * cost(A)`, **exact**, not a ceiling.

### 2.3 `g(e₁,…,e_k)` — nested one-trip `forRange`s, with argument snapshot

```
g(e₁,…,e_k) at line L  →
  .forRange "#aL$1" e₁ (e₁+1) ( … .forRange "#aL$k" e_k (e_k+1) (
    .forRange p₁ (var "#aL$1") ((var "#aL$1")+1) ( … .forRange p_k (var "#aL$k") ((var "#aL$k")+1)
      <gadget body> … ) … ) … )
```
The **outer k binders snapshot the arguments in the caller's scope** before any formal is bound; the inner k bind the formals from the snapshots. Since `#`-names are unwritable, no argument can mention a snapshot binder, and no formal's value can depend on an earlier formal's. **Capture is structurally impossible** — the defect minimal left to a comment.

`sumOver s 1 f = f s` (verified: `sumOver_zero` is `rfl` at `Resource.lean:281`), so:

```
Column.one_trip (C) (env) (p) (a) (b) :
    C.val env (.forRange p a (.add a (.lit 1)) b) = C.val (upd env p (a.eval env)) b
```
**The cost of a call IS the cost of the body with the formals bound.** No inliner, no fuel, no `substE`, no substitution lemma, and nothing that can silently return `[]` or `0`.

---

## 3. THE FINAL LEAN EDITS, IN DEPENDENCY ORDER

`[D]` = definitions module (no theorems). `[P]` = Pins/proof module. `[N]` = new file.

| # | file | kind | change |
|---|---|---|---|
| **0** | `FormalRV/QEC.lean` | — | **STEP ZERO.** Add `import FormalRV.QParamSpecQEC.Spec`, `…Pins`, `…ExamplePins`, `FormalRV.QEC.Exercises.Corpus`. Verified: `QParamSpecQEC` is imported only by its own sibling and by `scripts/`, and `QEC/Exercises/Corpus.lean` has **no importer at all**. Until this lands, **nothing below executes**. |
| **0b** | `.github/workflows/lean_action_ci.yml` | — | Add `lake env lean FormalRV/QParamSpecQEC/ExamplePins.lean` (the `.qec` analogue of the two `.prog` cache-proof steps at `:70-71`, `:78-79`). Add `python3 scripts/check_one_syntax_per_layer.py`. |
| **0c** | `scripts/check_one_syntax_per_layer.py` | — | Add `FormalRV/QParamQEC` and `FormalRV/QParamSpecQEC` to the QEC scan roots (today it scans `FormalRV/QEC` only, so the entire `.qec` language sits outside the ratchet that governs it). BASELINE must stay **15**; if `--list` moves, rename or justify before proceeding. |
| **1** | `FormalRV/QEC/Parametric/IdxRead.lean` | `[D][N]` | **MOVE** (not copy) of `tr`/`drp`/`dpe`/`splitLines`/`noComment`/`fields`/`indentOf`/`Tok`/`lex`/`opInfo`/`pExpr`/`pClimb`/`parseIdx` out of `QParamSys/Parser.lean:55-182`. Imports only `FormalRV.QEC.Parametric.Syntax`. (The move is forced: `QParamSys/Parser.lean:46` imports `FormalRV.System.SysProg`, so `QParamQEC` could not import it without inverting the layer.) |
| **2** | `FormalRV/QParamSys/Parser.lean` | `[D]` | Delete the moved block; `import …IdxRead`; `export` the names so its own body and `QParamSys/RoundTrip.lean:114-131` resolve unchanged. |
| **3** | `FormalRV/QEC/Kernel/CostColumns.lean` | `[D][N]` | Four new walks, each a copy of the `progDecodes` shape (`sumOver` on `forRange`): `progExtracts`, `progSplits`, `progMagicDraws`, `progAncTiles` (Σ `RegionE.sizeE` over `.alloc`). Plus `IdxExpr.mentions` / `QECProg.mentions`. **Definitions only.** |
| **4** | `FormalRV/QEC/Kernel/Columns.lean` | `[P][N]` | **MOVE** `structure Column`, `Column.loop_uniform`, `sumOver_linear` out of `ShorD25.lean:359-380`. ADD `structure FrameCol extends Column` with `frame : ∀ env v i b, ¬ QECProg.mentions v b → val (upd env v i) b = val env b`; `Column.one_trip`; `FrameCol.ifP_eval`; `FrameCol.iteP_eval`; the fifteen `FrameCol` instances. ⚠ `Column` gains **no field**, so no existing instance changes. |
| **5** | `FormalRV/QEC/Kernel/ShorD25.lean` | `[P]` | `import …Columns`; delete the moved block. No other change. |
| **6** | `FormalRV/QEC/Kernel/Syntax.lean` | — | **NO CHANGE.** Stated explicitly: no constructor is added to `QECStmt` or `QECProg`, so the 28 exhaustive matchers and the 5 structural theorems (`exec_preserves`, `exec_cycle`, `exec_follows_scan`, `progLedger_wf`, `noAlloc_ledger_id`) are untouched. |
| **7** | `FormalRV/QParamQEC/Layout.lean` | `[D]` | `Addr.block`, `Addr.logical : IdxExpr`. `addrOK` → `addrOKAt (D) (env) (a)`. `xWtAt` gains `env`. |
| **8** | `FormalRV/QParamQEC/Statements.lean` | `[D]` | `flatPatch : Option IdxExpr` (was `Option Nat`; `LFactor.patch`/`.logical` were **always** `IdxExpr` — the parser was wrapping every one in `.lit`). `factorAt`/`targetAt`/`mergeAt` follow. NEW builders `condMergeAt`, `mergeBatchAt`, `allocAt`, `requestAt`; `extractK`/`decodeK`/`magicK` take `IdxExpr`. Fix the stale docstring at `:16` ("emit ordinary `QecStmtS`" — they emit `QECStmt`). |
| **9** | `FormalRV/QParamQEC/Parser.lean` | `[D]` | `logicalLines` → `layout`. `parseFactors` depth-aware. `parseAddr`/`parseCRange`/`parseRounds` return `IdxExpr` via `IdxRead.parseIdx`. NEW `parseFactory`, `parseGuard`, `parseCSlot`. Delete the stale grammar comment at `:8-15` (it documents productions that no longer exist). |
| **10** | `FormalRV/QParamQEC/Ast.lean` | `[D][N]` | `FamilyDecl` (⚠ carries the **declared** `ctor/n/k/d`, **never a `CSSCode`** — reflecting `lp39`'s 39×36 or `bb18`'s 248×248 matrices is what crashed the kernel at 647 s, `check_qec_resource_model.py:7-9`); `FactoryBank`; `GadgetDecl`; `QecHeader`; `ResClaim`; `QecFile`; `syscallSpecOf : List FactoryBank → Resource.SyscallSpec`; `FactoryDeclOK` (over **declared** banks — **not** `SyscallSpecOK`, which quantifies over both `MagicKind` arms and is unprovable from a one-species file). |
| **11** | `FormalRV/QParamQEC/ParserProgram.lean` | `[D]` | `parseProgram : String → Except String QecFile`. `parseBlockAcc` + `spine`. The three desugarings (§2). Every check of §1.7. |
| **12** | `FormalRV/QParamQEC/FromQec.lean` | `[D]` | `abbrev QecBody := QECProg`. `qec_def` binds `(parse src).prog`. NEW `qec_file_def name from "…"` binding the whole `QecFile` — the precedent is `FromQppm.lean:75-86` verbatim, and the live defect it repairs is `QParamSpecQEC/Pins.lean:56-57`'s hand-written `djRes`. New `ToExpr` for `QECProg`, `FamilyDecl`, `FactoryBank`, `GadgetDecl`, `QecHeader`, `ResClaim`, `QecFile`. |
| **13** | `FormalRV/QParamSpecQEC/Spec.lean` | `[D]` | **DELETE** `stmtCost`, `costOf`, the old `specQECCostOK`. NEW: `structure QECCost` (15 `Nat` fields); `costOf (S) (env) (p : QECProg)` composed **entirely from the kernel walks** — 11 already exist and are proved, 4 are step 3; `specQECCostOK (f : QecFile) : Bool`; `structOKAt`; `resourceKeysPresent`; `costReadsTheParameter`; `loopsRunAtEveryPoint`. `parseResource` is deleted (the claim is now a `QecFile` field — it had **zero call sites** in the repo). |
| **14** | `FormalRV/QParamQEC/FromQecPins.lean` | `[P]` | `cnotQec_length = 10` and `cnotQec_shape` **survive unchanged** (09 uses the flat `alloc`). Re-express only what `QecBody = QECProg` forces: shape becomes a `spine` literal. Keep all 17 refusal controls. ADD one refusal control per new production and per P1–P12. Re-run and re-record the live-binding experiment at `:243-245`. |
| **15** | `FormalRV/QParamQEC/{Layout,Statements}Pins.lean` | `[P]` | Thread `env`. `xWtAt_out_of_range_is_none` is retained verbatim — it is the model for every `Option`-valued refusal here. |
| **16** | `FormalRV/QEC/Examples/10_…qec` … `23_…qec` | `[D][N]` | The fourteen files of §4. |
| **17** | `FormalRV/QParamSpecQEC/ExamplePins.lean` | `[P][N]` | Fourteen `qec_file_def`s, every `#guard`, every parametric theorem, every negative control (as refused source strings). |
| **18** | `FormalRV/QParamSpecQEC/Pins.lean` | `[P]` | `djRes` **deleted**. The Exercises corpus is re-pinned once the emitter is rewritten (Milestone C). |
| **19** | `latexNotes/parametric/EmitPrettyPrograms.lean` + `cainxu_kernel.pretty` | — | Milestone D: retire `QECProg.pretty`/`QECStmt.pretty` in favour of `QecFile.render`, which emits **this** grammar. Two spellings of one language is two grammars. |

---

## 4. THE FULL EXAMPLE LIST

All in `FormalRV/QEC/Examples/`, continuing from `09`. Key order is fixed everywhere:
`merges, ppms, splits, extracts, rounds, decodes, decodeRounds, allocs, frees, ancTiles, peakTiles, magicDraws, magicStates, factoryTiles, syscalls`.

---

### `10_memory_parametric.qec` — *the round count becomes a parameter*
**Feature:** `params` + `IdxExpr` in every numeric slot + `resource at { … }`.

```
# 10 - 01's MEMORY, WITH THE ROUND COUNT AS A PARAMETER.  Read against 01: ONE literal moved.
#
# Every numeric slot is now an index expression, because `QECStmt.extract`, `QECStmt.magic` and
# `LFactor` were ALWAYS `IdxExpr`-valued and the parser was wrapping each in `.lit`.
#
# WHAT THIS FILE TEACHES IS UNCOMFORTABLE: `extracts` reads 1 at BOTH points.  A STATEMENT TALLY
# CANNOT SEE A PARAMETER.  What moves is `rounds` - `Resource.stmtCycles (.extract r) = r.eval env`
# was always the rounds column, and no `.qec` file could reach it.

params  r

codes:
  M : 1 x rotatedSurface[[9,1,3]]

program[q: 1, c: 8*r, anc: 0]:
  extract M[0][0] rounds=r -> c[0,8*r)
  decode rounds=r c[0,8*r)

resource at { r: 3 }:
  merges: 0, ppms: 0, splits: 0, extracts: 1, rounds: 3
  decodes: 1, decodeRounds: 3, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 1

resource at { r: 27 }:
  merges: 0, ppms: 0, splits: 0, extracts: 1, rounds: 27
  decodes: 1, decodeRounds: 27, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 1
```
**Non-vacuity pin.** `#guard costReadsTheParameter ex10 == true` — two distinct points with `rounds` differing; and `#guard (costOf S (envOf [("r",3)]) ex10.prog).extracts == (costOf S (envOf [("r",27)]) ex10.prog).extracts`, the *pinned demonstration that the statement tally is parameter-blind*. Negative controls (refused source strings): `rounds: 3` at the `r:27` point; a single `at` point with `params` present (P1); `at { r: 3, z: 1 }` (P2); a claim omitting `syscalls` (P3).

---

### `11_memory_loop.qec` — *the loop*
**Feature:** `for lo <= v < hi:` — `QECProg.forRange` reached from a file for the first time.

```
# 11 - THE LOOP.  One change from 10: one r-round extraction became r one-round extractions.
#
# ** THIS FILE IS THE WHOLE POINT OF THE REFACTOR.  `QECProg.nodes` of the parse is 4 at r = 2 and 4
#    at r = 2^20 - "the size of the PRINTED program, independent of every parameter", which is what
#    `QECProg.nodes`' own docstring has claimed since the kernel was written and which no `.qec`
#    file could exhibit while the parse target was a flat `List QECStmt`.
#
# ** NO NEW CONSTRUCTOR.  `forRange` was unreachable from this surface, not absent from the IR.
#
# The syndrome offset is a function of the trip index, so the ranges are disjoint BY CONSTRUCTION -
# the property `09` asserts in prose and nothing has ever checked.

params  n

codes:
  M : 1 x rotatedSurface[[9,1,3]]

program[q: 1, c: 8*n, anc: 0]:
  for 0 <= i < n:
    extract M[0][0] rounds=1 -> c[8*i,8*i+8)
    decode rounds=1 c[8*i,8*i+8)

resource at { n: 2 }:
  merges: 0, ppms: 0, splits: 0, extracts: 2, rounds: 2
  decodes: 2, decodeRounds: 2, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 2

resource at { n: 4 }:
  merges: 0, ppms: 0, splits: 0, extracts: 4, rounds: 4
  decodes: 4, decodeRounds: 4, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 4
```
**Non-vacuity pin.** `#guard QECProg.nodes ex11.prog == 4` — the printed program does not grow with `n`, while `extracts` doubles. That *pair* is the deliverable. Plus the parametric theorem, proved once and never instantiated:
```lean
theorem ex11_extracts (n : Nat) :
    (costOf S (envOf [("n", n)]) ex11.prog).extracts = n :=
  by simpa using (extractsCol.toColumn.loop_uniform _ "i" (.lit 0) (.var "n") _ 1 (by intro i; simp))
```
Negative controls: `extracts: 2` at `n:4`; `c[8*i,8*i+9)` (overlapping trips, P6); `for 0 <= i < 0` at a declared point (P9).

---

### `12_loop_seam.qec` — *a seam per trip, with a scoped ancilla*
**Feature:** `alloc anc[lo,hi):` block scoping — emits `.alloc` … `.free`.

```
# 12 - A SEAM IN THE LOOP.  One change from 11: the body opens and closes a surgery seam.
#
# ** `alloc` NOW EMITS A NODE - IN ITS SCOPED FORM ONLY.  01-09's flat `alloc anc[0,5)` still emits
#    NOTHING and is still header accounting, so those nine files and every pin over them are
#    untouched.  The SCOPED form `alloc anc[lo,hi):` emits `.alloc` ... body ... `.free`, so the
#    board balance is zero by construction and `allocs` is no longer a column that can only read 0.
#
# ** TWO ANCILLA COLUMNS, AND THEY DISAGREE.  `ancTiles` is CUMULATIVE (the `anc:` header) and
#    scales.  `peakTiles` is a MAX (`Resource.progPeakTiles`, `maxOver` on the loop) and does not,
#    because the region is freed each trip.  A model with one column prices a freed region again.

params  n

codes:
  P : 2 x rotatedSurface[[9,1,3]]

program[q: 2, c: 48*n, anc: 5*n]:
  for 0 <= i < n:
    alloc anc[5*i,5*i+5):
      mergedSurface[[18,1,3]] T = merge Z[P[0][0]] Z[P[1][0]] with anc[5*i,5*i+5)
      extract T[0][0] rounds=3 -> c[48*i,48*i+48)
      Z[P[0][0]] Z[P[1][0]] = split T
    decode rounds=3 c[48*i,48*i+48)

resource at { n: 2 }:
  merges: 2, ppms: 2, splits: 2, extracts: 2, rounds: 6
  decodes: 2, decodeRounds: 6, allocs: 2, frees: 2, ancTiles: 10
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 2

resource at { n: 4 }:
  merges: 4, ppms: 4, splits: 4, extracts: 4, rounds: 12
  decodes: 4, decodeRounds: 12, allocs: 4, frees: 4, ancTiles: 20
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 4
```
**Non-vacuity pin.** `allocs` and `frees` are non-zero for the first time in the corpus, and `allocs` acquires the negative control `QParamSpecQEC/Pins.lean:41-49` states cannot exist (`allocs: 0` refused). The sharp one is the peak/cumulative separation: `#guard (costOf S (envOf [("n",4)]) ex12.prog).peakTiles == 5` against `.ancTiles == 20`, with `peakTiles: 20` and `ancTiles: 5` both refused. Plus `theorem ex12_peak_is_5 : ∀ n, 0 < n → progPeakTiles (envOf [("n",n)]) ex12.prog = 5`, by `peak_is_loop_invariant_of_uniform`. `#guard QECProg.nodes ex12.prog == 12`.

---

### `13_gadget_call.qec` — *the seam becomes a named gadget*
**Feature:** `gadget nm(ps):` + `nm(args)` — a call is a nest of one-trip `forRange`s.

```
# 13 - THE SAME SEAM, NAMED.  One change from 12: the body is a gadget and the program calls it.
#
# ** A CALL IS A ONE-TRIP `for`, AND NO CONSTRUCTOR WAS ADDED.  `seam(0,1,0,0)` becomes eight
#    nested one-trip loops: four SNAPSHOT the arguments in unwritable `#`-binders, four bind the
#    formals from the snapshots.  The snapshot half is not decoration - without it, a caller whose
#    loop variable shares a name with an earlier formal silently reads the wrong value, with no
#    parse error and a plausible number.
#
# ** `sumOver s 1 f = f s`, so the cost of a call IS the cost of the body with the formals bound:
#       Column.one_trip : C.val env (.forRange p a (a+1) b) = C.val (upd env p (a.eval env)) b
#    No inliner, no fuel, no `substE`, and nothing that can run out and drop a call to `[]`.
#
# ** A gadget may call only gadgets declared EARLIER.  That is what makes expansion terminate;
#    `.qppm`'s self-recursive `unaryQROMSegCoh` expanded forever at a 2,000,000-frame stack.

codes:
  P : 2 x rotatedSurface[[9,1,3]]

gadget seam(a, b, ab, cb):
  alloc anc[ab,ab+5):
    mergedSurface[[18,1,3]] T = merge Z[P[a][0]] Z[P[b][0]] with anc[ab,ab+5)
    extract T[0][0] rounds=3 -> c[cb,cb+48)
    Z[P[a][0]] Z[P[b][0]] = split T
  decode rounds=3 c[cb,cb+48)

program[q: 2, c: 48, anc: 5]:
  seam(0, 1, 0, 0)

resource:
  merges: 1, ppms: 1, splits: 1, extracts: 1, rounds: 3
  decodes: 1, decodeRounds: 3, allocs: 1, frees: 1, ancTiles: 5
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 1
```
**Non-vacuity pin.** `theorem ex13_costs_what_ex12_costs_at_one : costOf S (envOf [("n",1)]) ex12.prog = costOf S (envOf []) ex13.prog` — naming a body does not change what it costs, in all fifteen keys — **paired with** `#guard QECProg.nodes ex12.prog == 12 ∧ QECProg.nodes ex13.prog == 19`, so the equality is not comparing a term with itself. Negative controls: `seam(0, 1)` (arity); `seam(0, 5, 0, 0)` (block 5 ≥ count 2, refused by `addrOKAt`); a gadget calling itself; a gadget body mentioning a free name `z`; a formal named `n` when `n ∈ params`.

---

### `14_gadget_in_a_loop.qec` — *the call moves inside the loop*
**Feature:** the composition — a gadget call as a loop body, with all four arguments functions of the trip index.

```
# 14 - THE SHAPE EVERY GENERATED `.qec` SHOULD HAVE HAD.
#
# `QECProg.nodes` is 20 at n = 2 and 20 at n = 8, while `merges` is 2 and 8.  `60_GE2021.qec` is
# 11,082 flat lines and 7,258 statements at a TOY parameter point (bits=2, W=1, w=2) because
# `PPMSymN.eventsIn` unrolled every loop and inlined every gadget - a measured ~39x from inlining
# alone - before the emitter ever ran.
#
# ⚠ The declared points are not arbitrary: at n = 9 the address P[2*8+1] = P[17] exceeds count 16
#   and the FILE IS REFUSED.  `addrOK` is checked by EVALUATION at each declared point, which is
#   the honest cost of a symbolic address - and is why two distinct points are a parse condition.

params  n

codes:
  P : 16 x rotatedSurface[[9,1,3]]

gadget seam(a, b, ab, cb):
  alloc anc[ab,ab+5):
    mergedSurface[[18,1,3]] T = merge Z[P[a][0]] Z[P[b][0]] with anc[ab,ab+5)
    extract T[0][0] rounds=3 -> c[cb,cb+48)
    Z[P[a][0]] Z[P[b][0]] = split T
  decode rounds=3 c[cb,cb+48)

program[q: 16, c: 48*n, anc: 5*n]:
  for 0 <= i < n:
    seam(2*i, 2*i+1, 5*i, 48*i)

resource at { n: 2 }:
  merges: 2, ppms: 2, splits: 2, extracts: 2, rounds: 6
  decodes: 2, decodeRounds: 6, allocs: 2, frees: 2, ancTiles: 10
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 2

resource at { n: 8 }:
  merges: 8, ppms: 8, splits: 8, extracts: 8, rounds: 24
  decodes: 8, decodeRounds: 24, allocs: 8, frees: 8, ancTiles: 40
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 8
```
**Non-vacuity pin.** `#guard QECProg.nodes ex14.prog == 20` — identical at both points while `merges` quadruples. `theorem ex14_merges : ∀ k, 0 < k → (costOf S (envOf [("n",k)]) ex14.prog).merges = k`, by `progMerges_forRange_uniform` ∘ `Column.one_trip`. Negative control (the address one, and it is the point): the same file with a third point `at { n: 9 }` is **REFUSED**.

---

### `15_if_guard.qec` — *a compile-time conditional*
**Feature:** `if <guard>:` — a `forRange` with a 0/1 Iverson bound.

```
# 15 - THE LAST TRIP IS SKIPPED.  One change from 14: the call is guarded.
#
# ** AN `if` IS A `for` WITH A 0/1 BOUND, AND NO `ite` CONSTRUCTOR WAS ADDED.  `i < n-1` becomes
#    the `IdxExpr` `1 - (1 - ((n-1) - i))`.  Truncated subtraction is the only arithmetic this
#    needs and `IdxExpr.eval` has had it since the type was written:
#       ltI x y = 1 - (1 - (y - x))        eqI x y = 1 - ((x - y) + (y - x))
#    The cost law is the loop law:  cost(if g: A) = g * cost(A).  EXACT, not an upper bound.
#
# ** THE DESUGARED BINDER IS `#g<line>`.  `#` opens a comment and `clean` strips it, so no source
#    line can name it and no user index can capture it.  It is also how the must-run check tells a
#    USER loop (which must run at every declared point) from a GUARD (which may not).

params  n

codes:
  P : 16 x rotatedSurface[[9,1,3]]

gadget seam(a, b, ab, cb):
  alloc anc[ab,ab+5):
    mergedSurface[[18,1,3]] T = merge Z[P[a][0]] Z[P[b][0]] with anc[ab,ab+5)
    extract T[0][0] rounds=3 -> c[cb,cb+48)
    Z[P[a][0]] Z[P[b][0]] = split T
  decode rounds=3 c[cb,cb+48)

program[q: 16, c: 48*n-48, anc: 5*n-5]:
  for 0 <= i < n:
    if i < n-1:
      seam(2*i, 2*i+1, 5*i, 48*i)

resource at { n: 2 }:
  merges: 1, ppms: 1, splits: 1, extracts: 1, rounds: 3
  decodes: 1, decodeRounds: 3, allocs: 1, frees: 1, ancTiles: 5
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 1

resource at { n: 8 }:
  merges: 7, ppms: 7, splits: 7, extracts: 7, rounds: 21
  decodes: 7, decodeRounds: 21, allocs: 7, frees: 7, ancTiles: 35
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 7
```
**Non-vacuity pin.** `#guard (costOf S (envOf [("n",8)]) ex15.prog).merges == 7` against `#guard (costOf S (envOf [("n",8)]) ex14.prog).merges == 8` — the guard removes **exactly one** seam at the same parameter point, so `if` is not decorative. `#guard loopsRunAtEveryPoint ex15 == true` (the `#g` binder exempt, the user's `i` loop not). Negative controls: `merges: 8` at `n:8`; guard `i <= n-1` (never skips) makes the claim false; `anc: 5*n` refused by C27.

---

### `16_if_else.qec` — *the other branch*
**Feature:** `else:` at exactly the `if`'s indent — the complementary Iverson loop.

```
# 16 - DEEP OR SHALLOW, NEVER BOTH AND NEVER NEITHER.  One change from 15: an `else:` arm.
#
# ** `if g: A else: B` is `for #g16 in 0..g: A` then `for #e16 in 0..1-g: B`.  Both branches are in
#    the term; exactly one has a positive trip count, because `g + (1-g) = 1` on a 0/1 bound.
#
# ** THE PEAK COLUMNS DO NOT ALL BRANCH.  `progPeakTiles` is a `maxOver` and `maxOver s 0 f = 0`, so
#    it DOES.  `progFactoryTiles` ignores the trip count by construction, so a bank named in a dead
#    branch STILL COUNTS.  That is the conservative direction a reference monitor must err in, and
#    this comment is the only warning a reader gets - so it is stated here rather than buried.
#
# ⚠ `else:` must sit at exactly the `if`'s indent.  A dedented `else:` is a parse error, not a
#   silently detached block.

params  n

codes:
  P : 16 x rotatedSurface[[9,1,3]]

gadget seam(a, b, ab, cb):
  alloc anc[ab,ab+5):
    mergedSurface[[18,1,3]] T = merge Z[P[a][0]] Z[P[b][0]] with anc[ab,ab+5)
    extract T[0][0] rounds=3 -> c[cb,cb+48)
    Z[P[a][0]] Z[P[b][0]] = split T
  decode rounds=3 c[cb,cb+48)

program[q: 16, c: 48*n-24, anc: 5*n-5]:
  for 0 <= i < n:
    if i < n-1:
      seam(2*i, 2*i+1, 5*i, 48*i)
    else:
      extract P[2*i][0] rounds=3 -> c[48*i,48*i+24)
      decode rounds=3 c[48*i,48*i+24)

resource at { n: 2 }:
  merges: 1, ppms: 1, splits: 1, extracts: 2, rounds: 6
  decodes: 2, decodeRounds: 6, allocs: 1, frees: 1, ancTiles: 5
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 2

resource at { n: 8 }:
  merges: 7, ppms: 7, splits: 7, extracts: 8, rounds: 24
  decodes: 8, decodeRounds: 24, allocs: 7, frees: 7, ancTiles: 35
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 8
```
**Non-vacuity pin.** `extracts` = n while `merges` = n−1: the two columns move apart, so the else arm is genuinely counted and is not being absorbed by the then arm. And C26 only holds if BOTH branches are walked — the else branch's `48*(n-1)+24` exceeds the then branch's `48*(n-1)`, so `c: 48*n-48` is **refused**. Negative controls: `extracts: 7` at `n:8` (forgetting the else); a dedented `else:`.

---

### `17_triangular.qec` — *the nest whose inner bound is the outer index*
**Feature:** nested loops with a non-uniform body — the case where `trips × body` is WRONG.

```
# 17 - THE IQFT LADDER SHAPE.  WHERE THE SHORTCUT IS ILLEGAL.
#
# Every example so far had a uniform body, so `cost = trips x cost(body)` and the proof was one
# application of `Column.loop_uniform`.  Here the inner bound IS the outer index and that
# hypothesis fails:
#
#     exact:  0 + 1 + ... + (m-1) = m(m-1)/2          naive:  m x (body at i = 0) = 0
#
# `Resource.triangular_exact_vs_naive` already proves that pair as a Lean fixture (exact 3, naive
# 0).  THIS FILE IS THAT FIXTURE AT THE SURFACE, and it is why every cost walk on this rail is a
# `sumOver` and not a product.  A language that could only express `trips x body` prices this
# program at ZERO.
#
# The syndrome packing is i*i + j: for j < i the offsets lie in [i*i, (i+1)*(i+1)), so distinct
# outer trips cannot collide.  Disjointness is CHECKED at each declared point.

params  m

codes:
  Q : 8 x rotatedSurface[[9,1,3]]

program[q: 8, c: 8*(m*m - m), anc: 0]:
  for 0 <= i < m:
    for 0 <= j < i:
      extract Q[j][0] rounds=1 -> c[8*(i*i+j),8*(i*i+j)+8)
      decode rounds=1 c[8*(i*i+j),8*(i*i+j)+8)

resource at { m: 3 }:
  merges: 0, ppms: 0, splits: 0, extracts: 3, rounds: 3
  decodes: 3, decodeRounds: 3, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 3

resource at { m: 5 }:
  merges: 0, ppms: 0, splits: 0, extracts: 10, rounds: 10
  decodes: 10, decodeRounds: 10, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 10
```
**Non-vacuity pin — the negative control IS the point.** `extracts: 0` (the value the `trips × body@i=0` shortcut computes) is REFUSED, and `extracts: 6` at `m:3` (`m(m-1)`, the off-by-two reading) is REFUSED. Companion refutation, so the shortcut's side condition is shown load-bearing rather than assumed:
```lean
theorem ex17_body_is_not_uniform :
    extractsCol.val (upd e "i" 1) ex17.inner ≠ extractsCol.val (upd e "i" 2) ex17.inner := by decide
```
`#guard QECProg.nodes ex17.prog == 5` — identical to a uniform nest, so the nest costs nothing in printed size.

---

### `18_when_parity.qec` — *the seam's operator is chosen at run time*
**Feature:** `= when parity[c[k]] merge A : B` — `QECStmt.condMerge`, which no `.qec` file could ever contain.

```
# 18 - LITINSKI'S SELECTIVE DESTRUCTION, ON 09's CNOT.  Read against 09.
#
# ** NO NEW NODE, AND THE COST ARM WAS ALREADY THERE.  `QECStmt.condMerge (sel) (tgtT) (tgtE)` has
#    existed since the kernel was written - the one adaptive primitive the pi/8 block needs - and
#    `Resource.stmtMerges` has always had an arm for it.  There was simply no production that could
#    reach either.  This file is the production.
#
# ** `merges: 1`, NOT 2.  `stmtMerges`' own docstring: "a `condMerge` opens exactly ONE seam".
#    Writing the two branches as two sequential merges scores 2 - that is the sibling control.
#
# ** BOTH BRANCHES MUST NAME THE SAME PATCHES; ONLY THE AXES MAY DIFFER, AND THAT IS CHECKED.
#    It is what makes `evalStmt`'s grounding EXACT here: a `condMerge` grounds to a merge over the
#    UNION of both branches' patches, and when the branches name the same patches the union is not
#    an over-approximation at all.
#
# ** `parity[c[0]]` must name a bit a PRECEDING `decode` covered.  That is the feed-forward
#    discipline, reaching a file rather than a hand-built term.

codes:
  P : 3 x rotatedSurface[[9,1,3]]

program[q: 3, c: 72, anc: 5]:
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)

  alloc anc[0,5):
    mergedSurface[[18,1,3]] T0 = when parity[c[0]] merge Z[P[1][0]] Z[P[2][0]] : X[P[1][0]] X[P[2][0]] with anc[0,5)
    extract T0[0][0] rounds=3 -> c[24,72)
    Z[P[1][0]] Z[P[2][0]] = split T0
  decode rounds=3 c[24,72)

resource:
  merges: 1, ppms: 1, splits: 1, extracts: 2, rounds: 6
  decodes: 2, decodeRounds: 6, allocs: 1, frees: 1, ancTiles: 5
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 2
```
**Non-vacuity pin.** First file whose `merges` comes from the `condMerge` arm, so that arm stops being dead. The **separating** control is a sibling `18b_when_parity_unrolled.qec` writing the two branches as two sequential merges: `#guard (costOf S e ex18.prog).merges ≠ (costOf S e ex18b.prog).merges` (1 vs 2, with `allocs` 1 vs 2 and `ancTiles` 5 vs 10) — the adaptive primitive is genuinely cheaper and the surface can now say so. Negative controls: branches naming different addresses (P12); `parity[]` empty; the `decode rounds=3 c[0,24)` line deleted (P7).

---

### `19_merge_batch.qec` — *one seam, two logical products*
**Feature:** `= mergeBatch A & B with anc[…)` — `QECStmt.mergeBatch`, and the first file where `merges ≠ ppms`.

```
# 19 - HIGH-RATE SURGERY.  One change from 05: one seam measures TWO logical operators at once.
#
# ** THE FIRST FILE IN THE CORPUS WHERE `merges` AND `ppms` DIFFER: 1 against 2.  That difference IS
#    the Cain-Xu App. C.1 speedup, and `Resource.stmtPPMs` was written as a SECOND counter for
#    exactly this reason.  It was invisible while no surface could build a `mergeBatch`: with only
#    `mergeOp` reachable the two counters agree on every file, and two counters agreeing on the
#    same number is not agreement.
#
# ⚠ THIS IS A DELIBERATE RE-BASELINE.  `QParamSpecQEC/Spec.lean`'s deleted `stmtCost` priced a batch
#   at one merge PER TARGET, arguing that counting the statement "would make the whole point of
#   batching invisible in the number".  That point is now carried by `ppms`, and `merges` means
#   seams - the meaning `Resource.stmtMerges`, the routing monitor and `Audit` already use.
#
# ⚠ The ancilla width 13 is DECLARED, not derived.  `mergeAncData` exists, is proved, and still has
#   no consumer on this rail.  See WHAT STAYS UNCHECKED.

codes:
  B : 1 x lp39[[39,7,?]]

program[q: 7, c: 108, anc: 13]:
  alloc anc[0,13):
    lp39[[39,7,?]] T0 = mergeBatch Z[B[0][1]] Z[B[0][2]] & Z[B[0][3]] Z[B[0][4]] with anc[0,13)
    extract T0[0][0] rounds=3 -> c[0,108)
    Z[B[0][1]] Z[B[0][2]] & Z[B[0][3]] Z[B[0][4]] = split T0
  decode rounds=3 c[0,108)

resource:
  merges: 1, ppms: 2, splits: 1, extracts: 1, rounds: 3
  decodes: 1, decodeRounds: 3, allocs: 1, frees: 1, ancTiles: 13
  peakTiles: 13, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 1
```
**Non-vacuity pin.** `theorem ex19_merges_ne_ppms : (costOf S e ex19.prog).merges ≠ (costOf S e ex19.prog).ppms` — the first witness in the tree that the two columns are not the same function. Separating control: the same operators as two sequential ordinary merges score `merges: 2, ppms: 2, allocs: 2`. Negative controls: `& Z[B[0][2]] Z[B[0][4]]` (overlapping logical support, P11); a one-target batch; `lp39[[78,7,?]]` refused by C12 (summing per operand rather than per distinct patch is exactly the double-count that check exists to catch).

---

### `20_factory_magic.qec` — *magic comes from a declared bank*
**Feature:** the `factories:` section, and `syscall magic |T> xN` bound to it.

```
# 20 - MAGIC, PRICED PHYSICALLY.  One change from 11: a magic draw per trip, from a declared bank.
#
# ** A FACTORY IS A DECLARATION, NOT A STATEMENT, and it goes where `codes:` goes for the same
#    reason: a bank is a standing piece of the machine, not something the program does.
#    `QECStmt.magic` was always a DRAW; it stays one.  No constructor was added.
#
# ** WHAT MAKES THE SECTION NON-DECORATIVE.  `syscall magic |CCZ> x1` in this file is REFUSED: no
#    declared bank makes one.  `Device.factoryCount` has existed all along and `Audit.audit` never
#    read it.  `fac: 48` is a header total the parser holds the DECLARATION to (4 x 12), exactly as
#    `q:`/`c:`/`anc:` work.
#
# ** `factoryTiles` IS 48 AT BOTH POINTS AND DOES NOT SCALE.  `progFactoryTiles`' `forRange` arm
#    ignores the trip count by construction: a bank drawn from n times is still one bank.

params  n

codes:
  P : 1 x rotatedSurface[[9,1,3]]

factories:
  TF : 4 x |T> tiles=12 period=6

program[q: 1, c: 24*n, anc: 0, fac: 48]:
  for 0 <= i < n:
    syscall magic |T> x1
    extract P[0][0] rounds=3 -> c[24*i,24*i+24)
    decode rounds=3 c[24*i,24*i+24)

resource at { n: 2 }:
  merges: 0, ppms: 0, splits: 0, extracts: 2, rounds: 6
  decodes: 2, decodeRounds: 6, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 2, magicStates: 2, factoryTiles: 48, syscalls: 4

resource at { n: 5 }:
  merges: 0, ppms: 0, splits: 0, extracts: 5, rounds: 15
  decodes: 5, decodeRounds: 15, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 5, magicStates: 5, factoryTiles: 48, syscalls: 10
```
**Non-vacuity pin.** `magicStates` scales (2 → 5) while `factoryTiles` does not (48 → 48) — two columns fed by the SAME declaration, moving differently, so neither is a restatement of the other. `theorem ex20_banks_ok : FactoryDeclOK ex20.factories`, discharged from the parse conditions. `#guard (costOf S (envOf [("n",0)]) ex20.prog).factoryTiles == 48` — the bank is on the board even when the program draws nothing. Negative controls: `|CCZ> x1` (P8); `TF : 0 x`; `tiles=0`; `period=0`; `fac: 12`; `factoryTiles: 96`.

---

### `21_magic_batched.qec` — *states, not statements*
**Feature:** a symbolic magic count, `syscall magic |T> x(2*n)`.

```
# 21 - THE SAME MAGIC, DRAWN ONCE.  One change from 20: `x1` in a loop becomes `x(2*n)` at once.
#
# ** THE CONTROL.  `magicDraws` reads 1 at BOTH points.  `magicStates` reads 6 and 10.  A model in
#    which those are one column cannot tell these two files apart - and today they ARE one column:
#    `stmtCost` discards `magic`'s `IdxExpr` count entirely, so `60_GE2021.qec`'s 378 separate `x1`
#    lines and a single `syscall magic |T> x378` score the SAME.  The corpus reads correctly only
#    because the emitter hard-wires `x1`.
#
# ** The count is checked POSITIVE at every declared point, not merely syntactically non-zero:
#    `x(n-3)` at n = 3 is a draw of nothing and is refused.

params  n

codes:
  P : 1 x rotatedSurface[[9,1,3]]

factories:
  TF : 4 x |T> tiles=12 period=6

program[q: 1, c: 24, anc: 0, fac: 48]:
  syscall magic |T> x(2*n)
  extract P[0][0] rounds=3 -> c[0,24)
  decode rounds=3 c[0,24)

resource at { n: 3 }:
  merges: 0, ppms: 0, splits: 0, extracts: 1, rounds: 3
  decodes: 1, decodeRounds: 3, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 1, magicStates: 6, factoryTiles: 48, syscalls: 2

resource at { n: 5 }:
  merges: 0, ppms: 0, splits: 0, extracts: 1, rounds: 3
  decodes: 1, decodeRounds: 3, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 1, magicStates: 10, factoryTiles: 48, syscalls: 2
```
**Non-vacuity pin.** `magicStates: 1` — the value a statement tally computes — is REFUSED at both points, and `magicStates` is the ONLY key that moves between them. Pinned at a **non-zero** witness (two counters agreeing on zero is not agreement): `#guard (costOf S (envOf [("n",3)]) ex21.prog).magicDraws == 1 ∧ (costOf S (envOf [("n",3)]) ex21.prog).magicStates == 6`. Negative controls: `x(n-3)` at `n:3`; the `factories:` section deleted.

---

### `22_corridor.qec` — *the routing corridor is requested and handed back*
**Feature:** `syscall request route[row,col0,w)` / `syscall release` — the last two dead `QECStmt` arms.

```
# 22 - THE CORRIDOR IS REQUESTED AND HANDED BACK.  One change from 13: the seam is bracketed.
#
# ** `QECStmt.request` and `QECStmt.release` are the two arms whose docstring says the syscall "is
#    part of the program text, not an effect performed beside it" - and no `.qec` file could write
#    either, so every shipped `.qec` merged without a grant.
#
# ** WITH THIS FILE, ALL ELEVEN `QECStmt` ARMS HAVE A PRODUCTION.  Five did before.  No cost column
#    is structurally dead any more.
#
# ⚠ THE THREE BANDS ARE A DECLARED CONVENTION, NOT A FLOORPLAN.  `.qec` models no 2-D geometry.
#   Row 0 is data (which `.qec` does not place), row 1 is the ancilla band, row 2 is routing.  What
#   IS checked is that live `anc[lo,hi)` ranges are pairwise disjoint at every declared point.

codes:
  P : 2 x rotatedSurface[[9,1,3]]

program[q: 2, c: 48, anc: 5]:
  syscall request route[2,0,5)
  alloc anc[0,5):
    mergedSurface[[18,1,3]] T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
    extract T0[0][0] rounds=3 -> c[0,48)
    Z[P[0][0]] Z[P[1][0]] = split T0
  decode rounds=3 c[0,48)
  syscall release

resource:
  merges: 1, ppms: 1, splits: 1, extracts: 1, rounds: 3
  decodes: 1, decodeRounds: 3, allocs: 1, frees: 1, ancTiles: 5
  peakTiles: 5, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 3
```
**Non-vacuity pin.** `#guard Syscall.syscallOK ex22.prog == true`, with the negative control deleting the `syscall request` line and giving `false` — the file now satisfies the reference monitor's grant discipline rather than bypassing it. Completeness pin: `#guard producibleArms == 11`. ⚠ `peakTiles: 5` and not 10 — `progPeakTiles` takes a `max` over a `seq`, so a corridor and an ancilla region live at the same time are not summed. Stated in WHAT STAYS UNCHECKED, and pinned here so nobody quotes it as a footprint.

---

### `23_wrong_resource_control.qec` — *a file that parses and lies*
**Feature:** none. This is the refutation.

```
# 23 - IDENTICAL TO 11 EXCEPT FOR ONE NUMBER, AND IT MUST BE RED.
#
# Every other file in this directory is green.  A gate that is green on everything is not a gate,
# so this file exists to be refused: `extracts: 5` against a program that extracts four times.
#
# ⚠ IT PARSES.  The `.qec` reader binds the claim into `QecFile.claims`; the REFUSAL happens at the
#   spec layer, on a bound constant - the same two-reader split the `.prog` rail uses.
#
# ⚠ AND THE STANDING VACUITY CONTROL.  01-09 carry no `resource` block at all, so `specQECCostOK`
#   is TRUE on all nine of them - vacuously.  `resourceKeysPresent` is what makes that visible, and
#   no file in this directory may be called checked without it.

params  n

codes:
  M : 1 x rotatedSurface[[9,1,3]]

program[q: 1, c: 8*n, anc: 0]:
  for 0 <= i < n:
    extract M[0][0] rounds=1 -> c[8*i,8*i+8)
    decode rounds=1 c[8*i,8*i+8)

resource at { n: 2 }:
  merges: 0, ppms: 0, splits: 0, extracts: 2, rounds: 2
  decodes: 2, decodeRounds: 2, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 2

resource at { n: 4 }:
  merges: 0, ppms: 0, splits: 0, extracts: 5, rounds: 4
  decodes: 4, decodeRounds: 4, allocs: 0, frees: 0, ancTiles: 0
  peakTiles: 0, magicDraws: 0, magicStates: 0, factoryTiles: 0, syscalls: 4
```
**Non-vacuity pin — the three-part set, at a non-zero witness.** (1) `#guard specQECCostOK ex23 == false`; (2) `#guard specQECCostOK ex11 == true` — a sibling differing in exactly one key is ACCEPTED, so the refusal is attributable to the number and not to a checker that rejects everything; (3) `#guard (resourceKeysPresent ex23).length == 15` — the file claims something, so this is not the vacuous pass. Plus the standing control on the shipped nine: `#guard resourceKeysPresent ex01 == [] ∧ specQECCostOK ex01 == true` — **true, and worth nothing**.

---

## 5. IMPLEMENTATION SEQUENCE

Every step ends with a live-negative-control experiment. **⚠ A `.qec` edit changes nothing Lake tracks — importers replay, and a `touch` is not enough because the trace is a content hash. Each control below therefore edits the `.qec` AND makes a content change to the `.lean` that reads it.**

### STEP 0 — MAKE THE LAYER EXECUTE (do this before any grammar work)
**First concrete step:** add four lines to `FormalRV/QEC.lean`:
```lean
import FormalRV.QEC.Exercises.Corpus
import FormalRV.QParamSpecQEC.Spec
import FormalRV.QParamSpecQEC.Pins
```
then `lake build FormalRV`. Add `lake env lean FormalRV/QParamSpecQEC/Pins.lean` to CI, and the two scan roots to `check_one_syntax_per_layer.py`.

**Negative control that proves it is live:** change `10_DJ.qec:192`'s `merges: 16` to `merges: 17`; add a blank-line content change to `QParamSpecQEC/Pins.lean`; `lake env lean FormalRV/QParamSpecQEC/Pins.lean` must **exit 1**. Restore both; must exit 0. *Until this exits 1, the entire QEC spec layer is a document.* Expect `maxRecDepth 100000` to still be needed for the two large programs.

### STEP 1 — one index reader
Move `parseIdx` to `QEC/Parametric/IdxRead.lean`; repoint `QParamSys/Parser.lean`.
**Control:** `#sys_roundtrip` on the System listings must stay byte-identical; then break one `opInfo` precedence and confirm `QParamSys/RoundTrip.lean`'s pin turns red.

### STEP 2 — the four new columns and the `FrameCol` laws
`Kernel/CostColumns.lean` `[D]`, `Kernel/Columns.lean` `[P]`, `ShorD25.lean` import.
**Control:** `Column.one_trip` must close `progMerges env (.forRange "p" (.lit 3) (.lit 4) (.stmt (.mergeOp []))) = progMerges (upd env "p" 3) (.stmt (.mergeOp []))` by the stated route; and `#guard progExtracts e triNest == 3` against `#guard 3 * progExtracts (upd e "i" 0) triBody == 0` — the shortcut refuted on the new column.

### STEP 3 — symbolic indices, flat parse target unchanged
`Layout.lean`, `Statements.lean`, `Parser.lean`. `parseProgram` still returns the 4-tuple; `qec_def` unchanged.
**Control:** `cnotQec_shape` and all 17 `FromQecPins` refusals must be **byte-for-byte green**. Then perturb `09_cnot_surface_d3.qec` (`c[0]`→`c[7]`) + content-change `FromQecPins.lean` → exit 1; restore → exit 0. *This is the step where 01–09 must not move.*

### STEP 4 — `QecFile`, `QECProg`, `qec_file_def`
`Ast.lean` `[D][N]`, `ParserProgram.lean`, `FromQec.lean`. `QecBody := QECProg`. Grammar still flat: no `for`, no `gadget`, no `if`.
**Control:** every one of 01–09 parses and `costOf` reproduces today's five numbers on the keys that existed. `#guard (costOf S (envOf []) ex09.prog).allocs == 0` — the flat `alloc` still emits nothing.

### STEP 5 — the three structural productions
`for`, then `alloc … :`, then `gadget`/call, then `if`/`else`. Ship examples **10 → 16** as each lands.
**Control per production:** the file's `QECProg.nodes` `#guard` (a wrong desugaring changes it); plus one refused source string per production; plus, for the call, `ex13_costs_what_ex12_costs_at_one` **and** the `nodes` inequality that stops it comparing a term with itself.

### STEP 6 — the four leaf productions
`condMerge`, `mergeBatch`, `factories:`+`magic xN`, `request`/`release`. Ship **17 → 23**.
**Control:** `#guard producibleArms == 11`; `merges ≠ ppms` on 19; `syscallOK` red when 22's request line is deleted.

### STEP 7 — MILESTONE B (only when the first bit-guard is needed)
Append `IdxExpr.div`/`.mod` **at the end** of the inductive (a mid-inductive insert makes stale oleans misread a constructor as its neighbour and produce a plausible number, not an error). Extend the 8 matchers + the lexer. Full rebuild, mandatory.
**Control:** `#guard (IdxExpr.mod (.lit 7) (.lit 2)).eval e == 1` and a `.qppm` `if (s >> i) % 2 = 1:` transporting.

### STEP 8 — MILESTONE C, the emitter
`scripts/EmitQecExercises.lean` cannot run today (`:47` reads `FormalRV/QParamSpec/QParam/{nm}.prog`, a directory that no longer holds `.prog` files). A structure-preserving emitter must consume `PPMSymN` and **never call `eventsIn`** — but then it never sees `PPMStmt.useT`, which `lowerRotN` manufactures downstream, so `syscall magic` must be derived from `PPMSymN.prepMagic`/`ppmRot` instead. Needs `ofGExpr : GExpr → Except String IdxExpr` (refusing `.idx`).
**Control:** re-emit `10_DJ.qec` and pin `QECProg.nodes` constant in `n` against today's `#guard dj.length == 124`.

---

## 6. WHAT STAYS UNCHECKED

1. **The point-check weakening is real.** C16, C25/26/27, `addrOK`, magic positivity, and both new disjointness checks are `Nat` arithmetic. Under loops they can only be verified by **evaluation at the declared points**, which is `O(trips)` — exactly the caveat `sumOver_costs_one_step_per_trip` (`Resource.lean:323`) already states. A `.qec` at RSA parameters is structurally checked only at toy points. ≥2 points is a parse condition partly to blunt this; it does not remove it. C11 and C17 get *stronger* (syntactic `IdxExpr` equality); the arithmetic ones get weaker.
2. **Ancilla widths are still declared, never derived.** `mergeWt`/`mergeAncData`/`mergeAncCheck` remain with no non-pin consumer. The hand-written examples' `w−1` convention and the generated corpus's `(operands−1) × 29` convention still coexist in one corpus and nothing compares either to a model. Example 19's `anc: 13` says so on its face.
3. **The merged block's check count is MODELLED** as Σ operand checks (`ParserProgram.lean:68-71`). Every syndrome width and every `c:` total inherits that first-order approximation. The merged block's `k` and `d` are declared and unverified.
4. **`peakTiles` maxes over a `seq`, it does not sum.** A corridor and an ancilla region held simultaneously (example 22) report 5, not 10. `progFactoryTiles` likewise ignores the trip count and counts a bank named in a dead `if` branch. Both are conservative in the direction a reference monitor must err, and both are stated in-file.
5. **Loop ORDER is erased.** `.qec` has one loop spelling; a `.qppm` `headfirst` or descending loop normalises to it. Sound for all fifteen columns (every one is a sum or a max, and both are order-blind) and **unsound for anything order-sensitive** — `Residency.progLedger` above all. If a residency key is ever added to the `resource` line, this becomes a live defect.
6. **"Any `.qppm` compiles" is false, on two named axes.** `GExpr.idx` (array-valued parameters — `synthAnc[j+1]`, `tSynth[j]`) has no `IdxExpr` image and none is proposed; closing it means an `ArrEnv` argument on `IdxExpr.eval` across 63 files. And until Milestone B, `GPred.testBit` does not transport. `ofGExpr` refuses both **by name**, never approximating.
7. **The `when parity` production is narrower than `.qppm`'s `when`.** Both branches must be one merge over the same addresses. A `.qppm` `when c[k]: frame X q[..]` compiles to **nothing** here — correct, since a Pauli-frame update costs zero physical operations, but it is an OBLIGATION that the body is frame-only and nothing in this design discharges it. That must be discharged at PPM.
8. **The bands are a convention, not a floorplan.** `.qec` places nothing in 2-D. Row 0/1/2 is a naming discipline that makes the three kinds of region trivially non-overlapping; what is actually checked is 1-D range disjointness within the ancilla band.
9. **`FactoryDeclOK` is not `SyscallSpecOK`.** `Resource.SyscallSpecOK.factory_pos` quantifies over both `MagicKind` arms; a file declaring one species cannot satisfy it. There is no scheduler at this layer — `magicStates` and `factoryTiles` say nothing about whether the bank can keep up, and no `magicCycles` key is claimed.
10. **No `physQubits`, `cnots` or `duration` key.** `totalPhys`/`stabCx`/`idleCxOver` need the `CSSCode`, which `QecFile` deliberately does not reflect (a `bb18` reflection crashed the kernel at 647 s). Duration needs a schedule this surface does not express. That remains the gap `ResourceModel.lean:11-13` names, and this plan does not pretend to close it.
11. **Nothing here is semantics, by charter.** `MagicWeld.lean:31-34` — "there is no state-level denotation of `QECProg` anywhere in this repository" — remains true. Every number is conditional on the compilation being correct, which is assumed at PPM.
12. **The `merges`-for-a-batch re-baseline is a deliberate meaning change**, resolving a live in-tree contradiction between `Spec.stmtCost` and `Resource.stmtMerges`. Nothing outside `QParamSpecQEC` reads the old number today, but the change should be called out in the commit message, not discovered later.
---

# §7 `ppmrotQEC` — A DECLARED ROTATION, AND WHY THAT IS FORCED

*Owner-adjudicated 2026-08-24. Supersedes anything above that treats a `ppmrot` as unlowerable.*

## 7.1 The instruction

```
ppmrotQEC(pi/2^(j+1)) Z[Q[q0][0]] with tSynth[j+1] magic states anc[0, synthAnc[j+1]) c[0, synthBits[j+1])
```

Structurally the `.qppm` line, with the two QEC substitutions: the operand is a **logical address**
`Z[Q[q0][0]]` rather than a wire `Z q[q0]`, and the ancilla range names **logical patches** rather
than physical qubits.

## 7.2 ⚠ IT IS NOT A PRIMITIVE — it desugars, and `QECStmt` stays at 11 arms

```
ppmrotQEC(pi/2^e) Z[Q[q0][0]] with m magic states anc[lo,hi) c[cl,ch)
  ⇓
alloc anc[lo, hi):
  for 0 <= k < m:
    magic |T> x1 -> anc[lo+k, lo+k+1)
    merged[[18,1,3]] R = merge Z[Q[q0][0]] Z[A[lo+k][0]] with anc[lo+k, lo+k+1):
      extract R[0][0] rounds=3 -> c[cl + k*w, cl + (k+1)*w)
      decode  rounds=3          c[cl + k*w, cl + (k+1)*w)
```

giving, straight from the loop law, `magic = merges = extracts = decodes = m` and `allocs = 1`.

**This is a RESOURCE identity, not a synthesis commitment.** What a synthesis choice varies is the
Clifford tail, and Cliffords cost zero at this layer — the same reason `QECStmt` has no frame node.
What it does not vary is that consuming one `|T⟩` is one teleportation seam.

⚠⚠ **IT DOES NOT GENERALISE TO `|CCZ⟩`.**  `QecStmtS.magicCCZ` consumes ONE magic state through
THREE joint merges, so there `magic ≠ merges` and this desugaring would misprice it by 3×.
`useCCZ` is a different instruction and stays one.

## 7.3 ★★ WHY THE ANGLE IS DECLARED RATHER THAN EXPANDED — the owner's ruling, with the measurement

> *"In principle this primitive could be lowered — especially when the angle becomes concrete, you
> should generate a concrete program. The problem is that when the angle is symbolic, we don't have
> a way to explicitly write down the sequence of the T/Clifford program, even symbolically. So this
> is not a sloppy decision, but a necessary tradeoff. Good news is that we don't lose the exactness
> in terms of resource verification."*

**Measured, and it confirms the ruling.** `tSynth`, `synthAnc`, `synthBits` and `synthEps` are
**defined nowhere** in the `.prog` or `.qppm` corpus — they are FREE ARRAY PARAMETERS. That is not
an omission: the T-count of a `pi/2^e` rotation depends on the SYNTHESIZER and its error budget,
which is why `synthEps` travels beside `tSynth`. It is **data, not a formula**.

⚠ `Descent/LowerRotN.rotAncN` gives `e − 2` magic wires at depth `e ≥ 4`, and it is tempting to read
that as the closed form the declaration could be replaced by. **It is not.** That is the count for
the EXACT adaptive cascade; an approximate small-angle synthesis has no such expression.

## 7.4 ★★ THE OBLIGATION THAT KEEPS §7.3 HONEST

A declared form never compared against a concrete one can declare anything.  So:

> **At a CONCRETE angle, `ppmrotQEC` must still lower concretely, and the two must AGREE.**

`LowerRotN` already carries the concrete path — depth 2 → 1 magic, depth 3 → 1, depth `k+4` →
`k+3`.  The pin is therefore:

```lean
-- at every ground exponent e in a checked window, the DECLARED cost equals the CONCRETE lowering's
theorem ppmrotQEC_declared_agrees_with_concrete (e : Nat) (he : e ≤ 8) :
    declaredMagic (ppmrotQEC_at e) = rotAncN (rotAt e) := by decide
```

⚠ Without this, §7.2's `m` is a number the file supplies to itself and nothing checks — the exact
shape of the defect `qec_resource_def` was written to close for the `resource` line.

## 7.5 THE ARRAY PARAMETER IS THEREFORE UNAVOIDABLE

Because the counts are data, `IdxExpr` must be able to NAME a table entry:

```
IdxExpr.arr (name : String) (i : IdxExpr)
IdxExpr.eval (env : String → Nat) (aenv : ArrEnv := []) : IdxExpr → Nat
```

★ The defaulted `aenv` is copied verbatim from `GExpr.eval` (`QParam/GateLang.lean:78`), which
solved this same problem one layer up.  **The default is what keeps the blast radius small**: every
existing `IdxExpr.eval` call site compiles unchanged, and only the exhaustive `match`es on
`IdxExpr` need a new arm.

And the `.qec` file names its own tables, so the artifact stays self-contained:

```
params  j, q0
arrays  tSynth, synthAnc, synthBits
witness j=2, q0=0, tSynth=[0,0,1,1,2,3], synthAnc=[0,0,1,1,2,3], synthBits=[0,0,2,2,4,6]
```

⚠ A `.qec` that referenced `tSynth[j+1]` without declaring the table would denote nothing to a human
reading it — the artifact must not depend on an environment supplied somewhere else.

## 7.6 WHAT THIS DOES TO THE CORPUS

| | files |
|---|---|
| lower with zero refusals | 8 of 14 — `20_Grover`, `30_MeasAdder`, `ex_DJ`, `ex_Grover`, `ex_MeasAdder`, `cuccaro`, `gidney`, `modmult` |
| need only `IdxExpr.arr` | 4 — `01_primer`, `10_DJ`, `60_GE2021`, `70_Gidney2025` (the `ppmrot` files) |
| need `arr` **and** a bit test | 2 — `40_Lookup`, `ex_Lookup`: `if (T[tOff+base] >> W-1-j) % 2 = 1` |

The last two fail on something genuinely different — a bit test inside a PREDICATE — and are left
**refused by name** rather than approximated.  `IdxExpr` gains no `div`/`mod`/`shift` until
something forces it.

---

# §8 LOGICAL QUBIT ASSIGNMENT — naive, sequential, and only in the program block

*Owner-adjudicated 2026-08-24.*

## 8.1 The rule

> *"How to optimally assign qubits in PPM files to actual logical qubits specified in the code
> block? Here we don't try to solve this problem fully, we just use the most naive indexing: by
> sequence. Qubit index 0 is mapped to the first logical qubit of the first code block."*

So a `.qppm` wire `q[i]` denotes the `i`-th logical qubit in the flat sequence laid out by `codes:`,
families in declaration order, each block contributing its `k`:

    flatIdx (fam, b, l) = famOffset(fam) + b * k_fam + l        -- Statements.lean:53

★ **That function already exists**, and it is the FORWARD direction. The lowering needs its INVERSE:
flat `i` back to `family[block][logical]`.

## 8.2 ⚠ THE INVERSE NEEDS `div`/`mod`, WHICH `IdxExpr` DOES NOT HAVE — and the way out

In general the inverse is `b = i / k`, `l = i % k`, plus a case analysis on which family `i` falls
in. `IdxExpr` has `lit|var|add|sub|mul|pow` and no division; the family case-split can be written
with the Iverson brackets (§ File.lean), but `i / k` cannot.

⇒ **THE GENERATED LOWERING EMITS ONE FAMILY OF `k = 1` PATCHES**, sized to the program's declared
`q:` width:

    codes:
      Q : <qWidth> x rotatedSurface[[9,1,3]]

so the inverse collapses to the identity — `q[i]` is `Q[i][0]`, with **no arithmetic at all**.  That
is the naive sequential mapping, exactly as specified, and it is total on every symbolic `i`.

⚠ This is a property of the GENERATED artifacts, not a restriction on the language.  A hand-written
`.qec` may declare several families and a `k > 1` code — `04`, `05`, `06` and `08` already do, and
`19_merge_batch` is an `lp39` block with seven logical qubits.  There the author writes the address
directly and no inverse is needed.  What is NOT supported is a symbolic wire index into a
multi-logical family; that is refused by name rather than approximated.

## 8.3 ★★ A GADGET HAS NO MAPPING OF ITS OWN — and this falls out of the call encoding

> *"It makes no sense to map a qubit in a gadget to a logical qubit specified in the program.  So
> the mapping only happens in the program block, and the mapping of the gadget being called in the
> main program just follows the mapping in the main program."*

This needs no mechanism, because of how a call is encoded (§2.3).  A gadget body's `q[p]` has `p` a
FORMAL; `callProg` binds each formal, through a one-trip `forRange`, to an expression evaluated in
the CALLER's scope.  So by the time any address inside the body is grounded, its index is already in
the program's index space.  **The gadget never has an index space to map from.**

★ This is a second reason the one-trip-`forRange` encoding is right, independent of the cost law:
an inliner that substituted a gadget body would have had to decide what the body's indices MEANT
before binding, and that is precisely the question the owner says has no sensible answer.

⚠ **ANCILLAS ARE DIFFERENT AND STAY FLAT.**  `anc[lo,hi)` is a program-wide, half-open range in the
existing grammar and remains one — `05`–`09` already write `alloc anc[0,5)`.  A gadget's ancilla
reference therefore resolves through the range its CALLER allocated, which is the same discipline
as `q`: the program owns the space, the gadget borrows it.  Under the standing rule that every
ancilla is allocated by a syscall first, a gadget that names an unallocated range is a parse error.
