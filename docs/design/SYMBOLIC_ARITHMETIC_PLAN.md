# Symbolic arithmetic: one verified normal form for parameter expressions

Status: plan, 2026-09-21. Nothing below is implemented. Every file:line is as measured on that
date on branch `refactor/vanilla-shor-program-layer`. The plan is additive by construction:
§2.8 is the contract that keeps every existing proof compiling unchanged.

## 0. The symptom and its two causes

`FormalRV/Audit/Gidney2025/Gidney2025.prog:520-534` declares `gOnePrime`'s record width as a
nine-line sum, and then hands each of its six callees a running prefix of that same sum as its
`cb` argument (`:537-563`). The loop-1 width `W1*(2^w1 - w1 + 2*D - 2)` is written out 34 times
in that one file. The same shape recurs at every layer:

| artifact | worst line | where it comes from |
|---|---|---|
| `Gidney2025.prog` | 1,613 chars | hand-written running offsets (author) |
| `Gidney2025.qppm:2998` | 8,264 chars | `Ppmc.counts_with` summing callee resource counts through `fold`, which cannot collect like terms (`compiler/lib/ppmc.ml:479-542`, `gexpr.ml:385-506`) |
| `CainXu2026.qppm:3901` | 21,085 chars | the same resource summation, with sub-terms repeated verbatim (`cm·(bits·6+(bits·100+bits·100+bits·6))` appears twice within the first 300 characters) |
| `Shor.sysprog:48976` | 71,860 chars | `Qec_ast.totals_env` / `Sys_ast.totals_env` joining bands by summing (`qec_ast.ml:807-813`, `sys_ast.ml:926-932`) and the R2 record cursor `mr_next` (`rules2.ml:604-608`), after the unverified printer-side collector `Gexpr.norm` (`gexpr.ml:640-699`) has already run |
| `GroverLegacy.sysprog:3593` | 1,194,450 chars (longest line in the file: 2,599,742) | a schedule start time `@(1 - (1 - (rec + n + 1)))*26000 + …` with 88,907 `+` over guard indicators `1 - (1 - e)`. Every indicator whose `e` has a positive constant term is exactly `1` in ℕ, and no current simplifier knows it |

The `.sysprog` listings under `FormalRV/Examples` are tracked in git and were regenerated on
2026-09-19: `GroverLegacy.sysprog` is 270 MB, `Grover.sysprog` 185 MB, `Shor_LP2.sysprog`
77 MB, `Shor.sysprog` 30 MB. The 29 MB corpus figure recorded on 2026-09-04 is stale.

Cause 1: **there is no shared, verified normal form.** Five ASTs and eight partial simplifiers
exist (§1); none is canonical, two are proved sound, and none is used by the audit proofs.

Cause 2: **the program dialect cannot name a width.** `GRAMMAR.md` §9.3 forbids `define`
calls in bodies, `Prog.atom` refuses them (`compiler/lib/prog.ml:551-555`), the Lean parser refuses
them when `ctx = none` (`FormalRV/QParamSpec/Parser.lean:761-842`), and `GExpr` has no `app` or
`let` constructor (`FormalRV/QParam/GateLang.lean:40-95`). So an author must inline every width
at every use, and every consumer re-derives the sum by hand.

The proof side pays the largest bill. In `FormalRV/Audit` there are 12,841 `omega` calls, 9,767
hand-written `GExpr.` constructor literals, and 7,591 uses of the `valN_*` cast lemmas. The recipe
for any width or offset side condition is manual every time: `unfold` the width defs with `show`,
inject every `2^w` fact (`Nat.lt_two_pow_self` 124 times in Gidney2025/Semantic alone), peel the
monus with `obtain ⟨M, rfl⟩`, inject the nonlinear product facts, then `omega`. Representative
proofs: `HoareUnloop3StepCells.lean:242-294` (eleven offset equations by hand),
`HoareUnloop3HalfCells.lean:215-350` (17 conjuncts re-proved per branch),
`HoareLoop4StepSupport.lean:51-113` (a 26-field structure of `2^` facts), and
`OnePrime.lean:705-770` (a seven-deep `valN` term tree per resource column).

## 1. Inventory: five representations, eight simplifiers, two verified

| layer | type | file | monus | `x/0` | extra constructors |
|---|---|---|---|---|---|
| `.prog` body, `.qppm` | `GExpr` | `FormalRV/QParam/GateLang.lean:40` | yes | `0` | `idx`, `ifLt`, `recBand` |
| `.prog` spec columns | `SExpr` (exact ℂ tower) | `FormalRV/QParamSpec/QParamExpr.lean:175` | no (true `-`) | exact `/`, `fdiv` | `sum`, `prod`, `app`, `max`, `min`, `shr`, real leaves |
| `.qec`, `.sysprog` | `IdxExpr` | `FormalRV/QParamQEC/IdxExpr.lean:56` | yes | `0` | `arr`, `tableMax` |
| OCaml `.prog`/`.qppm` | `Gexpr.gexpr` | `compiler/lib/gexpr.ml:18` | yes | raises | `GSum` (no Lean twin) |
| OCaml `.qec`/`.sysprog` | `Gexpr.idx` | `compiler/lib/gexpr.ml:71` | yes | raises (`idx_eval`) | `TableMax` |

`IdxExpr` cannot reuse `GExpr` because R2 forbids `FormalRV/QEC/**` from importing
`FormalRV.Shor.*` (`scripts/checks/check_layering.py:90`); `QParamQEC/OfGExpr.lean:40-77` is the one-way
bridge, with `recBand` refused.

| simplifier | where | what | verified |
|---|---|---|---|
| `normE` | `FormalRV/QParamSpec/Core/Normalise.lean:29-78` | constant folding, unit/zero laws, closed `ifLt` | yes, `normE_eval` |
| `affineIn`/`slackOver`/`dischargeAffine` | `FormalRV/QParamSpec/Parser.lean:2118-2203` | `c·v + k < c·b + j` under one binder | lemma per rule, procedure unverified |
| `IndexEquality.cancel` | `FormalRV/QParamSpecSys/IndexEquality.lean:12-117` | cancel common addends | yes, `Cancellation.sound` |
| `Gexpr.fold` | `compiler/lib/gexpr.ml:385-506` | folding, trailing-literal reassociation, guard clamp | no |
| `Gexpr.norm` / `collect_sum` | `gexpr.ml:640-699`, `:166-195` | flatten an `Add` spine, sum literals, collect like terms by syntactic factor | no |
| `Nat_inequality.le` | `compiler/lib/nat_inequality.ml` | budgeted linear ≤ with monus, `2^n ≥ n+1`, product bounds | no |
| `Index_equivalence` | `compiler/lib/index_equivalence.ml` | hash-consed commutative equality, cancellation inside monus | no ("tested separately") |
| `Prog.fold_e` | `compiler/lib/prog.ml:205-225` | zero/one folding on derived counts | no |

The compiler's own rule, written three times (`gexpr.ml:450`, `:655`, `:163`): *a printer-side
simplification must never claim two different expressions are one.* Today that is a policy. The
plan turns it into a theorem.

## 2. Constraints any shared system must respect

1. **Semantics is ℕ with monus, floor and total division.** `a - b` truncates, `a / 0 = 0`,
   `a % 0 = a`, an unbound name reads `0` (`GateLang.lean:137-155`, `IdxExpr.lean:114-126`). The
   normal form must be exact with respect to these evaluators for **every** environment.
   Consequence: `+`, `*` and literal `^` form a commutative semiring and get a true canonical
   polynomial form; monus, division, modulus, `ifLt`, table reads and bounded sums are **atoms**,
   simplified only by rules that hold in ℕ without side conditions, or under a side condition the
   system itself proves.
2. **No normaliser decides a symbolic comparison.** `Core/PlacementLimit.lean` §1 is the
   compiled refutation. `ifLt x y a b` stays an atom unless `x < y` is closed or the ≤ procedure
   decides it.
3. **Kernel reducibility.** Proofs will evaluate the normaliser on concrete trees with several
   thousand nodes. A `termination_by` definition does not reduce in the kernel, and `rfl` in the
   elaborator blows up where the aux-lemma route does not (`QParamSpecPPM/KernelSyntax.lean:5-33`).
   Every function is structural or fuel-indexed, and the tactics go through `mkAuxLemma`.
4. **Layering.** The shared module must be importable from `FormalRV/QEC/**`, `FormalRV/QParam`,
   the readers of the generated stages and the audit lanes. That means a zero-import leaf under
   `FormalRV/Core/` (R5: Core imports only Core and Mathlib), never under `Shor.*` or `Audit.*`.
5. **Byte identity.** `progc --check` now proves idempotence against the artifact on disk, not
   agreement with Lean (`compiler/README.md:124-136`; the Lean emitter is stale). So the printed
   form of a `.qppm` **may** change, but only with a regeneration step, and 1,017 Lean
   `from "…qppm|qec|sysprog"` bindings plus 417 modules using kernel-rfl or round-trip pins read
   that text. `.sysprog` listings must re-print character for character in CI
   (`.github/workflows/lean_action_ci.yml:161`).
6. **The spec tower is exact.** `SExpr.sub` is true subtraction and `SExpr.div` is exact; a ℕ
   reading of a spec expression carries side conditions (`valN_sub` needs `y ≤ x`, `valN_mod`
   needs `0 < y`, `FormalRV/QParamSpec/Basis/Rail.lean:628-651`). The bridge must surface those as
   goals, never assume them.
7. **The `.prog` is authored.** No pass rewrites a source program. Canonical forms are emitted
   into generated stages and reports, and offered to the author as a checked suggestion.

### 2.8 The compatibility contract with existing proofs

The audit lanes are the work of many sessions, and some are in flight. The plan is built so
that their proofs keep compiling unchanged, and where a change is unavoidable it is one
mechanical edit. Each guarantee is checkable:

- **G1 Additive only.** No existing Lean type, constructor, evaluator, parser, printer, theorem,
  tactic or namespace is changed, renamed, moved or deleted. Every new declaration lives in a
  new leaf module (rule R9 of `docs/reference/ARCHITECTURE.md`), so Phases 1–3 rebuild no
  existing module. `normE`, `dischargeAffine`, `IndexEquality.cancel` and their theorems stay
  exactly as they are. The one exception is Phase 5: one parser arm in each dialect, owner-gated.
- **G2 No artifact changes by default.** Canonical emission sits behind a flag. An artifact that
  a proof binds to is regenerated only in a change that rebuilds that lane green, and only after
  its owner has been told; paper roots under `Audit/` change only on the owner's ruling. This is
  the existing policy that paper snapshots keep their bytes because other audits bind to them
  (`docs/design/PAPER_PIPELINE_CONTINUATION.md`).
- **G3 Values by theorem, trees where proofs match trees.** `norm_eval` and `toExpr_eval` make
  every canonical re-spelling value-preserving. Where a proof pattern-matches a parsed tree, the
  tree itself is preserved: Phase 5's inlining is tree-identical, checked by `decide`, so the
  regenerated `.qppm` is byte-identical.
- **G4 Twins, not rewrites.** The Phase 2 pilots are twin theorems in new modules. Migrating an
  existing proof is the lane owner's choice (Phase 6), never a sweep and never a gate.
- **G5 The parser's report is untouched.** The wire-obligation checker and its `CheckReport`
  counts are not modified; `le?` is offered beside it, not inside it.
- **G6 OCaml names survive.** `Gexpr.norm`, `collect_sum`, `Index_equivalence` and
  `Nat_inequality` keep their names, signatures and tests as wrappers for at least one full
  corpus cycle. `Gexpr.fold` and the `.qppm` byte-identity check are untouched until the owner
  switches `.qppm` emission.
- **G7 Coordination.** Before any artifact regeneration: the Phase 0 inventory names the bound
  lanes and their owners, `scripts/build/affected_build.py` sizes the rebuild, and
  `scripts/check_audit_layout.py` runs afterwards. No `--write` on a paper root without the
  ruling.

## 3. Design

### 3.1 One shared index language: `NExpr`

`FormalRV/Core/Symbolic/NExpr.lean`, zero FormalRV imports, namespace `FormalRV.Symbolic`:

```
inductive NExpr
  | var (s : String) | lit (n : Nat)
  | add | sub | mul | div | pow | mod        (a b : NExpr)
  | arr (name : String) (i : NExpr)          -- GExpr.idx / IdxExpr.arr
  | ifLt (x y a b : NExpr)
  | tableMax (name : String) (bound : NExpr)
  | sum (v : String) (bound body : NExpr)    -- the OCaml GSum, for resource columns
```

with `NExpr.eval (env : String → Nat) (aenv : List (String × (Nat → Nat)))` copying the two
existing evaluators arm for arm. `NExpr` is the union of `GExpr` (minus `recBand`, which reads a
runtime register and is refused exactly as `OfGExpr` refuses it) and `IdxExpr`. It is the type
the normaliser is written against, once. The existing types are not replaced by this plan; three
bridges embed into it (§3.4). Retiring `IdxExpr` in favour of `NExpr` is a later, optional step.

### 3.2 The normal form: sum of products over canonical atoms

`FormalRV/Core/Symbolic/NF.lean`. No nested inductive is needed: an atom **is** a canonical
`NExpr` subtree, so the polynomial is plain list data over `NExpr`.

```
Mono := List (NExpr × Nat)      -- atom, exponent ≥ 1; sorted by the atom order, no repeats
Poly := List (Mono × Nat)       -- monomial, coefficient ≥ 1; sorted by the monomial order
                                -- [] is 0; ([], c) is the constant c
```

Atoms are `var`, `arr`, `pow` with a non-literal base or a non-literal exponent, `sub`, `div`,
`mod`, `ifLt`, `tableMax`, `sum`, each with canonical children. A **total structural order** on
`NExpr` (written by hand in both implementations: constructor order first, then children, strings
by code points) fixes term order. Order is canonical, not first-occurrence: the same value prints
the same bytes from either compiler and from any input spelling.

Operations, each with a soundness theorem `eval (op p q) = eval p OP eval q`:

- `Poly.add`, `Poly.mul` (distribute, merge, resort), `Poly.powLit` for a literal exponent up to
  a small bound, otherwise a `pow` atom.
- `pow`: literal base and exponent fold; `x^0 = 1`, `x^1 = x`; `x^a · x^b = x^(a+b)` merged into
  one atom; the constant part of an exponent is split off, so `2^(w+1)` normalises to `2·2^w`
  and `2^(2*w3)` stays one atom (Decision D1).
- `sub`, all sound in ℕ without side conditions: `a - 0 = a`, `0 - b = 0`, literals fold,
  `a - a = 0`, `(a - b) - c = a - (b + c)`, and the common part of two polynomials cancels
  (`(P + Q) - (P + R) = Q - R`, coefficient-wise minimum). Guarded: `(x + a) - b = x + (a - b)`
  when the ≤ procedure proves `b ≤ a`; `a - b = 0` when it proves `a ≤ b`. The second guarded
  rule is what the Grover line of §0 needs: `1 - (rec + n + 1)` is `0` because `le?` reads
  `1 ≤ rec + n + 1` off the constant term, so the indicator `1 - (1 - (rec + n + 1))` is the
  literal `1` and the 88,907-term sum collapses to a handful of monomials.
- `div`, `mod`: `a / 1 = a`, `0 / b = 0`, `a / 0 = 0`, `a % 1 = 0`, `a % 0 = a`, literals fold,
  `(k·P) / k = P` and `(k·P) % k = 0` for a literal `k ≥ 1`. Nothing else.
- `ifLt`: equal branches collapse; a closed comparison decides; otherwise an atom.
- `sum`: an atom in v1. Closed forms for a polynomial body (Faulhaber up to degree 2, and the
  binder-free body `(hi - lo)·w` that `loop_counts` already special-cases) are v2 (Decision D5).

`norm : NExpr → Poly` is structural, children first. `Poly.toExpr : Poly → NExpr` re-expresses
the polynomial as a left-nested sum of products in canonical order. Distribution can enlarge a
product of sums (a `k`-term by `m`-term product has `k·m` monomials before collection), so the
printer also offers `toExprFactored`, which pulls the most frequent atom out of the monomials
that share it; which form a stage prints is measured on the corpus in Phase 3, not guessed. Both
printers are proved value-preserving. Theorems:

- `norm_eval : (norm e).eval env aenv = e.eval env aenv`
- `toExpr_eval : (p.toExpr).eval env aenv = p.eval env aenv`
- `norm_toExpr_norm : norm (toExpr (norm e)) = norm e` (idempotence, the canonicity witness)
- `eq_of_norm_eq : norm a = norm b → ∀ env aenv, a.eval env aenv = b.eval env aenv`

### 3.3 The conservative order: `Poly.le?`

`FormalRV/Core/Symbolic/Le.lean`. `le? (hyps : List (Poly × Poly)) (p q : Poly) : Bool`, sound
when `true`: `∀ env aenv, hyps hold → p.eval ≤ q.eval`. It is the port of
`nat_inequality.ml` and of `dischargeAffine`, proved once:

1. coefficient-wise domination after cancelling the common part;
2. atom bounds used one at a time under a budget: `a - b ≤ a`, `a / b ≤ a`, `a % b ≤ a`,
   `n + 1 ≤ 2^n`, `ifLt _ _ a b ≤ a + b`, `tableMax` entries below their max
   (`QParamQEC/TableMax.lean`);
3. hypotheses from the context (a `requires` conjunct such as `2 ≤ W3a` or `cl ≤ D`) as
   substitutable linear facts.

Anything it cannot decide is left to `omega` after the preprocessing tactic below; `le?` exists
so that the compiler and the parser's wire-obligation checker can discharge the common shapes
with a proof behind them.

### 3.4 Three bridges

- `GExpr.toN : GExpr → Option NExpr` (`none` on `recBand`), with
  `GExpr.eval e = (toN e).eval` whenever `toN e = some _`. Lives next to `OfGExpr.lean`.
- `IdxExpr.toN : IdxExpr → NExpr`, total and injective, with `ofN : NExpr → Option IdxExpr`
  (`none` on `ifLt`, which `ofGExpr` already lowers to an Iverson bracket) and both eval laws.
- `SExpr.toN? : SExpr → Option (NExpr × List Obligation)` for the ℕ fragment (`var lit add sub
  mul fdiv mod pow shr max min idx`), with the theorem that under `hv : ∀ s, c.lookupVar s = (v s
  : ℂ)` and the listed obligations (`y ≤ x` for each `sub`, `0 < y` for each `mod`),
  `SExpr.evalF de fuel c e = ((toN e).eval v : ℂ)`. This is the `valN_*` family
  (`Basis/Rail.lean:605-670`) assembled by a function instead of by hand.

### 3.5 Tactics

`FormalRV/Core/Symbolic/Tactics.lean`, all routed through the aux-lemma kernel path that
`qppm_kernel_rfl` already uses:

| tactic | closes | how |
|---|---|---|
| `nexpr_eq` | `e₁.eval env aenv = e₂.eval env aenv` (any of the three source types) | `norm (toN e₁) = norm (toN e₂)` by kernel `rfl`, then `eq_of_norm_eq` |
| `nexpr_le` | `e₁.eval … ≤ e₂.eval …`, `<` | `le?` with hypotheses harvested from the context |
| `nexpr_prep` | nothing; rewrites the goal | normalise both sides, `generalize` every atom to a fresh ℕ variable, inject the atom facts (`Nat.sub_le`, `Nat.div_le_self`, `Nat.mod_le`, `Nat.lt_two_pow_self`, `Nat.mod_lt`), leaving an `omega` or `nlinarith` shaped goal |
| `sexpr_nat` | `SExpr.evalF de fuel c e = ((n : ℕ) : ℂ)` | builds the `valN` tree from `toN?`, emits each obligation as a goal and tries `nexpr_le` on it |

`nexpr_prep` is the manual recipe of §0 made mechanical. It is the tactic most proofs will use,
because most side conditions are linear once the atoms are named.

### 3.6 The compiler uses the one expression system (revised 2026-09-21)

The first version of this section had the compiler keep an OCaml twin of the normaliser. The
owner's ruling on 2026-09-21 was that there must be ONE expression system, shared and verified,
with no duplication, and that the OCaml compiler must use it. So the twin is gone. The verified
normaliser is compiled by Lean into an executable, `lake build nexpr_canon`
(`FormalRV/Tools/NExprCanon.lean`, importing only `Core/Symbolic/Poly.lean`, so it links in
seconds without Mathlib objects), and the compiler runs it as a child process for the length
of one invocation (`compiler/lib/canon_service.ml`). Requests are structural S-expressions
over the `NExpr` constructors, one per line, so no surface syntax and no parser crosses the
pipe; answers are the canonical structure `Poly.toExpr (norm e)`, or `Poly.le?` for the
conservative order. The compiler's own printers spell the answer, and the round-trip pins hold
those printers to the same bytes as Lean's. Every answer is memoised per invocation. If the
executable is missing, `--canon` fails with the build command; nothing falls back to an
unverified computation.

What is now single: the semantics (`NExpr.eval`), the normal form, the order, the rules, the
canonical structure, the decision procedures, and their theorems. What is still duplicated,
by necessity of having two languages, is SYNTAX: the compiler's `gexpr`/`idx` trees and their
printers and parsers mirror the Lean readers of the same artifact text, and that mirror is
pinned by the round-trip tests. `Gexpr.fold`, `Gexpr.norm`, `collect_sum`, `Index_equivalence`
and `Nat_inequality` stay only because the default (flag-off) printers still run through them
for byte identity; they are retired with the last flag-off artifact (§9).

Agreement is tested two ways, both patterns already in the tree:

- **Corpus differential**: `compiler/test/nat_poly_agreement.ml` walks every expression in every
  `.qppm`, `.qec` and `.sysprog` (54 + 278 + 584 files), normalises it, and writes
  `(source, canonical)` pairs; a Lean driver (`scripts/lean_checks/CheckNatPolyAgreement.lean`) reparses each
  pair and checks `norm source = norm canonical` and that Lean's printer reproduces the OCaml
  string byte for byte.
- **Certified export**: `--export` emits a Lean file of `example : norm e = p := by decide`
  lines, the route `index_cancellation.ml --export` already takes.

The `x / 0` divergence (Lean `0`, OCaml `idx_eval` raises, `gexpr.ml:107-129`) is left alone:
the refusal is behaviour the witness checks report on. The OCaml `Poly` evaluator used by the
differential test follows the Lean convention, as `Resource_expr.eval` already does
(`resource_expr.ml:76-77`), and the divergence stays documented where it is.

### 3.7 Where the pass runs, per layer

| layer | today | after |
|---|---|---|
| `.prog` (authored) | widths and offsets inlined by hand | unchanged source. `progc --canon-report` writes, per unit, each header width, call argument and loop bound in canonical form next to the source text, as a Markdown report under `compiler/_scratch` (review aid). Phase 5 adds named widths. |
| `.qppm` | `counts_with` sums through `fold`; header printed raw | behind `--canon`: counts accumulate as `Poly`; header widths and resource columns print `toExpr` in the `.qppm` dialect (`·`, ` mod `). With the flag off the output is byte-identical to today; artifacts bound by proofs are regenerated only per lane (G2). |
| `.qec`, `.sysprog` | `fold_pr = norm ∘ fold` at print time only; `totals_env` sums bands quadratically | behind the same flag: `totals_env` and the R2 cursor accumulate as `Poly`; `fold_pr = print ∘ toExpr ∘ norm`, whose text is a fixed point of the Lean printer so `#sys_roundtrip` holds. Declared bounds are checked **symbolically** against the derived footprint (`le?`), where `Ssa_check.check_declared` today compares only a `Lit` at the witness point (`ssa_check.ml:1790-1826`). |
| Lean readers | parse raw text | unchanged grammar; the canonical printer emits only what `IdxRead` and `parseExpr` accept, pinned by the existing round-trip harnesses (`QParamSys/RoundTrip.lean:151-156`). |
| Lean proofs | manual recipe | `nexpr_eq` / `nexpr_le` / `nexpr_prep` / `sexpr_nat` |

## 4. Phases

Each phase ends green (`lake build`, `dune test`, the layout and layering scripts) and is
independently useful. Sizes are working estimates for one person.

**Phase 0 — prerequisites and baseline (2–3 days).**
- Commit `compiler/`: 277 files are untracked and 27 modified (`git status --short compiler`),
  so there is no baseline to diff a compiler change against.
- A size survey (`measure_expr_sizes.py`, removed on 2026-10-11 with the other tools of this plan): per artifact, bytes, longest line, node count and distinct
  atom count of every expression; JSON to `compiler/_scratch/expr_sizes/`. Record the numbers
  in this document's §0 table. Measure before and after each sub-step of Phase 4.
- Inventory of text-bound Lean modules: the 1,017 `from "…"` bindings and the 417 pin modules,
  grouped by artifact, so the regeneration blast radius is known before Phase 4.
- Add a CI job that runs `dune build && dune test` (CI runs no OCaml today).

**Phase 1 — the Lean core (1–2 weeks).**
`NExpr`, `Poly`, `norm`, `toExpr`, `le?`, the order, the printers for both dialects, all
soundness theorems, `#verify_clean`. Property pins in the `OfGExprPins` style: `norm_eval` and
`le?` checked by `#guard` at a fixed grid of environments on the corpus' worst expressions.
Acceptance: `decide` on `norm` of the 8,264-character `Gidney2025.qppm:2998` resource
expression finishes through the aux-lemma route within the default heartbeat budget.

**Phase 2 — bridges and tactics, piloted (1–2 weeks).**
The three bridges, the four tactics, and four pilot **twins**: `band_split`
(`HoareUnloop3StepCells.lean:242-294`), `trip_req` (`HoareUnloop3HalfCells.lean:215-350`),
`relStride_split` (`HoareTailRow.lean:74-81`), `toffL3_app_value` (`OnePrime.lean:705-740`).
Each twin proves the same statement in a new leaf module (`…_via_nexpr`) and the original proof
is left untouched, so no lane owner sees a diff (G4). Acceptance: each twin builds through
`scripts/build/build_hoare.py --target` and is shorter; both line counts go into this document.
Nothing that exists is edited.

**Phase 3 — the OCaml twin (1 week).**
`nat_poly.ml`, the wrappers, the corpus differential and the certified export, `idx_eval`
totalised. Acceptance: 100 % agreement on the corpus, `dune test` green, the four old reasoners
deleted.

**Phase 4 — emitters behind a flag (1 week), then regeneration per lane on request.**
The canonical path is added to all three emitters behind one flag (`--canon`); the default
output stays byte-identical and `progc --check` stays green without regenerating anything.
Lower layers first: `totals_env`, the R2 cursor, `fold_pr`. Then `.qppm`: `counts_with`, the
header, the resource columns; `QParamSpecPPM/ResourceColumn.lean` reads the canonical text. Add
the symbolic declared-bound check. Regeneration is per artifact, in this order: (1) artifacts
with no Lean binding in the Phase 0 inventory; (2) bound artifacts under `FormalRV/Examples`,
one lane at a time, with that lane rebuilt green in the same change and its owner told first;
(3) paper roots under `FormalRV/Audit` only on the owner's ruling (G2). Acceptance: `--canon`
output for every artifact reparses to the same values as the shipped text (the differential
test); for every regenerated artifact the Phase 0 metrics improve or are explained, and the
Grover schedule line of §0 collapses; with the flag off, no artifact and no proof changes.

**Phase 5 — named widths in the program dialect (owner ruling required).**
Amend `GRAMMAR.md` §9.3: a `define` whose body lies in the ℕ fragment of §3.4 (no `Σ`, no
real leaf, no amplitude, non-recursive) may be applied in a header width, a call argument or a
loop bound; both parsers inline it at parse time as one parenthesised subtree, so `GExpr` gains
no constructor and the parsed tree is **identical** to the one the hand-written text produces
(`+` is left-associative in both parsers, so `cb + wL1(…) + wL2(…)` and the original spelling
build the same tree). Spec columns are not touched: they already accept `define` calls, and
their text is bound by fuelled `evalF` proofs. Apply it to the body positions of
`Gidney2025.prog`: six width `define`s, the header becomes `c: cb + wL1(…) + … + wU2(…)`,
each callee's `cb` a prefix. A compiled `example` per unit proves by `decide` that the newly
parsed unit **equals** the old one as a tree (stronger than `nexpr_eq`), so every proof that
pattern-matches the parsed program stays valid unchanged (G3), and the regenerated `.qppm` is
byte-identical. Acceptance: `progc --check` reports the Gidney artifact unchanged,
`scripts/build/build_hoare.py` reparses every Gidney binding green with no proof edited, the 34
copies gone.

**Phase 6 — opportunistic migration (ongoing).**
Voluntary, by the lane's owner, when a lane is touched for another reason: replace its manual
arithmetic with the tactics; retire `Layout`/`geo`/`pow3` structures where `nexpr_prep` subsumes
them. Never a sweep, never a gate (G4).

## 5. Decisions for the owner

| id | question | recommendation |
|---|---|---|
| D1 | Split the constant part of an exponent (`2^(w+1)` → `2·2^w`)? | Yes: it is what makes `2^w` a reusable atom across the corpus. |
| D2 | Canonical structural term order vs. first-occurrence order? | Structural. Byte-stable across compilers and spellings; the one-time cost is that every regenerated line changes once. |
| D3 | Regenerate bound artifacts (the 54 `.qppm`, the bound `.qec`/`.sysprog`), or keep canonical emission opt-in? | Opt-in, per lane, unbound artifacts first; paper roots only on your ruling (G2). The `.qppm` obligation is idempotence only, so a switch is cheap whenever a lane's owner wants it. |
| D4 | Phase 5 mechanism: ℕ-fragment `define` in bodies, inlined at parse, vs. a new `let`/`width` keyword? | Inlined `define`: one grammar, no new constructor, no new keyword, and the equivalence is checkable. |
| D5 | Bounded sums (`Σ`, 9 of 458 `.qppm` resource lines): atom in v1, closed forms in v2? | Atom now; closed forms after Phase 4 if those nine lines still dominate. |
| D6 | Retire `IdxExpr` into `NExpr` later? | Defer; the bridges make it unnecessary for this plan. |

## 6. Risks and their controls

- **Kernel cost on large trees.** Structural or fuel-indexed definitions only; aux-lemma route;
  Phase 1 acceptance runs the worst corpus line first, not last.
- **A false rule.** Every rule has a theorem; property pins at a grid of environments in both
  implementations; the certified export. Monus and division rules are the smallest set the
  corpus needs, not the largest set that is true.
- **Breaking another agent's proof.** Controlled by the contract of §2.8: additive leaf modules,
  no renames or moves, twins instead of rewrites, canonical emission behind a flag, regeneration
  per lane with its owner told first. The Phase 0 inventory is the list of who must be told
  before any artifact changes.
- **Distribution blow-up.** A fully distributed polynomial can be larger than the factored
  source for products of long sums. Control: the corpus differential reports the size of every
  normalised expression against its source, and a stage prints the factored form wherever the
  distributed one is larger. Equality decisions always use the distributed form.
- **Regeneration blast radius.** Lower layers first; the Phase 0 inventory names every affected
  pin; `scripts/build/affected_build.py` sizes each rebuild.
- **Implementation drift between OCaml and Lean.** The corpus differential runs in `dune test`,
  and `dune test` runs in CI after Phase 0.
- **Scope creep into deciding nonlinear arithmetic.** Explicit non-goal. `le?` is conservative and
  `nexpr_prep` hands the residue to `omega`; anything harder stays a manual proof.
- **Breaking `ports-exactly` pins.** Normalisation is never applied to a parsed circuit; it is
  applied to derived counts, emitted stages and proof goals.

## 7. What this plan does not change

`GExpr.eval` and `IdxExpr.eval`; the authored `.prog` sources (except the Phase 5 edit, which is
the owner's); `PlacementLimit` (symbolic comparisons remain undecidable by normalisation); the
`Cost` model and `leafCensus`; the grammar of the three generated stages.

## 8. Execution log

### 2026-09-21 — Phase 0 baseline, Phase 1 core

Baseline, from the size survey `measure_expr_sizes.py`:

| layer | files | bytes | lines over 1,000 chars | worst line |
|---|---:|---:|---:|---:|
| `.prog` | 22 | 504,294 | 8 | 1,677 |
| `.qppm` | 86 | 1,428,059 | 52 | 22,448 |
| `.qec` | 281 | 18,302,587 | 2,797 | 10,287 |
| `.sysprog` | 593 | 731,555,063 | 52,283 | 2,599,742 |

Binding inventory, from the survey `inventory_artifact_bindings.py` (removed on 2026-10-11): `.prog` 20 of 22 bound
(551 binding lines), `.qppm` 42 of 54, `.qec` 107 of 277, `.sysprog` 447 of 584; the three paper
`.prog` roots carry 95 to 113 binding lines each. So 12 `.qppm`, 170 `.qec` and 137 `.sysprog`
artifacts are unbound and are the Phase 4 regeneration order's first tranche.

Phase 1 landed, additive, all green: `FormalRV/Core/Symbolic/NExpr.lean` (the shared language,
its evaluator, the hand-written total order), `FormalRV/Core/Symbolic/Poly.lean` (the normal
form, every operation with its soundness theorem, `norm`, `norm_eval`, `eq_of_norm_eq`,
`canon_eval`, `le_of_norm_le`), `FormalRV/Core/Symbolic/Pins.lean` (`#verify_clean` on the four
theorems, shape pins, kernel `decide` checks), and the two bridges
`FormalRV/QParamQEC/NExprOfGExpr.lean`, `FormalRV/QParamQEC/NExprOfIdxExpr.lean` with `canon`
and `canon_eval` per source type. Design detail that emerged: the monus reassociation rule needs
the normaliser to re-normalise an atom's operands, so `norm` is one structural pass (`normStep`)
under a fuel (`normF`) that only bounds how deep a monus chain is flattened; soundness holds at
every fuel. The `.qppm`-side bridge refuses `recBand`, the `.qec`-side `ofN` refuses `ifLt` and
`sum`, exactly as `OfGExpr` already does.

A rule the corpus forced: a power never nests. The frozen `.qppm` printer spells
`pow (pow 2 w) 2` as `2^(w)^(2)`, which its own parser reads back as `2^(w^2)`, so two copies of
a power atom merge into one exponent (`(2^w)·(2^w)` is `2^(2·w)`) and a raised bare power scales
its exponent. `FormalRV/QParamQEC/NExprBridgePins.lean` pins that the canonical text of both
layers re-parses to the same tree through the layers' own printers and parsers.

Phase 1 acceptance, measured on the corpus (interpreter and kernel):

| expression | source | nodes | canonical | terms | kernel `decide` |
|---|---:|---:|---:|---:|---:|
| `Gidney2025.qppm:2998` `meas` column | 3,520 chars | 1,967 | 2,102 chars | 91 | 27 s wall, default heartbeats |
| `CainXu2026.qppm:3901` `meas` column | 9,245 chars | 5,181 | 1,936 chars | 32 | 11 s wall |
| `Grover.sysprog:3599` start time | 1,194,365 chars | 355,723 | 278,555 chars | 18 | not attempted |

All three re-normalise to themselves (idempotent). The Grover line's 88,907 guard indicators
fold as predicted; what remains are 18 terms whose atoms are genuinely symbolic guards such as
`1 - (1 - (anc - 1 + (1 - anc)))`, which no sound rule decides.

### 2026-09-21 — Phase 2: the ℕ tactics and the pilot twins

`FormalRV/Core/Symbolic/Tactics.lean` provides `nexpr_eq`, `nexpr_le` and `nexpr_prep`. A ℕ goal
is reified into `NExpr` with every non-arithmetic subterm as an atom (compared up to
definitional equality), the compiled `norm` decides at the meta level, and the kernel then
checks `norm e₁ = norm e₂` as an auxiliary lemma by evaluating `decide`, the route
`qppm_kernel_rfl` takes. `nexpr_prep` rewrites the goal and every ℕ relation in the context
into canonical form over one shared atom table, adds the atom facts (`x - y ≤ x`,
`x / y ≤ x`, `x % y ≤ x`, `n < 2 ^ n`), and leaves an `omega`-shaped goal. Canonical hypotheses
are added, never substituted: replacing a hypothesis re-introduces everything after it under
fresh variables (a `replaceLocalDecl` fact learned the hard way).

The pilot twins live in `FormalRV/Core/Symbolic/TacticPins.lean`, all `#verify_clean`. They are
standalone restatements over the originals' own value map and copied width definitions, because
the four pilot modules sit at the top of the Gidney semantic lane, which is not built in this
cache; the originals are untouched (§2.8, G4).

| pilot | original script | twin |
|---|---|---|
| `band_split` offset equations (`HoareUnloop3StepCells.lean:242-294`) | ten `have hbᵢ … := by unfold …; omega`, 1 to 3 lines each, plus `hsplit` (4 lines) | `unfold …; nexpr_eq`, one line each (`band_width_split`, `hb3`, `hb7`, `hb10` shown) |
| `trip_req` room conjunct (`HoareUnloop3HalfCells.lean:302-304`) | `show …; rw [six equations]; omega` per conjunct and branch | `have hmul := Nat.mul_le_mul_right …; nexpr_prep; omega` |
| `relStride_split` (`HoareTailRow.lean:74-81`) | two hand-injected `Nat.lt_two_pow_self` facts, `unfold`, `omega` (8 lines) | `unfold relStride; nexpr_prep; omega` (3 lines) |
| `toffL3_app_value` (`OnePrime.lean:705-740`) | a seven-deep `valN` term tree | the ℕ identity underneath: `nexpr_eq`; the ℂ-side chain is the `sexpr_nat` item below |

`FormalRV/QParamSpec/Basis/SExprNat.lean` provides `sexpr_nat`: for a goal
`SExpr.evalF de fuel c e = ((t : ℕ) : ℂ)` with `e` a literal spec expression, it walks `e`,
applies the matching `valN_*` bridge lemma of `Basis/Rail.lean` at each node, reads a variable
off `hv : ∀ s, c.lookupVar s = ((v s : ℕ) : ℂ)` or an individual `c.lookupVar "s" = …`, tries
`assumption`, `omega` and `nexpr_prep; omega` on the monus and remainder side conditions, and
closes the ℕ identity against the stated `t` with `nexpr_eq`. Anything it cannot close is left
as a goal. `define` applications are not unfolded (that stays `evalF_app_any` plus the body
lookup, as the lanes already do). `Basis/SExprNatPins.lean` has the fourth twin: the `toffL3`
body of `OnePrime.lean:705-740` evaluated by `unfold toffL3Body; sexpr_nat` instead of the
hand-built tree of `evalF_add_nat`/`evalF_mul_nat`/`evalF_sub_nat` with every intermediate
value spelled out; it is `#verify_clean`. This is the `SExpr` bridge of §3.4 in tactic form; a
data-level `SExpr.toN?` was not needed for it.

### 2026-09-21 — Phase 3: the OCaml twin and the corpus differential

`compiler/lib/nat_poly.ml` mirrors `NExpr.lean` and `Poly.lean` clause by clause: the same
type, order, rules, rule order and re-spelling, with `of_idx`/`to_idx`, `of_gexpr`/`to_gexpr`,
`canon_idx` and `canon_gexpr` as the bridges. It is unverified by construction, so it is tested
differentially against the verified Lean side:

- `compiler/test/nat_poly_agreement.ml` (a `dune test`) mirrors the 23 shape pins of
  `Core/Symbolic/Pins.lean`; all pass. With `--canon`, it canonicalises a TSV of expressions
  through the dialect's own printer.
- `scripts/generators/extract_corpus_exprs.py` collects the distinct expressions of the artifacts (resource
  columns, unit headers, `.sysprog` schedule times and band bounds): 775 `.prog`/`.qppm` and
  251,040 `.qec`/`.sysprog` expressions on 2026-09-21, sampled to 3,775 rows.
- `scripts/lean_checks/CheckNatPolyAgreement.lean` reparses each OCaml row in Lean and checks that the
  source and the OCaml canonical text have ONE Lean normal form (sound by `eq_of_norm_eq`) and
  that Lean's own canonical bytes are the OCaml bytes.

Result on 2026-09-21: 3,636 rows agreed on both counts, 0 value mismatches, 0 byte mismatches.
130 rows are refused by the OCaml program-dialect parser because they are `.prog` spec columns
with `define` calls or `Σ` sums (spec-only syntax, out of scope for both parsers). 9 canonical
strings are refused by the Lean `.prog` parser: a conditional nested inside the comparison of
another (`(if a < (if b < c then c else b) then … else a)`), which the `max`/`min` desugaring
of unit headers produces and which the Lean parser cannot read back even from its own printer.
That is a pre-existing parser limitation, recorded here and left alone (§2.8, G1); the `--canon`
emitter of Phase 4 must not print a nested conditional in comparison position, or must keep
the source spelling for such a header.

The plan's Phase 3 item "the old reasoners become wrappers" is deferred to Phase 4: routing
`Gexpr.norm` through the twin would change today's `.qec`/`.sysprog` bytes, and G2 puts every
such change behind the `--canon` flag.

### 2026-09-21 — Phase 4, first increment: canonical emission behind `--canon`

All three emitters now spell their derived expressions through the shared normal form when,
and only when, `--canon` is given: `qppmc progc --canon` (the `program[q: …, c: …]` header and
the `meas`/`frame`/`magicT` resource columns; `synthEps` and every program term are untouched),
`qppmc qec|sys|lower --canon` and `qec_sys --canon` (every index the `.qec` and `.sysprog`
printers write, through the same `render_normalizer` hook the `.sysprog` printer already had
and the `.qec` printer now has). `compiler/lib/canon_emit.ml` is the switch; with it off every
printer is byte-for-byte what it was. `qppmc progc --out DIR` writes compiled units under DIR
so canonical output can be inspected without touching an artifact (G2).

Measured (default vs `--canon`, same compiler, same inputs):

| output | bytes | longest line |
|---|---:|---:|
| `Gidney2025.qppm` | 232,251 → 206,526 | 8,053 → 4,764 |
| `CainXu2026.qppm` | 324,606 → 236,554 | 20,701 → 4,870 |
| `DJ.sysprog` (Examples/DJ, via `qppmc sys`) | 192,872,419 → 180,657,316 | 7,731,284 → 174,856 |
| `DJ.qec` | 101,096 → 100,940 | 313 → 313 |

The canonical `.sysprog` of `Examples/QParamPPM/DJ` passes `#sys_roundtrip` (the CI
character-for-character reader check). The canonical `.qec` could not be round-tripped through
the Lean reader because that reader rejects the current code-declaration line
(`merged1 = canonical_product …`, line 16 of the SHIPPED `DJ.qec` as well), a pre-existing
gap unrelated to expressions; the agreement test already covers `.qec` expression bytes.

Two pre-existing drifts surfaced while measuring, both with the flag OFF and neither caused by
this work: `qppmc progc --check` reports 7 of 22 units line-identical (the first difference in
`Gidney2025` is line 2, an `amps` declaration), so the README's "20 of 22" is stale; and
`qppmc lower FormalRV/Examples/DJ --check` reports both `.sysprog` listings as differing from
disk (the `.qec` ones are unchanged). Regeneration of any bound artifact stays per lane and on
request (§2.8, G2); nothing was regenerated.

Not done in Phase 4: accumulating `totals_env` and the R2 cursor as polynomials (the printer
canonicalises their output, so this is a memory and speed item, not a text item), and any
regeneration. The symbolic declared-bound check is deferred with a reason: at the `.qec` and
`.sysprog` layers the declared totals are the compiler's own derivation (`totals_env`), so there
is nothing independent to compare them with; the author-declared bound is the `.prog` header
`[q: W, c: K]`, and a symbolic comparison of it against the record footprint of the body is a
new analysis whose natural home is the Lean parser's obligation checker, which §2.8 (G5) keeps
untouched. It goes to the owner with Phase 5. The Phase 0 CI item is now
`.github/workflows/ocaml_compiler_ci.yml` (build plus `dune test` on `compiler/**` changes);
it has not run on a hosted runner yet.

Nothing existing was edited except six import lines in `FormalRV.lean`, one test stanza in
`compiler/test/dune`, the printer hooks in `qec_print.ml` and `progc.ml`, the flag parsing in
`main.ml` and `qec_sys.ml`, and a `--canon` paragraph in `compiler/README.md`.

### 2026-09-21 — Regeneration begins; the twin is replaced by the service

The owner ruled D3 (regenerate) and asked for one shared, verified expression system with no
duplication, used by the compiler as well.

Regeneration, per §2.8: an artifact is regenerated only where the flag-off compiler reproduces
it byte for byte, so the only change is the canonical spelling that `canon_eval` covers. Of the
22 `.qppm` units, 7 qualify (`cuccaro`, `gidney`, `modmult`, `DJLegacy`, `GroverLegacy`,
`MeasAdderLegacy`, `ShorLegacy`); they were regenerated with `progc --canon --write --force` and are
idempotent under the flag (`progc --check --canon`: 7 line-identical). Their worst lines:

| artifact | longest line before → after |
|---|---:|
| `Examples/Shor/ShorLegacy.qppm` | 1,378 → 340 |
| `Examples/ModMult/modmult.qppm` | 770 → 107 |
| `Examples/Cuccaro/cuccaro.qppm` | 380 → 93 |
| `Examples/Grover/GroverLegacy.qppm` | 330 → 150 |
| `Examples/MeasAdder/MeasAdderLegacy.qppm` | 153 → 130 |
| `Examples/Gidney/gidney.qppm` | 144 → 100 |
| `Examples/DJ/DJLegacy.qppm` | 108 → 82 |

Two of the seven are bound (`DJLegacy.qppm` by `Examples/DJ/PPMResource.lean`, `ShorLegacy.qppm` by
`Audit/CompilationApproximation_2026_09_05/StructuralNparHCorpus.lean`); both modules were
rebuilt (result recorded below). The other 15 units, including the three paper roots and every
`.qppm` with a deep proof binding (`DJ`, `primer`, `Lookup`, `Shor`, …), are NOT
reproduced by today's compiler even with the flag off: `Gidney2025` is 3,788 lines from the
compiler against 2,999 on disk, the first difference an `amps` declaration. Regenerating those
would import a newer compiler's structural output, which no theorem of this plan covers, so
they stay as they are until the owner rules on regenerating them for that reason; the plan's
own scope is spelling only.

The OCaml twin `compiler/lib/nat_poly.ml` was deleted and replaced by
`FormalRV/Tools/NExprCanon.lean` (the Lean executable) and `compiler/lib/canon_service.ml`
(the client), as §3.6 now describes. `compiler/test/canon_service_test.ml` asks the service
the 20 shape pins (all pass; the test skips itself with a notice when the executable is not
built, so the OCaml suite does not require a Lean build) and drives the corpus differential:
3,632 of 3,775 rows agree with Lean on normal form and bytes, 0 mismatches; the refused rows
are the spec-only `define`/`Σ` columns as before.

### 2026-09-21 — Regeneration of every `.qppm`; the OCaml carrier types are one

The owner ruled that the non-reproducible units are regenerated too, on two conditions:
the compiler used is a correct one, and the spelling comes from the unified expression system.
What can and cannot be asserted about that:

- **`.qppm`, all 22 units regenerated** with `progc --canon --write --force`, after a snapshot of
  every artifact under `compiler/_scratch/canon/before/`. The compiler is the one other agents
  already pin proofs to (their uncommitted `.qppm` versions and `missing_quantum_contract`-style
  pins carry its `verify …` lines), it passes its full `dune test` suite, `--write` refuses any
  unit its own reader cannot take back with the same gadget count, and every expression is
  spelled by the verified normaliser through the service. `progc --check --canon` reports 22
  line-identical. Worst lines: `Gidney2025.qppm` 8,264 → 4,764, `GE2021.qppm` 3,813 →
  2,455, `CainXu2026.qppm` 21,085 → 4,870, `Shor.qppm` 1,378 → 340, `Lookup.qppm`
  379 → 133. Every binding module (63, from the inventory) is being rebuilt; an artifact whose
  lane goes red is restored from the snapshot, never from HEAD (a working-tree artifact may be
  another agent's uncommitted regeneration, and `git checkout` restores the wrong bytes: that
  is how `DJLegacy`/`ShorLegacy` were first mis-restored). Result of the rebuild: recorded below when
  it finishes.
- **`.qec`**: regenerated per artifact only where the flag-off compiler reproduces the shipped
  bytes and nothing binds the file; a unit whose sibling `.sysprog` exceeds 20 MB is skipped
  because `qppmc qec` runs R1 and R2 together and the R2 output of the current compiler is up to
  40 times the shipped size (`DJ.sysprog`: 192 MB against 4.3 MB shipped).
- **`.sysprog`: not regenerated.** Today's compiler reproduces none of the shipped `.sysprog`
  listings except two tiny ones, and its output is structurally different (for `DJ`: decodes
  492 → 1,136, loops 701 → 2,282, idle extracts 206 → 0). Nobody has pinned a proof to that
  output, so the condition "a correct compiler" cannot be asserted for it; that is a decision
  about the compiler's R2 stage, not about spelling.

**The OCaml carrier types are one.** `compiler/lib/gexpr.ml` now has a single `type expr` (the
mirror of `NExpr` plus the record band), with `gexpr` and `idx` as aliases and `of_gexpr` as
the admission into the index sublanguage (identity on the nine index constructors, the Iverson
image of a conditional, refusal of a record band or a bounded sum). 1,269 constructor uses
were renamed across 74 modules; every index-language function that could meet a constructor
without an index image refuses it by name (`Gexpr.no_index_image`). The unified compiler
prints byte-for-byte what the previous one printed (checked on all 22 `.qppm` and on a `.qec`),
and its full `dune test` suite is being run in a separate build directory.

**The Lean carrier types, measured for step 2 of §9.** 369 files mention `IdxExpr.eval`, 36
use qualified constructors, 24 match exhaustively, and an unknown number prove by induction on
it. A large part of that is another agent's uncommitted work under `FormalRV/Compile/`,
which also contains `IndexNormalization.lean`, a Lean model of the compiler's old
printer-side normaliser (first-occurrence order, one trailing literal): under the
no-duplication ruling that model should target `Core/Symbolic/Poly` instead, and it is not
mine to edit. The migration itself is mechanical (a wrapper `IdxExpr.eval := NExpr.eval`,
`NExpr.eval` added to every `simp only [IdxExpr.eval]`, two arms in every exhaustive match and
induction) but it edits hundreds of files that are in flight today, so it starts when the
owner opens the window, with the snapshot-first rule above.

**Lane results of the `.qppm` regeneration (2026-09-21, evening).**

- `GE2021.qppm` was NOT `progc` output before this session: another agent's tool had
  written it with named physical resources (`meas: ppm0_Meas_…(…)`, `ancilla:`, `record:`,
  `parity:`, `embedding:` fields) that their uncommitted
  `Audit/CompilationApproximation_2026_09_05/ShorLegacyResources.lean` reads
  (`qppm_authored_gadget_contract_def`). `progc` cannot produce that format, so the condition
  "a correct compiler" does not hold for that unit; it is RESTORED from the snapshot. Its
  canonical spelling waits for that tool to route its expressions through the service.
- `Gidney2025.qppm`, `CainXu2026.qppm`, `Shor.qppm` and the other non-reproducible
  units are regenerated by the current `progc` and kept, as ruled. The uncommitted
  `ShorLegacyResources.lean` pins the OLD compiler's structure of them (`semantic_body_pins`,
  `saved_scope_pins`, and `gidney_missing_quantum_contract`, which expects a `spec prepConst`
  block the current compiler no longer emits), so that module is red for structural reasons,
  not spelling; its owner decides between the old artifacts and the current compiler.
- Spelling-only pin updates (one string each), for their owners:
  `Audit/CompilationApproximation_2026_09_05/StructuralNparHCorpus.lean`
  `ExShor.missing_quantum_contract`: `meas: n·6, frame: n·6` → `meas: 6·n, frame: 6·n`;
  `Examples/DJ/PPMResource.lean` (already red before this session: it expects one-line spec
  blocks with `meas: n·6+(6+n·6+(n·6+n))`): the artifact now reads `meas: 6·n, frame: 8·n` for
  `djOracle` and `meas: 19·n+6, frame: 21·n+7, …, bound: upper` for the program.

### 2026-09-21 — The pass is the default and covers program terms; placed blocks are gone

Two owner rulings on reading `Gidney2025.qppm`: (1) `anc[0+0+0+0+0+S·((ell+1)·3)+0+jOut·3+0+0]`
must not be emitted — every symbolic expression, program terms included, goes through the
simplification pass before printing; (2) `@ shift(e):` as a block is illegal — a placement
rides on the instruction. Done in the compiler: `Qppm_ast.map_exprs` runs the canonical
re-spelling over every body expression, the pass is ON by default in `progc`, `qec`, `sys`,
`lower` and `qec_sys` (`--no-canon` opts out), `prog.ml` no longer desugars `g(args) @ shift(e)`
into `CEmbed` (the Lean `.prog` reader refuses the block form, `Parser.lean:1234`), and
`render_body` folds a remaining `Embed` into the call's map or refuses. The example now reads
`anc[3·S+3·(S·ell)+3·jOut+1]` and `gidneyAddNoCarry(D, cb+j·(2·D+(2^(w1)-w1)-2)) @ shift(dlogBase)`;
no artifact of the corpus prints a placed block. G1's "program terms are never touched" is
therefore withdrawn by the owner: values are still preserved by `canon_eval`, trees are not,
and proofs that match parsed `.qppm` trees need the canonical tree.

### 2026-09-21 — The 17 kept `.qppm` units are regenerated with the body-level pass

Snapshot first (`compiler/_scratch/canon/before/`), then `progc --write --force` on the 17
units the compiler reproduces, then `progc --check`: 17 line-identical, 0 differ, 0 refused.
The five artifacts the compiler does not produce (`GE2021`, `DJ`, `Grover`,
`Lookup`, `LookupLegacy`: the rich format with ancilla/record/parity/embedding fields, or a
different bound label) are restored from the snapshot byte for byte and left to their owner.

| unit | lines changed | placed blocks before | worst line before → after |
|---|---:|---:|---|
| `Shor` / `ShorLegacy` | 1,929 / 1,978 | 3 / 3 | 1,378 → 340 |
| `Gidney2025` | 2,068 | 14 | 8,264 → 4,764 |
| `CainXu2026` | 2,648 | 0 | 21,085 → 4,870 |
| `MeasAdder` / `MeasAdderLegacy` | 429 / 363 | 0 | 153 → 130 |
| `primer` | 225 | 0 | 148 → 141 |
| `cuccaro`, `gidney`, `modmult`, `DJLegacy`, `GroverLegacy`, five `9x_Pauli*` | 22–504 | 0 | unchanged |

No artifact of the corpus prints a placed block or a `+0` program term. Two `+0` remain in
`Gidney2025.qppm`, both inside `assumes`/`ensures` assertions (`|a⟩_q[0, 3*n+0 : 3)`): that
is the author's own spec text in `Gidney2025.prog`, copied verbatim, and spec text is a
parse target of proofs, so the compiler leaves it alone (a one-token source edit for the
owner). `Shor_LP2.qppm` (3 placed blocks, another agent's uncommitted artifact, not a
`progc` unit) is not touched.

**Lanes.** The 25 Lean modules the binding inventory lists for the 17 units were rebuilt:
23 green, 2 red, both red before this step and for reasons unrelated to spelling:
`ShorLegacyResources` pins `spec prepConst` in `gidney.qppm`, which no version of that
artifact (HEAD, snapshot, now) contains; `DJ.PPMResource` pins each spec block of `DJLegacy.qppm`
as ONE line, and the blocks have carried nine lines (the compiler's `verify` clauses) since
another agent's regeneration. Its two resource-text pins were updated to the canonical
spelling (`6·n`, `19·n+6`, `21·n+7`; the values are unchanged) so that they are right once
the owner restates the block shape.

**`.qec`.** The regeneration script now runs the reproducibility test with `--no-canon`
(the pass is the default), retries a locked write and reports `locked` instead of crashing.
Its second pass regenerated `primer`, `ZZmerge`, `LoopMerge`, `GadgetLoop`
(4 listings, longest lines unchanged at 313) on top of the nine of the first pass; 8 refusals
are the `Before/`, `duplicate_formals` and `ignored_code_distance` examples, which exist to
be refused. The 15 surviving `.qec` siblings of the regenerated units (all unbound) are then
re-lowered from their new `.qppm` so that the two layers agree; `Gidney2025.qec` and
`CainXu2026.qec` are deleted in another agent's working tree and are not recreated.
That re-lowering exposed one consequence of retiring the block form: R1's call rule refused a
call with a placement map (`!ctl!modMulMCP(…) @ shift(m)` in both Shor units), because the
placement used to reach it as an `Embed`. Rule R1.7' now lowers a placed call as the call
under an `Embed` of its offset, the composition the embed rule already performs; `dune test`
passes, `Shor.qec` re-lowers to the same 11,982 lines and resource totals with the
canonical spelling. `GroverLegacy.qec` is not re-lowered: its lowering runs out of memory (the
same unit the pass skips for its 270 MB `.sysprog`), which predates this work.

### 2026-09-21 — Soundness audit, the two remaining hook bypasses, the Lean emitter, and the rest of the corpus

Owner ruling: the system must be sound, and no emitted expression may be unsimplified
(`0+0+0`, `r+r+0`).

**Soundness.** `#print axioms` on `norm_eval`, `eq_of_norm_eq`, `canon_eval`, `le_of_norm_le`,
`GExpr.canon_eval`, `IdxExpr.canon_eval`, `IdxExpr.eval_eq_of_norm_eq`: only `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`. The compiler never normalises on its own: every
re-spelling is the Lean normaliser's (`nexpr_canon` service), and the printed text is checked
back by the parse–print fixpoint (`progc --check`) and the round-trip pins.

**Two bypasses found in the OCaml emitters, both closed.** (1) `Sys_ast.with_render_cache`
replaced the installed normaliser by the cached legacy `norm` for the whole `.sysprog` render,
so the pass never reached a `.sysprog` while the flag claimed otherwise; it now keeps an
installed normaliser (which memoises on its own) and falls back to the legacy cache only when
none is installed. Verified on `DJLegacy`: the canonical and `--no-canon` listings now differ
(`abase + dbase + 17` vs `dbase + abase + 17`; the guard indicators fold). (2) `Qec_print.fmt_region`
printed region coordinates with the raw printer; it goes through `fold_pr` now. `dune test` passes.

**The Lean emitter has the pass too.** `FormalRV/QParamPPM/CanonExprs.lean` (additive):
`QParamPPMAST.mapExprs`, `QppmFile.mapExprs`, `QppmFile.canonExprs` over `GExpr.canonOrSelf`,
with `GExpr.canonOrSelf_eval` from `GExpr.canon_eval`; a placement keeps its `#i` shape (only
the offset is re-spelled). `scripts/emitters/EmitQppmExamples.lean` applies it before `Render.renderFile`.
Compiles in 27 s.

**The corpus, swept at all four layers** (`compiler/_scratch/canon/corpus_junk_sweep.txt`):
- `DJ.qppm`, `Grover.qppm`: `progc` output plus `scripts/AnnotateScopedEmbedding.py`'s
  four fields — regenerated and re-annotated (429 and 797 hits → 0). The annotation's own
  strings (`9*n+3`, …) are the script's text and parse in the program dialect.
- `LookupLegacy.qppm`: regenerated, then RESTORED from the snapshot. Its rebuilt lane
  `LookupRetainedResources` refused the new program resource line: the current compiler
  prints `meas: 6·W+79 … bound: unknown` where the shipped artifact has the solved recursion
  `6·W·2^d + 79·(2^d - 1) … bound: upper`. That is a VALUE change (the recursive resource
  contract of `unaryQROMSegCoh` is no longer solved by `progc`), not a re-spelling, so rule
  (3) applies and the artifact keeps its 483 old spellings until the compiler solves the
  recursion again. The same holds for `Lookup.qppm` and `LookupInputs.qppm`.
- `Lookup.qppm` and `GE2021.qppm` also carry spec blocks older than their `.prog`
  sources (`requires N ≤ d ∧ …`, `assumes {{ Σ x < 2^n …` are absent from the artifact and
  present in the compiler's output), so a regeneration would change the spec text the paper
  proofs consume — the owners' decision.
- `Shor_LP2.qppm`, `GlobalCapacity/LookupInputs.qppm`: other agents' uncommitted or
  untracked artifacts, not `progc` units.
- `Shor.sysprog`, `ShorLegacy.sysprog` (`x + x`, 270 each) and the `.sysprog` corpus at large:
  not regenerated (the current R2 output is structurally different and 40× larger); the emitter
  is now canonical for the next regeneration.
- Hand-written `.sysprog` VM inputs (`EncoderPhase`, `FrameTraversal`, `IdleMaintenance`,
  `ScalableResourceBounds`: `data[0 + 0]`) and authored `.prog` text (`3*n+0` in
  `Gidney2025.prog`, one `+0` in `Shor.prog`): sources, not compiler output; listed for
  their authors.
- `x-x` / `x+x` hits in the audit artifacts are `w-w/2` and `ell+ell·(W3a-2)`: sound and
  canonical, false positives of the sweep.

**Lanes of the regenerated DJ/Grover artifacts** (14 modules): 11 green as they were;
`DJ.CompiledResources` (an untracked module of another agent) needed one line (its `omega`
after `simp` has no goal left once the column reads `19·n+6`) and is green — the edit sits in
the owner's working copy, not in this commit; `Grover.ArtifactIsTheCompilation` and
`PPM.Proofs.PPMSyntaxPins` were red before and stay red for a reason that is not spelling:
they pin the Lean compilation's record layout (`-> m[0]`, `m[1]` per cell) against the OCaml
artifact's (`-> m[6·i]`, `m[6·i+1]`). Rendering both sides shows the canonical Lean spelling
of every index equal to the artifact's (`anc[3·i]` on both sides, `anc[0+0+i·3+0]` before the
pass), which is the two normalisers agreeing on a real program; the `m` indices differ by
layout, the owners' divergence (see `the-ocaml-compiler-has-diverged-from-the-lean-emitter`).

### 9. What remains duplicated, and the cost of removing it

Measured on 2026-09-21. The semantics, normal form and decision procedures are single. The
syntax carriers are not:

| carrier | files | notes |
|---|---:|---|
| `GExpr` (Lean, `.prog`/`.qppm`) | 1,542 | 24 files match exhaustively (a `recBand` arm) |
| `IdxExpr` (Lean, `.qec`/`.sysprog`) | 722 | 42 files match on `tableMax`; its constructors are a subset of `NExpr`'s with the same names |
| `SExpr` (Lean, spec columns, exact ℂ tower) | 663 | a different language (true subtraction, exact division, sums, real leaves); its ℕ fragment bridges through `sexpr_nat` |
| `gexpr` / `idx` (OCaml) | 16 / 58 modules | `idx` is `gexpr` minus `GIfLt`/`GRecBand`/`GSum` plus `TableMax` |

Collapsing them is mechanical but wide, and it edits files other agents own, so it is its own
phase with a coordination window, in this order:

1. **OCaml first** (no Lean impact): one `expr` type in `gexpr.ml` with all constructors,
   `idx` and `gexpr` as aliases of it, `of_gexpr` becoming the identity; 74 modules, about a day.
2. **`IdxExpr := NExpr`**: the constructors already coincide; the two extra arms (`ifLt`, `sum`)
   must be added to every exhaustive match and refused by the `.qec` printer; `IdxExpr.eval`
   becomes `NExpr.eval` with its defaulted table argument kept as a wrapper so call sites
   compile unchanged. 722 files rebuild; proofs that `simp only [IdxExpr.eval]` need the
   `NExpr.eval` equations added to their simp set.
3. **`GExpr`'s arithmetic on `NExpr`**: `GExpr` keeps `recBand`, so it cannot be an alias;
   the honest end state is `GExpr` as a two-constructor wrapper (`nexpr`, `recBand`) or
   `recBand` added to `NExpr` with its reserved-table evaluation. 1,542 files, with the parsed
   program pins (`ports-exactly`) the risk to measure first.
4. **`SExpr`** stays a separate language; only its ℕ fragment shares the system, which it
   already does through the bridge lemmas and `sexpr_nat`.

Until then the carriers are held together by proofs, not by identity: `toN_eval`/`ofN_eval`
per type and the round-trip pins per printer.

### 2026-09-21 — §9 executed: ONE carrier (`GExpr = IdxExpr = NExpr`), branch `refactor/one-expression-carrier`

Owner ruling: remove the duplication, and the previous proofs must still work.  Done in a
separate worktree with its own build cache, so nobody's build broke while it was red.

**The design, forced by how Lean resolves names.**
- One inductive `FormalRV.Symbolic.NExpr` with the UNION of the constructors:
  `var lit add sub mul div pow mod idx ifLt tableMax recBand`.  `GExpr` and `IdxExpr` are
  `abbrev`s of it; each namespace re-`export`s the constructor names it always used, and
  `IdxExpr.arr` is a `@[match_pattern]` alias of `idx` (an alias resolves in patterns, and the
  case tags of `induction … with` use the constructor's own name, `idx`).
- NOT a binder: the OCaml `Sum` of a resource column never enters the carrier.  `Canon_service.canon`
  abstracts each `Σ` as a fresh opaque atom `#sumK` (its bound and body canonicalised on their
  own) and substitutes the tree back after decoding — the normaliser treated a sum as an atom
  anyway, and a binder inside the program-layer carrier would have made every substitution
  lemma over it capture-sensitive (40 proof files by induction over `GExpr`).
- ONE evaluator, `NExpr.eval {E} [ScalarEnv E] (env : E) (aenv := [])`, `@[simp]`.  `GExpr.eval`
  took an association list and `IdxExpr.eval` a function; both are `ScalarEnv` instances, the
  list the `@[default_instance]` so the 200+ `e.eval []` sites still elaborate, and
  `ScalarEnv.get_varEnv` / `get_fun` are `@[simp]` so a `simp [GExpr.eval]` yields the old
  `find?` / `env s` shapes.  The layer evaluators are `abbrev`s with a binder typed `GExpr`
  (resp. `IdxExpr`): field notation `e.eval` on `e : GExpr` requires a parameter literally typed
  `GExpr` in the function it finds first, which is why an `export` of `eval` does NOT work
  (measured: "does not have a usable parameter of type `GExpr`").
- The layer methods (`prettyP freeVars arrSyms subst avoidsVar`) stay real definitions under
  `GExpr`, with their recursion written qualified, and get reducible aliases
  `_root_.FormalRV.Symbolic.NExpr.m` with an `NExpr`-typed binder: a pattern-bound subterm of
  `.add a b` is typed `NExpr`, so `a.freeVars` looks up `NExpr.freeVars`.  ⚠ NO alias for
  `pretty`: the `.qec` dialect has its own `IdxExpr.pretty`, so a `.pretty` on a subterm of
  unknown layer fails loudly and is qualified by hand rather than picking a dialect silently.
- `simp only [GExpr.eval, …]` unfolds the abbreviation and stops; `scripts`-side rewriter
  (`simp_only_augment.py`, in the session scratchpad) appends `NExpr.eval` and the two lookup
  lemmas to every `simp only` / `simp_all only` / `dsimp only` list naming `GExpr.eval` or
  `IdxExpr.eval`: 243 lists in 59 files, one token each, values untouched.  `rw [GExpr.eval]`
  (16 sites) and `rw` with a lemma whose head is the alias are repaired by hand as the build
  finds them (`kabstract` matches head symbols before defeq).
- Every exhaustive `match` / `induction` over either type gains the other layer's arms
  (`tableMax` for `GExpr`; `ifLt`, `recBand` for `IdxExpr`), mechanical case by case.
- The bridges `NExprOfGExpr` / `NExprOfIdxExpr` keep only `canon` and the three theorems, now
  instances of the generic ones; `NExprBridgePins` (round-trips of an embedding that no longer
  exists) is deleted; the reflection instance `ToExpr NExpr` is derived once in
  `Core/Symbolic/ToExpr.lean` and the three `deriving instance … for GExpr/IdxExpr` sites and
  `FromProg`'s hand-written instance use it.

**Revision of the same day: the layer names became tokens.**  The `abbrev GExpr.eval` design
left two spellings of one term (`GExpr.eval env aenv a` from the layer, `NExpr.eval env aenv a`
from a pattern-bound subterm), and `rw` matches head symbols before defeq, so hypotheses stopped
rewriting goals.  `GExpr.eval`, `GExpr.subst`, `GExpr.freeVars`, `GExpr.arrSyms`,
`GExpr.prettyP`, `GExpr.avoidsVar` and `IdxExpr.eval` are now term MACROS for the one function
under `FormalRV.Symbolic.NExpr` (the evaluator's token takes the applied form only, because a bare
constant with an optional parameter is eta-expanded with its default); the real definitions sit
under `NExpr` with `NExpr`-typed binders, so field notation on either spelling of the receiver
finds them.  A simp/rw/unfold list must then name the constant — or, for the evaluator, the
layer's equation lemmas `GExpr.eval_var … GExpr.eval_recBand` / `IdxExpr.eval_lit …`, stated in
the exact shapes the former arms had (`find?` on a list, `env s` on a function, the `getD` form
of a `.qec` table read) — which the rewriter did for 729 evaluator mentions and 166 other
tokens in ~130 files.  `pretty` keeps a real declaration per dialect and no `NExpr` alias, so a
`.pretty` on a subterm fails loudly and was qualified by hand (`Show`, `Render`, `RenderCheck`).

**Third revision: the constructor names are `@[match_pattern] abbrev`s, not `export`s.**  An
`export` alias is not reachable through a RESTRICTED open — `open FormalRV.Shor.Program.GateLang
(GExpr)` then `GExpr.add` fails with "unknown constant" (measured), and four modules open the
namespace that way — while an abbreviation is a declaration of the namespace and resolves in
terms, in patterns (`match_pattern`) and through any open; `induction … with | idx` still uses the
constructor's own name.  A constructor applied by dot notation to a receiver typed `GExpr`
(`n2.add x`) is the one spelling no alias serves; it occurred in two files and was rewritten to
prefix form.

**The fallout, by class (worktree build, rounds 1–3).**
- missing `tableMax` alternatives in `induction … with` over the carrier: cloned from the `idx`
  alternative by `fix_missing_alts.py` (a proof either passes or fails, nothing silent);
- missing `tableMax` arms in DEFINITIONS: cloned the same way but REVIEWED one by one, because a
  blind clone can change meaning — `File.groundArr` came out grounding a table maximum as a table
  read and was corrected by hand; `ifLt`/`recBand` arms of `.qec`-layer definitions written by
  hand (`arrNamesOf`, `groundArr`);
- a private lemma named `eval_var` shadowed by `GExpr.eval_var` inside a `GExpr.`-named theorem
  (`CostSymFast`): one proof restated;
- the rewriter's first version dropped one comma in a `rw` list (`WindowedComposedAt`); every
  rewritten file was scanned for that shape and it was the only one;
- everything else red in the worktree is red in the main tree too, checked module by module by
  building the same module there (`compare_errors.py` strips positions): `Ex2`–`Ex5`, `ExD`,
  `Kernel.Bridge/Refinement/MagicWeld` (a `frame`/`call` constructor of the QEC statement types),
  `CostSymFast` (its induction already lacked `ifLt`/`recBand`), `CallInv`, `ReadCellLowering`,
  `CircBaseComCPTP`, `HoareDensity` (all pin `toBaseCom`/`expand1` shapes that moved), and the
  artifact readers (`SpecTargets`), which fail at HEAD because the `verify` clauses of the
  regenerated `.qppm`s are understood only by an uncommitted reader in the main tree.

### 2026-09-22 — Rounds 4–7 classified, the merge into the main tree designed

**The last three build rounds** added no new fallout class.  Every module that is red in the
worktree at the end of round 7 is one of: red in the main tree too (identical error text once
positions are stripped, `main_baseline_probe1..14.log`); red only because the worktree is at HEAD
while the main tree carries uncommitted readers, parsers and lemmas the module needs (the `verify`
clauses, the `.sysprog` parser, `modmult.prog`); or a file another agent has MOVED in the main
tree, whose committed copy is stale against HEAD's own lemmas — `Audit/Gidney2025/Resource/
Tail.lean` calls `gLoop4Step_elab_cost` at fuel `f` where the lemma needs `f + 4`, and
`cmpBlock_elab_cost` without its `24 ≤ F` proof; the moved copy in the main tree passes both
(probe 14) and passes green there.  None of the three is the carrier.

**The merge is a per-file three-way merge, not a copy.**  For every file the worktree changed:
base = the HEAD blob, other = the worktree file, current = the main tree's working copy — at the
path another agent moved it to, when it was moved (37 audit modules; the target is the unique
untracked file of the same name under the same paper directory).  `git merge-file` decides;
97 files whose main copy equals HEAD are straight copies, 40 merge cleanly, 14 conflict.  Every
conflict hunk was read; the resolution is by file, recorded in `merge_to_main.py`:
- the carrier's own modules (`IdxExpr`, `QParamQEC/File`, `OfGExpr`, `QParamSpecSys/Spec`,
  `System/Compile`): the worktree side — the main tree's uncommitted hunk there is another agent's
  `tableMax` constructor and its arms, which the one carrier already carries.  Their one-line
  print change (`fmt 31` on the right operand of `^`) is re-applied on top so that nothing of
  theirs is lost; ⚠ it is out of step with the committed `RenderCheck` pin `2^k^2`, which is
  therefore red in the main tree before and after the merge — their pin to update, not mine;
- audit modules and `RelocAdderBasis`, where they changed the same lines (fuel bumps, `[]` →
  `aenv`, deleted blocks) and my side only respelled a `GExpr.eval` in a lemma list: their side,
  and `simp_only_augment.py` is re-run over the whole main tree afterwards — it is idempotent and
  also catches files created since the branch was cut.
Both trees are CRLF checkouts while HEAD blobs are LF, so the merge runs on LF-normalised copies
and writes CRLF back.  `Core/Symbolic/ToExpr.lean` is added and `QParamQEC/NExprBridgePins.lean`
removed (its content became the two `canon` modules).

### 2026-09-22 — The merge into the main tree, executed

Branch `refactor/one-expression-carrier` is committed (`8ce1b82e`, 152 files) and merged into
the main working tree by `merge_to_main.py` (`compiler/_scratch/canon/tools/`): 87 straight
copies, 47 clean three-way merges, 16 files resolved by the recorded per-file rule, one module
added (`Core/Symbolic/ToExpr.lean`), one removed (`QParamQEC/NExprBridgePins.lean`), zero
conflicts left.  The OCaml compiler builds and its test suite passes in the main tree
(`opam exec --switch=4.14.1 -- dune build && dune test`).

⚠ **An incident, fully reversed.**  `simp_only_augment.py` was first run over the main REPO ROOT
and touched 3,217 files, most of them other agents' SHA-pinned draft packages under `tmp/`; a
verified inverse (`unaugment_tmp.py`: the v1 forward rewrite of the restored text must equal the
current text byte for byte, with the committed blob as fallback for copies) put every one of them
back — 3,177 restored, 0 not invertible.  The run also exposed three defects of the rewriter,
now fixed and unit-tested: a simp list nested in a rw list got the rw spelling and a second
occurrence was deleted (`[GPred.eval, ]`); an `unfold` line ending in an enclosing list's comma
lost it; namespace-qualified spellings (`FormalRV.QEC.Parametric.IdxExpr.eval`) were missed.
The repaired rewriter was then run over `FormalRV/` and `scripts/` only: 916 tokens in 353 files
that are not in the branch's change set — other agents' uncommitted modules, which need the
respelling to compile against the one carrier (the layer method names are macro tokens: a
qualified or list-position spelling of them is an unknown constant).  Their owners are told in the
session report; the list is `compiler/_scratch/canon/merge/rewritten_foreign.txt`.

**The main-tree build, three rounds (2026-09-22).**  Round 1: 11,240 of 11,467 jobs built, 34 red; round 2 (incremental): 16 red; round 3: the pre-existing set only.  Every red module is one of: red at HEAD or in the pre-migration baseline with the same error text (the QParam examples, ParserCheck, the Kernel frame modules, CostSymFast, CallInv, the moved semantics pins, the modmult and DJ/Grover artifact pins); or broken by another lane's uncommitted change (NparHPin against the rewritten .qppm map reader, ResourceControls and SystemDemos.Proof against the 19 September .sysprog regeneration, RenderCheck against the fmt 31 print tweak kept for its owner).  Carrier fallout found in other lanes' new modules and fixed in place: missing ifLt/recBand arms in 12 index definitions and their closure proofs, one untyped lambda environment in 20 places, bare equation-lemma names in 126 files whose layer namespace is not open, one table-maximum proof (TableMax), one bound definition (ExprBounds), and AncBand's normaliser, which lacked three committed QECStmt constructors.  SystemDemos.Proof binds nine listings and dies without output after about twenty minutes; each listing binds alone (2 to 7 minutes), so that is the module's scale, not the carrier.

### 2026-09-22 — Using the one carrier: one simp set, one canonicaliser, 31,051 names fewer

**The proof-side payoff of §9, first instalment.**  With `GExpr = IdxExpr = NExpr`, "evaluate this
index expression" is one operation, so it gets ONE name in proofs: the registered simp set
`nexpr_eval` (`Core/Symbolic/EvalSimp.lean` registers it; `EvalSimpCore.lean`, `QParam/GateLang.lean`
and `QParamQEC/IdxExpr.lean` tag the evaluator's equation lemmas into it, next to where they are
stated).  Every `simp`/`simpa`/`simp_all`/`dsimp` list that spelled the twelve equations out —
1,664 lists in 812 files, most of them written by the migration's own rewriter — now says
`simp only [nexpr_eval, …]` (`collapse_simpset.py`, innermost lists first).

★ The set is EXACTLY the equations.  The companions that ride along in those lists
(`List.find?_cons`, `Option.getD_some`, `Nat.zero_add`, `GPred.eval`, `NExpr.subst`, measured at
139/108/102/93/75 occurrences) were deliberately left out and left explicit: putting them in the
set would have made 1,600 other lists rewrite further than they did, and the point of this step
is to shorten proofs without changing a single one's behaviour.  A second, opt-in set carrying the
companions is the natural next step once a lane wants it.

**One canonicaliser.**  `QParamQEC/NExprOfGExpr.lean` and `NExprOfIdxExpr.lean` had become
byte-for-byte twins (`canon` + three theorems each); they are gone, replaced by
`Core/Symbolic/Canon.lean` (`NExpr.canon`, `canon_eval`, `eval_eq_of_norm_eq`, `eval_le_of_norm_le`,
generic over the environment).  `QParamPPM/CanonExprs.lean` and `scripts/lean_checks/CheckNatPolyAgreement.lean`
name it.  Root imports updated.

**What this does not yet do.**  It does not move arithmetic proofs onto `nexpr_eq`/`nexpr_le`; that
is per-proof work in the lanes.  It does not touch `rw`/`unfold` lists (a simp set is not a rewrite
rule).  The `.sysprog` corpus and the owner decisions of §5 are unchanged.

### 2026-09-24 — Pilot: does the one carrier make proofs shorter?  Measured, not assumed

**A. Duplicated evaluation lemmas, retired.**  Six modules proved their own copies of the three
variable-lookup facts (a `cons` of a different name is skipped, a `cons` of the same name shadows,
an unbound name reads `0`) — ten copies in all.  They are now stated once on the carrier in
`Core/Symbolic/EvalSimpEnvSet.lean` (`NExpr.eval_var_cons_ne`, `eval_var_cons_self`,
`eval_var_unbound`, `eval_var_nil`), and the three tracked modules take them by `export`:
`QParam/GateLangLemmas.lean` 66 → 56 lines, `QParam/ExH_QFT.lean` 1,400 → 1,393 (elaboration
81 s → 71 s), `QParam/Ex1_ParallelH.lean` 724 → 710, all clean.  The copies in the moved Gidney
audit modules are their owners' to retire.

**B. The opt-in companion set `nexpr_env`** (`EvalSimpEnv.lean` registers it, `EvalSimpEnvSet.lean`
tags the association-list lookup lemmas, the three `Nat` identities and the four lookup facts).
⚠ Measured limit: putting it into an EXISTING `simp only` list rewrites further than the original
did, and a `show` pattern downstream stops matching (two proofs in `Ex1_ParallelH`).  So the set is
for new proofs and for lists with no shape-sensitive successor; the mechanical collapse stays at
`nexpr_eval` exactly.  In the two Examples files with the most evaluation (`Grover/GadgetSpec`,
`Ex1_ParallelH`) the lists were already minimal after the collapse: the remaining `omega` calls are
band arithmetic (`base + i - base = i`), not expression evaluation.

**C. The verified normaliser as a tactic** (`nexpr_eq` on `simp only [defs, nexpr_eval]` goals):
not yet measured — the experiment's lane (`Examples/Grover/CCXCompact*`) is outside the root's
import closure and carried pre-migration oleans, and rebuilding it concurrently with the full build
clobbered both (see below).  It is queued behind the next full round.

**Where "the tree compiles" applies.**  Of 5,865 modules under `FormalRV/`, 1,684 are in the root's
import closure that `lake build` validates; 2,983 still carried pre-migration oleans and 1,198 had
never been built — other lanes' untracked modules (`Audit/CompilationApproximation_2026_09_05` 760,
`Examples/CompilerExport` 295, `Audit/Gidney2025` 297, …).  They meet the carrier only when their
owners build them; the respellings are in place, the rest is unknown.  Registering a lane in the
root import is the owner's call and is what would put it under the full build's guarantee.

⚠ **Incident, and the rule it re-taught.**  A targeted `lake build` started while the full round 5
was running clobbered 15 oleans (`failed to open file … CircMzFragment.olean`); the round had to be
repeated.  One lake build at a time on the shared cache.

### 2026-09-24 — Every artifact is the compiler's, and the compiler has no unsimplified output

**The owner's ruling** (after finding `anc[0+0+i·3+2]` in `GE2021.qppm`): regenerate every
artifact with the compiler, no text patching, and delete the code paths through which an
unsimplified artifact could still be produced.

**Producers removed.**
- The `--no-canon` switch is gone from `qppmc progc | lower | qec` and from `qec_sys`; the pass
  runs unconditionally (`Canon_emit.enable ()` at every entry).  `regenerate_canonical.py` lost
  its flag-off mode (the script itself was removed on 2026-10-11: it had run).
- `scripts/AnnotateScopedEmbedding.py`, the patcher that wrote four hard-coded resource fields
  (`ancilla`, `record`, `parity`, `embedding`, with its own expression strings) into the DJ and
  Grover `.qppm`s after emission, is deleted.  The resource line is DERIVED, never transcribed
  (`progc.ml` §1); the modules that pinned those four fields (`Examples/DJ/CompiledResources`,
  `CompilationChecks`, `CompiledTheorem`, `PPMProof`; `Examples/Grover/CompiledResources`,
  `CompilationChecks`, `CompiledWitness`) now pin text that no tool produces, and are their
  owners' to re-derive from the compiler's fields or retire.
- Two `.qppm` files with NO `.prog` source (`Examples/Shor/Shor_LP2.qppm`, 1,742 odd lines;
  `Examples/GlobalCapacity/LookupInputs.qppm`, 129) and every example unit the compiler REFUSES by
  design (`…/Before/*`, `ControlScope/Rotation`, `RecursionAdmission/Helper`,
  `ResourceComposition/Table`, `ContractedExtraction/{Addressed,Maintenance}`,
  `GlobalCapacity/{Renamed,CallResourcesCaptured}`, `SourcePasses/{Before/*,Current/*}`) are
  deleted with their hand-written `.qec`/`.sysprog` siblings — 17 units, list in
  `compiler/_scratch/canon/merge/deleted_artifacts.txt`, originals under
  `compiler/_scratch/canon/before2/`.  The Lean modules that read them (`Examples/CallSummaries/
  Audit`, `CodeSelection/Audit`, `ContractedExtraction/*Audit`, `ControlScope/Rotation`,
  `GlobalCapacity/{Audit,LookupSource,LookupText,Renamed}`, `RecursionAdmission/Helper`,
  `ResourceComposition/{Recursive,Table,TableReader}`, `SourcePasses/{Audit,ArtifactAudit}`,
  `SystemResources/{GadgetLoop,LoopMerge}`, `CompilerExport/{ConditionalIndices,
  CorpusBoundFixtures,SystemRoundtrip}`, `Audit/CompilationApproximation_2026_09_05/
  StructuralNparHCorpus`) lose their input; the core-bound `Examples/QParamPPM/GadgetLoop.qppm`
  is a different file and is intact.

**Regenerated.**  All 22 `.qppm` units by `progc --write --force`, `progc --check` 22 line-identical.
`GE2021.qppm` is now the compiler's text: the other lane's named-resource fields
(`meas: ppm0_Meas_…`, `ancilla:`, `record:`, `parity:`, `embedding:`) that
`Audit/CompilationApproximation_2026_09_05/{ShorLegacyResources,EkeraNamedResources,
EkeraHierarchyRows,EkeraCallHierarchy}` read are gone.  `Lookup`/`LookupLegacy` say
`bound: unknown` where the shipped text claimed a solved recursion no version of the compiler in
the history derives (`recursive_gadgets` + a ceiling arm ⇒ `unknown`, `progc.ml` §"the label
follows the counting rule"); `LookupRetainedResources` pins the old claim.  Every unit's `.qec`
and `.sysprog` is regenerated by `qppmc qec` / `qppmc sys` (log `compiler/_scratch/canon/
regen_listings2.log`).

**Two emitter gaps the check found and closed** (the pass had not reached them):
`synthEps: synthEps[k+1+2]+…` and the `within ||.|| <= …` error budget of the `.qppm` resource
line (now `norm_e`/`pretty_col` in `progc.ml`), and the `.qec` gadget-header widths
`Surface[n*3 + 3 + n*3 + n*3] LogicalAncilla` (now `Qec_ast.width_normalizer`, installed by
`Canon_emit.enable`).

**The independent check.**  `scripts/artifact_checks/check_artifact_canonical.py` + `scripts/emitters/CanonExprLines.lean`:
every expression span of an artifact is parsed in its dialect and compared, as a TREE, with its
normal form; a span is reported only when its tree is not already normal (printer spacing is not
a difference; the parse/print round trip is verified per row).  What remains reported is
authored text the compiler carries verbatim by contract (`define hIter … (1 - (n % 2))`, the
rotation angle `pi/2^(j+1)`, `assumes |u⟩_q[base+1+k]`, `ensures ω(…, 2^(k+2))`) — the author's
`.prog` spelling, not the compiler's; canonicalising spec text would change proof-pinned
statements and is a separate ruling.  ★ Forms such as `1 - (1 - (n - 1))` and `b - cw + (cw - b)`
in the regenerated listings are the normaliser's own residuals (the indicator of `n ≥ 2`, the
indicator of `b ≠ cw`), not junk: `1 - (1 - (x - (x + 1) + 1))` DOES collapse to `1`.

### What the owner decides next

Everything that could be done without a ruling is done. Open decisions, restated from §5 with
what the code now defaults to: D1 (constant part of an exponent splits) and D2 (structural
order) are implemented as recommended and were needed to build anything; D3 is decided by
the owner's 2026-09-21 ruling: the pass is on by default in every emitter (`--no-canon` opts
out) and covers program terms, and the 17 reproducible `.qppm` units are regenerated; D4
(named widths in the program dialect, the Phase 5 edit of `Gidney2025.prog`) and D5
(closed forms for `Σ`) and D6 (retiring `IdxExpr`) are untouched.
