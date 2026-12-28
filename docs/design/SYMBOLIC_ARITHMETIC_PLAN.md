# Index expressions and their normal form

Every stage of FormalRV writes sizes, positions and counts as formulas over the parameters:
`cb + 2*ell + 1`, `2^(w+1) - w - 2`, `P[k]`. This document describes the one expression type for these
formulas, the normal form that decides when two of them are equal, the Lean tactics built on it, and the way
the OCaml compiler uses the same verified normalizer to print its output. The Lean part is
`FormalRV/Core/Symbolic`, the OCaml part is `compiler/lib/expr`, and the program that joins them is
`FormalRV/Tools/NExprCanon.lean`.

## 2.8 (G2) Spelling changes, meaning does not

A program that calls `Canon_emit.enable` (section 3.7) prints generated expressions in normal form. This
replaces the spelling of an expression and never its value, by the theorem `canon_eval` of section 3.2.
Without the call, the printers keep the simpler spelling of the compiler itself. A stored artifact is not
rewritten when the normal form changes. It takes the new spelling when it is compiled again.

## 3. The expression system

### 3.1 One expression type

`NExpr` in `FormalRV/Core/Symbolic/NExpr.lean` is the expression type. The file imports nothing else of
FormalRV.

| Constructor | Written | Meaning |
|---|---|---|
| `var s` | `w` | a parameter, a formal or a loop variable |
| `lit n` | `12` | a natural number |
| `add`, `mul`, `pow` | `a + b`, `a * b`, `a ^ b` | as in ℕ |
| `sub a b` | `a - b` | subtraction in ℕ: 0 when `b` is larger |
| `div a b`, `mod a b` | `a / b`, `a % b` (or `a mod b`) | floor division and remainder, with `a / 0 = 0` and `a % 0 = a` |
| `idx name i` | `P[k]` | an entry of a table parameter |
| `ifLt x y a b` | `(if x < y then a else b)` | `a` if `x < y`, else `b` |
| `tableMax name n` | `tablemax(P, n)` | the largest of the first `n` entries of a table, 0 for `n = 0` |
| `recBand lo hi stride` | `c[lo,hi)` | the number whose bits are a band of records, lowest bit first |

The two program layers use this type under their own names. `GExpr` (`FormalRV/QParam/GateLang`) is the
expression of `.prog` and `.qppm`, and `IdxExpr` (`FormalRV/QParamQEC/IdxExpr.lean`) is the expression of
`.qec` and `.sysprog`. Both are abbreviations of `NExpr`, so one theorem about `NExpr` serves all stages.

`NExpr.eval env aenv e` is the one evaluator. `env` gives the values of names and `aenv` the tables. A name
or a table that is not bound reads 0. `env` may be a list of pairs (`VarEnv`) or a function (`Env`); the
class `ScalarEnv` covers both.

Terms have a fixed total order, `NExpr.compare`: first the position of the constructor in the declaration,
then the fields from left to right. The normal form sorts by this order, so a new constructor has to be
added at the end of the declaration.

A bounded sum `Σ` is not a constructor. It binds a variable, and every lemma about substitution would then
have to deal with capture. Section 3.6 says how the compiler treats sums.

### 3.2 The normal form

`norm : NExpr → Poly` in `FormalRV/Core/Symbolic/Poly.lean` turns an expression into a polynomial with
natural coefficients. A `Poly` is a sorted list of monomials with their coefficients, and a monomial is a
sorted list of atoms with their exponents. An atom is a subexpression that the rules below cannot open, with
its own parts in normal form.

| Operation | Rule |
|---|---|
| `+`, `*` | like terms are collected, products are multiplied out |
| `p ^ n`, `n` a literal | computed when `p` is a literal; otherwise multiplied out for `n ≤ 8`, and an atom for larger `n` |
| `p ^ (q + n)`, `n` a literal | `p^n * p^q`: `2^(w+1)` becomes `2 * 2^w` (decision D1) |
| `(b ^ x) ^ y` | `b ^ (x*y)` |
| `p - q` | the common part of `p` and `q` is canceled first; `(x - y) - q` becomes `x - (y + q)` |
| `p / n`, `p % n`, `n` a literal | computed when `n` divides every coefficient of `p`, when `p` is a literal, or when `n = 0` |
| `ifLt x y a b` | `a` or `b` when the two are equal or when the order of section 3.3 decides the comparison |
| everything else | an atom |

The pins in `FormalRV/Core/Symbolic/Pins.lean` show the effect. With `indicator` standing for
`1 - (1 - (rec + n + 1))`, which is always 1:

```lean
#guard norm indicator = [([], 1)]
#guard norm (.pow (n 2) (.add (v "w") (n 1))) = norm (.mul (n 2) (.pow (n 2) (v "w")))
#guard norm (.add (.sub (v "a") (v "b")) (v "b")) ≠ norm (v "a")
```

The last line is a rule that must not hold: `a - b + b` is not `a` when `b` is larger than `a`.

Four theorems carry the soundness. They hold for every environment and every table:

| Theorem | Statement |
|---|---|
| `norm_eval` | the polynomial `norm e` has the value of `e` |
| `canon_eval` | the normal form, written as an expression again, has the value of `e` |
| `eq_of_norm_eq` | two expressions with the same normal form have the same value |
| `le_of_norm_le` | if `Poly.le?` accepts two normal forms, the values are in that order |

None of them assumes that the lists are sorted. An error in the sorting could make two equal expressions
look different, and could not make two different ones look equal. `NExpr.canon` in `Canon.lean` is the
normal form as an expression.

All functions are structurally recursive, so the Lean kernel can evaluate them. A proof by `norm a = norm b`
is a computation in the kernel and does not trust the Lean compiler.

### 3.3 The order

`Poly.le? p q` cancels the common part of `p` and `q` and answers `true` when nothing of `p` is left. This
is sound (`Poly.le?_sound`) because all coefficients are natural numbers. The answer `false` decides
nothing. The function uses no hypotheses: it does not know that `w ≥ 1`, or that `w < 2^w`. The tactic
`nexpr_prep` (section 3.5) is for goals that need such facts.

### 3.4 Connections to the other layers

The program layers need no translation, since their expressions are `NExpr`.

The specification language has a type of its own, `SExpr` (`FormalRV/QParamSpec/QParam/QParamExpr.lean`),
because its subtraction and division are exact and its values are complex numbers. The tactic `sexpr_nat`
(`FormalRV/QParamSpec/Basis/SExprNat.lean`) connects the two. It proves that a specification expression has
the value of a given natural number: it walks the expression, asks `omega` for the side conditions, for
example that a subtraction does not go below zero, and closes the remaining identity with `nexpr_eq`.

### 3.5 Tactics

`FormalRV/Core/Symbolic/Tactics.lean` defines three tactics for goals over ℕ. They read `+`, `-`, `*`, `/`,
`%`, `^`, `min`, `max` and `if x < y then a else b`, and take every other term as an atom.

| Tactic | Goal | Action |
|---|---|---|
| `nexpr_eq` | `t₁ = t₂` | proves it when both sides have the same normal form |
| `nexpr_le` | `t₁ ≤ t₂`, `t₁ < t₂` | proves it when `Poly.le?` accepts |
| `nexpr_prep` | any goal over ℕ | rewrites the goal and the hypotheses to normal form, adds facts about `-`, `/`, `%` and `2^k`, and leaves the goal, usually for `omega` |

Two examples from `TacticPins.lean`:

```lean
example (rec n : Nat) : 1 - (1 - (rec + n + 1)) = 1 := by nexpr_eq
example (w : Nat) (h : 1 ≤ w) : 2 ^ w - w - 1 + w + 1 = 2 ^ w := by nexpr_prep; omega
```

Two sets of `simp` lemmas evaluate a concrete expression. `nexpr_eval` holds the equations of the evaluator.
`nexpr_env` holds the lemmas that look up a name in an environment, and a proof has to ask for it.

#### The pilot twins (Phase 2)

`TacticPins.lean` also restates the arithmetic of four longer proofs about Gidney 2025 and proves it with
the tactics. The original proofs do not use these statements.

| Taken from | Theorems | Content |
|---|---|---|
| `HoareUnloop3StepCells` | `band_width_split`, `hb3`, `hb7`, `hb10` | a record band is the sum of its eleven parts |
| `HoareUnloop3HalfCells` | `trip_room` | the records of one loop trip lie inside the band of the whole loop |
| `HoareTailRow` | `relStride_split` | the stride of a release row |
| `OnePrime` | `toffL3_value` | a Toffoli count |

### 3.6 The normalizer in the compiler

The OCaml compiler has no second copy of this normal form. `lake build nexpr_canon` compiles the Lean
function into the program `.lake/build/bin/nexpr_canon`, and `compiler/lib/expr/canon_service.ml` starts it
as a child process and asks it one question per line:

| Request | Answer |
|---|---|
| `norm <e>` | `ok` and the normal form of `e` |
| `eq <a> <b>` | whether the normal forms are equal |
| `le <a> <b>` | whether `Poly.le?` accepts |
| `ping` | `ok` |

An expression is sent as its tree, for example `(+ (v w) (l 2))` for `w + 2`. No parser of a surface syntax
is involved. An answer that starts with `err` is a failure.

The compiler looks for the program in the repository of the working directory, then at the path in the
variable `FORMALRV_NEXPR_CANON`, then beside its own executable. If a stage needs the program and it is
missing, the compiler stops and prints the command that builds it.

Three kinds of expression need care:

- **Bounded sums.** The bound and the body of a `Σ` are normalized separately. In the expression around it,
  the sum is replaced by a fresh name such as `#sum0`, which no source can contain, and is put back
  afterwards.
- **Record bands and names that are not identifiers.** An expression with one of these is printed as it is.
- **Large literals.** If the normal form has a literal beyond the native integers of OCaml, the expression
  is printed as it is.

### 3.7 Where the compiler applies it

`Canon_emit.enable` (`compiler/lib/export/canon_emit.ml`) sets the normalizer of the printers of `.qppm`,
`.qec` and `.sysprog` and of the block widths of the `.qec` stage. No option switches it. The program
decides:

| Program in `compiler/bin` | Writes | Verified normal form |
|---|---|---|
| `prepare_qppm`, `prepare_qec` | `.qppm`, `.qec` | no: the printers use `Gexpr.fold` and `Gexpr.norm` |
| `qec_sys_staged`, `qec_sys` | `.sysprog` | yes |
| `main`, `prog_passes` | `.qec` of the R1 driver; the front-end checks against stored `.qppm` files | yes, in the commands that print artifacts |

`Gexpr.fold` and `Gexpr.norm` fold constants and collect the terms of a sum. They are OCaml code without a
proof, and they do less: the `.qppm` stage prints an index such as `c[1+0]` as it was generated. The text of
a specification written by an author is not changed in any stage. `prepare_qec --opt cat-cells` asks the
verified normalizer in one case: when it cannot match the indices of a gadget as they are written.

## 9. One type in Lean, a mirror in OCaml

In Lean, `NExpr` is the only carrier: `GExpr` and `IdxExpr` add names for the constructors and nothing else.

OCaml has its own copy of the type, `Gexpr.expr` (`compiler/lib/expr/gexpr.ml`), with the constructors of
`NExpr` and `Sum`. The names `gexpr` and `idx` both stand for it. `Gexpr.of_gexpr` refuses a record band or
a sum where an index is required. The parsers and printers of the two languages are separate programs, and
the tests below compare them.

The compiler also decides some questions itself, without the Lean program:

| Module | Question |
|---|---|
| `Index_equivalence` | are two indices equal, with cancellation inside a subtraction |
| `Nat_inequality` | is one index at most another |
| `Loop_reservation` | does a loop run at most once |

These answers steer the compilation. They are tested, not proved. The resource VM reads the resulting
program with its own arithmetic.

## Tests

| Test | What it checks |
|---|---|
| `Pins.lean`, `TacticPins.lean` | the rules above, including expressions that must stay different; `#verify_clean` shows that the theorems add no axiom |
| `compiler/test/canon_service_test.ml` | the same rules through the child process |
| `compiler/test/canon_sharing.ml` | encoding and decoding of random trees, bounded sums, expressions that stay unchanged |
| `compiler/test/qec_canonical_text.ml` | the printed `.qec` text |
| `compiler/test/index_equivalence.ml`, `index_cancellation.ml`, `nat_inequality.ml` | the decisions made in OCaml |
| `scripts/artifact_checks/check_artifact_canonical.py FILE...` | reports every expression in an artifact that is not its own normal form; the Lean side is `scripts/emitters/CanonExprLines.lean` |

The first two compiler tests skip the questions to the child process when `nexpr_canon` is not built. The CI
workflows build it first.

`scripts/lean_checks/CheckNatPolyAgreement.lean` compares a table of expressions normalized by the compiler
with Lean's own result, by value and by text. `canon_service_test.exe --canon IN.tsv OUT.tsv` writes such a
table. The script reads it from `compiler/_scratch/nat_poly/corpus_canon.tsv`.

## Limits

- The normal form does not decide every equality. Two expressions with different normal forms may still be
  equal, for example when equality depends on `w ≥ 1`.
- It finds no closed form for a bounded sum.
- `Gexpr.idx_eval`, the OCaml evaluator for concrete values, stops with an error on division by zero and on
  overflow, where the Lean evaluator gives a value.
