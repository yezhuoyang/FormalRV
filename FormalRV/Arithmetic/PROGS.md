# `.prog` FILES UNDER `FormalRV/Arithmetic/` — WHAT EXISTS, AND WHAT IS STILL OWED

Every `.prog` here is the **readable form** of the `Gate` definitions in the Lean file it names —
QParam for the circuit, QParamSpec for the specification, in the syntax of
[`../QParamSpec/QParam/00_GRAMMAR.md`](../QParamSpec/QParam/00_GRAMMAR.md).

**These files are checked, not decorative.** Run:

```
python scripts/check_arith_progs.py         # both readers, through `lake env lean`
python scripts/check_gadget_body_scope.py   # a free name in a body elaborates to 0
python scripts/check_prog_no_dup_gadget.py  # one name, one declaring file
```

⚠ `check_arith_progs.py` must use `lake env lean`, never `lake build`: a `.prog` edit does not
invalidate any olean, so `lake build` replays a stale green. All three discover files **by glob**,
so a new `.prog` is covered the moment it lands.

---

## What each file carries

| file | Lean source | gadgets | spec'd | headline theorem it transcribes |
|---|---|---:|---:|---|
| [`Adder/cuccaro.prog`](Adder/cuccaro.prog) | `Cuccaro/CuccaroAdderDef.lean`, `CuccaroAddConst`, `CuccaroSubConst`, `CuccaroCompare`, `CuccaroModReduce`, `CuccaroSQIRCondAdd`, `CuccaroSQIRStyle`, `CuccaroSQIRDirtyFlag/` | 18 | 17 | `cuccaro_adder_correct_full` |
| [`Adder/gidney.prog`](Adder/gidney.prog) | `RippleCarryAdder/RippleCarryAdderDef.lean` | 15 | 11 | `gidney_adder_correct_full` (`…Correctness.lean:78`) |
| [`ModMult/modmult.prog`](ModMult/modmult.prog) | `ModMult/ModMultDef.lean` (+ `use ../Adder/cuccaro.prog`) | 5 own | 4 | `modmult_inplace_candidate_state_eq` (`…/InverseAndInPlace.lean:87`) |

**Read `Adder/cuccaro.prog` first.** It is the base of the other two, it carries the layout
convention every file here uses, and its `ccAdder` block is already proved on the corpus rail
(`CorpusShor.lean adder_correct`, over `50_Shor.prog`'s identical `adder`).

---

## The honest coverage number

`FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv` partitions all **237** circuit-valued defs in
this tree. **178** are `PORT` — they owe a gadget and a spec. Roughly **33** are covered here.

| subfolder | PORT | covered | file |
|---|---:|---:|---|
| `Windowed/` | 46 | 0 | — ⚠ **31 of 48 take the `Adder` record**; monomorphise-or-refuse (PLAN §1). Last, not first. |
| `ModularAdder/` | 28 | 0 | — the next file to write |
| `RippleCarryAdder/` | 20 | ~14 | via `Adder/gidney.prog` (the *faithful* family) |
| `ModMult/` | 15 | ~5 | `ModMult/modmult.prog` |
| `PowerProductLookup/` | 12 | 0 | — needs `SExpr.idx` (hole H5) |
| `Cuccaro/` | 11 | ~14 | via `Adder/cuccaro.prog` (also covers 14 `ALREADY-CARRIED`) |
| `UnaryLookup/` | 11 | 0 | — needs `SExpr.idx` (hole H5) |
| `MeasuredAdder/` | 8 | 0 | — needs the measurement rule (hole H3) |
| `MeasuredSqrtUnlookup/` | 6 | 0 | — measurement + phase |
| `BabbushQROM/` | 5 | 0 | — phase (hole H4) ⚠ and a satisfiability audit first |
| `ObliviousRunwayAdder/` | 5 | 0 | — ⚠ its headlines are deviation **BOUNDS**; `specTriple` cannot express one (PLAN §3) |
| `Adder/` | 3 | 0 | transport wrappers — need the placement rule (hole H2) |
| `ModExp/`, `Phaseup/`, `ControlledModAdd/`, misc | 7 | 0 | — |

**16 defs get no state spec at all, ever** (`RESOURCE-ONLY` in the ledger): 6 in
`RippleCarryAdderCostSkeleton.lean`, whose own header says *"deliberately-WRONG … Do NOT build on
anything in this file"*, and 4 count-only chains in `ModExpResource.lean`, plus 6 named skeletons.
A state spec over one of those would be **false**, not merely unproved. They are deliberately
absent from `Adder/gidney.prog`.

---

## Two things found while writing these, recorded so they are not rediscovered

**1. The descending loop's lower bound must be the literal `0`.** `Parser.lean:1198` matches
`d.endsWith ">= 0"` and has no other descending arm, so `for n > i ≥ 1:` is a **parse error**
although `00_GRAMMAR.md` §9.2 reads as though any `lo` were allowed. The repo rule is to fix the
spec, never to add syntax, and the fix costs one token — run `j` from `n-2` down to `0` and index
the callee at `j + 1`. `Adder/gidney.prog`'s `gidPropRevPatched` does exactly that.

**2. `assumes none` / `ensures none` are not accepted**, although §7 lists `none` as a value of
both lines: the reader demands a doubly-braced assertion. So a gadget whose contract genuinely
belongs to its parent gets **no `spec` block at all** — which is legal, and is the honest form.
`Adder/gidney.prog`'s four cascades are that case: a cascade's contract is the carry **chain
invariant**, a statement about the whole adder and not about a prefix of it. Writing
`ensures none` for them would have claimed an empty footprint (§8.9) and been false.

---

## What a reviewer should check

* **The layout comment at the top of each file is the contract.** Cuccaro is stride-2 with the
  target on the odd band; Gidney is stride-3. Reading one for the other is the first thing that
  goes wrong, and it is why both are written out.
* **`resource` lines are derived, not measured.** Only `toffoli:`/`t:` are corroborated by a
  shipped Lean theorem. The `clifford:`/`ops:` derivations are written beside each block so they
  can be checked rather than trusted. ⚠ `50_Shor.prog`'s own resource line is **refuted** upstream
  — treat every count here as a claim under review.
* **`ensures` must constrain every wire the body touches** (§8.9). The carry band in
  `gidAdder`'s `ensures` is not decoration: it is the fourth conjunct of `gidney_adder_correct_full`
  and the whole reason the *patched* family exists.
