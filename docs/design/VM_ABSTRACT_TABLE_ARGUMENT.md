# Design: walk a callee once when an argument is a table read at the caller's loop index

Status: design and scratch prototype, for the owner's decision. Nothing is installed.
Labels: **REPO** = in the tree today (`ftq_vm/ocaml/resource_vm.ml` at 44bedf9f, line numbers of that
file). **PROPOSAL** = this design. **MEASURED** = run in this folder on 2026-10-05/06; **NOT MEASURED** says so.

## 1. Recommendation

Adopt rule E below, as an option that is off by default. It is narrower than the rule that was
proposed to me, and I recommend the narrow form.

- **PROPOSAL.** A call argument that reads a table at an index varying over the caller's region is
  bound to an interval symbol. The callee is walked once. The call is kept only if the table value
  reaches nothing but **0/1 guards** (a loop whose trip count the VM can bound to [0, 1] by interval
  arithmetic). Any other use declines, and the walk proceeds exactly as today.
- **Why narrow.** The symbol stands for a different value on each trip of the loop that owns the
  index. Above the call, the VM's cross-trip checks treat a symbol as one value. So the symbol must not
  survive in the callee's summary (section 3). 0/1 guards leave nothing behind; addresses, record
  cells, times, spans and larger trip counts do.
- **It costs nothing in Gidney2025.** MEASURED: on the four calls of `gOnePrime` that take
  `Pm1[i]`/`Pmod[i]`, the single abstracted walk gives **every figure equal to the exact per-prime
  walk (ratio 1.0000 on all figures)**. The reason is REPO: the exact walk already charges these
  guards as taken (section 5).
- **It does not make the full listing finish.** The caller-frame cost remains (section 7).

## 2. The rule

### 2.1 What exists (REPO)

- 276–281: "Abstract classical call arguments". A value exact per trip but not affine in a loop index is
  bound to a symbol with interval bounds; "only interval reasoning may use it (0/1 guards become
  all-taken bounds); any exact use refuses". The symbol's name encodes its bounds.
- 3695–3707: the argument handler. It triggers only on a failure named "nonaffine loop-dependent
  operand" without a parameter. The interval is `range_eval_z` (915).
- 3786, 3792: the fallback. If the callee's walk raises `NONUNIFORM_LOOP`, `REGISTER_BOUNDS` or a
  split on the symbol, the line is marked and the loop that owns the operand partitions to single trips.
- 4099: a call with an abstracted argument is not walked parametrically.
- 413: a table read that is not linear over the region raises `Split_loop` with a bisection pivot.
  This is not the failure the handler above looks for, so a table argument is never abstracted; the
  loop is bisected to single trips. 169: a universally bounded table used as a value refuses.
- 3447: the `optional` rule. A loop whose upper bound is not a number but has interval [0, 1] is walked
  once and charged as taken. 3507: it must close its storage (`GUARD_RETURNS_STORAGE`).

### 2.2 What rule E adds (PROPOSAL; prototype `patches/E_after_ABCD.patch`)

1. **Trigger.** The argument's evaluation fails, and the failure came from a table read that could
   not give one affine value over the region (non-linear explicit table, or a universally bounded
   table). The prototype records this at the two refusal sites; a truncated subtraction or any other
   failure in the argument does not trigger the rule.
2. **Conditions on the argument.** Every table read in it has an index that is affine in plain loop
   symbols of the current region: no parameter, no residue-class symbol, no other interval symbol.
   `tablemax` and sums decline. The interval of the whole argument must be computable by
   `range_eval_z`; for an explicit table this checks every index of the region against the table's
   length, and takes the minimum and maximum of the entries reached.
3. **Walk.** The argument becomes a symbol with that interval. The callee is walked by the existing
   mechanism (exactly, with the symbol; its own callees may still be parametric in other formals).
4. **Keep or decline.** The call is kept only if
   - the walk and every check made at the call (span, contract, budgets) raised nothing, and
   - the callee's summary does not mention the symbol anywhere: ports (borrowed, returned, consumed,
     private, windows), record reads/writes/decodes, classical-memory imports/exports, obligations,
     exact span, case selector.
   Otherwise the call is **declined**: the failure the table read raised without the rule is raised
   again, the line is never tried again, and what the refused attempt taught the walk heuristics is
   forgotten. A request addressed to an enclosing loop or parametric walk passes through unchanged.
5. **Label.** Section 4.

### 2.3 Which uses are admitted, which decline

| Use of the formal in the callee | Result | Why |
|---|---|---|
| Bound of a 0/1 guard: `for g < m/2^k%2`, `for g < m%2`, `for g < 1 - (m - c)`, `for g < U[m]` with U in {0,1} | **admitted**, charged as taken | REPO 3447; interval arithmetic of `range_eval_z` is monotone-safe for `+ - * / % ^` and takes min/max of table entries |
| Arithmetic passed on to a callee (`2*2^n - m*2^(n-21)`) with a fixed sign over the interval | admitted if its uses downstream are admitted | the symbol stays one symbol; affine in it |
| Address or record cell (`data[m]`, `c[m]`) | **declines** | the site would carry the symbol out of the call |
| Start time, span, step, period | declines | REPO: a time must be a number or a loop-symbol polynomial; the symbol is neither. PROTOTYPE also checks the summary's span |
| Trip count that is not within [0, 1] | declines | no rule bounds it; see 8.2 for a possible extension |
| Truncated subtraction whose sign changes over the interval, outside a guard bound | declines | REPO 465–474 raises a split on the symbol; nothing owns it |
| Divisor, modulus, exponent, table index, outside a guard bound | declines | REPO 529–534 "nonaffine" |
| The gadget's contract mentions the formal | declines | REPO 2594: a contract field must be a number |

Division by zero is not a failure in this language (REPO 120–124: `x/0 = 0`, `x%0 = x`), so an
interval that contains 0 hides no refusal.

## 3. Soundness

Claim (PROPOSAL): with the rule on, (a) a program is admitted only if the walk without the rule
admits it, or would admit it for every table within the labelled ranges; (b) every figure is an
upper bound of the figure without the rule's abstraction for every such table.

Argument.

1. **Inside the callee the symbol is one value.** One call reads one table entry. The symbol has a
   box [lo, hi] that contains it. REPO 284–293 states the invariant the whole symbolic walk relies
   on: every rule that consults a symbol's bounds is sound for all values in them (loop bodies rely on
   the same property). So every check inside the callee holds for the actual value.
2. **The only effect of the value on the summary is through all-taken guards.** By the keep
   condition, no address, record cell, obligation or span depends on the symbol. What is left is
   numbers. A guard charged as taken reserves the body's time, qubits and services and counts its
   operations; the body that does not run uses none. REPO 3507 forbids a guard body to move storage.
   So runtime, peak, each service, volumes and counts are upper bounds.
3. **Above the call the symbol does not exist.** This is the point the proposed rule missed. If a
   site `data[m + k]` left the call, the loop's cross-trip checks (REPO 1662, "w(k) meets r(k+j)")
   would shift it by the loop coefficient only, as if `m` were the same on every trip. It is not.
   The keep condition removes the case. *I did not find this guard on the existing nonaffine
   abstraction (REPO 3697–3707); I reasoned about that risk but did not demonstrate a wrong
   admission. Worth a separate look.*
4. **A decline is the walk without the rule.** The original failure is raised again. One caveat,
   MEASURED: a declined attempt can change the order in which a loop is partitioned, because another
   argument's request can now arrive first. The result is then a different sound bound from the
   existing rules, not always the same number as with the flag off (seen in 6 runs of an earlier 300-case
   draft of the synthetic test, in none of the final 680).
5. **Records.** A guard body that writes a record is charged as written. A later reader is then
   checked against a write that may not happen. This is the existing behaviour of every 0/1 guard
   and of the bounded-table rule; rule E adds no new case.

What the rule may do that is not wrong: refuse where the exact walk admits, when the refusal comes
after the call (a capacity bound at program end reached by the envelope). The label then tells the
user to rerun with the flag off. NOT MEASURED on a real case; it did not occur in 680 synthetic runs.

## 4. Label (PROPOSAL, implemented in the prototype)

A new JSON field, present only when the rule was used, next to `bounded_table_envelope` (REPO 4347):

```
"abstracted_table_arguments": [
  {"table":"Pm1","line":322156,"use":"call argument 0 (modulus of gLoop2)",
   "index_lower_inclusive":0,"index_upper_inclusive":21639,
   "value_lower_inclusive":1048582,"value_upper_inclusive":1351896,"calls_charged":21640}, ...],
"abstracted_table_arguments_interpretation":
  "every figure is an upper bound over all table values in the listed ranges, not the figure of the supplied table"
```

It rides on the summary's `envelope` list (REPO 2923, `charge`), so it survives summary reuse and is
multiplied by loop counts like the bounded-table reads.

## 5. Measurements

All runs: scratch VM = tree + A–D + E, measured-services mode, cold inputs.

### 5.1 Gidney2025, the four calls that take a table value (MEASURED)

Cut: the final3 listing with all gadgets, a relaxed machine, and `gTableCalls` = `gOnePrime`
restricted to `gLoop2(Pm1[i])`, `gLoop3(Pmod[i])`, `gUnloop3(Pmod[i])`, `gUnloop2(Pm1[i])`, called from
gPrimes' loop. `gLoop1` and `gLoop4` read no table value and are left out so that the walk completes
(`tools/mkcut3.py`). **This is not the full `gOnePrime`.**

| Run | Result | Figures vs exact | CPU |
|---|---|---|---|
| 4 primes, calls written out (exact reference) | validated | — | 67 s |
| 4 primes, loop, flag off | validated | all equal | 52 s |
| 4 primes, loop, flag on | validated, 4 arguments labelled | **all equal: ratio 1.0000 on runtime, peak qubits, every service, volumes, every operation count** | 39 s |
| 64 primes, loop, flag on | validated | runtime = 16 × the 4-prime figure | 39 s |
| 64 primes, loop, flag off | validated | all equal to flag on | **403 s** (66 walks of `gTableCalls`, about 5.7 s per prime) |
| 21,640 primes, loop, flag on | validated; value ranges 1048582..1351896 and 1048583..1351897 | runtime = 5410 × the 4-prime figure, peak equal | **39 s** |

With the flag on, `gTableCalls` is walked 3 times (two retries of fix A's kind) for 64 and for 21,640 primes.
With the flag off, 5.7 s per prime extrapolates to about 34 h for 21,640 primes of this reduced gadget
(extrapolated, not run); the real `gOnePrime` costs about half an hour per prime.

Why the ratio is exactly 1: the table value reaches only `prepConst` and `prepMaskedP`, as
`d/2^q%2` guards over Pauli-frame updates (listing lines 295343–295349). With `q` a loop symbol the
exact walk cannot evaluate the bit either, and REPO 3447 already charges the guard as taken. The
exact figures were already an envelope over all bit patterns. The sign of `2*2^n - m*2^(n-21)` and
`2^n - m*2^(n-21)` is fixed for every value in the range (all primes lie in (2^20, 2^21)).

### 5.2 Synthetic (MEASURED; `tools/synth_e.py`, log `out/synth_e.log`)

340 programs x 2 service modes = 680 comparisons, **0 violations**: no admission under the
abstraction that the exact reference refuses; no figure below exact; no exact use labelled; every label
covers the indices and values read. 200 runs used the rule. Ratios flag/exact over those: runtime
1.000, peak qubits 1.000, call count 1.000, **instruction count mean 1.88, max 4.0** (the reference
written out with numbers evaluates each guard; the loop form charges it as taken). Shapes: 7 guard forms (admitted), 5 exact uses that must
decline (address, time, record cell, count ≥ 2, contract mentioning the formal), 3 that are a guard
for some tables and a count for others. Half the cases reach the callee through a gadget that takes
the index as a formal (fix A's path); a fifth use a universally bounded table. The exact reference is
the same calls written out with the index a number.

### 5.3 Flag off (MEASURED)

The 591-program corpus is identical to the tree VM in default and measured-services modes
(`out/corpus_profile_E.jsonl`, `out/corpus_actual_E.jsonl`: 591/591 each).

Weak spot of the test: the `record` shape is refused by the exact reference too (its gadget
contract allows no classical traffic), so it shows only that a record use is not labelled, not that
a validated program stays equal.

## 6. Interactions

- **Fix A.** A first: inside `gOnePrime`'s parametric walk the index holds the parameter `i`, fix A
  names it, and `i` is kept at the caller's value, the loop symbol. E then fires on the retry, with
  the index range the caller's region. MEASURED on the cut (label index 0..21639). E never fires on
  an index that holds a parameter: the range would be the whole summary domain.
- **Deferred borrow-disjointness obligations (`B#`, `D:`, `E:`, `U:`) and `T:`.** They live in the
  summary's obligations. E requires that none mentions the symbol. Those that mention parameters are
  untouched and are checked at instantiation as today.
- **Record bands.** E requires that no record read, write or decode site mentions the symbol.
- **Contracts.** A contract field that mentions the abstracted formal makes the call decline
  (MEASURED in the synthetic shape `contract`). This is stricter than "check it over the whole
  range", and it is the safe default; the Gidney contracts mention no formal.
- **Summary reuse.** The symbol's name holds the call line, the argument position and a digest of the
  interval (as REPO 3704). A summary is never reused under another interval.
- **Fixes B, C, D.** Independent.

## 7. What the rule cannot fix

- **The caller-frame check.** MEASURED earlier: after `gLoop1`'s summary (about 99,000 port events) is
  absorbed, the frame that holds it is checked pairwise across symbolic shapes. The root frame of the
  gLoop1 cut was unfinished after about 800 CPU s; `gOnePrime`'s own frame after about 300 CPU s. With
  E this is paid once per frame instead of once per prime, but it is still paid at `gOnePrime`,
  `gPrimes`, `gApproxModexp` and the program. NOT MEASURED: whether the full `gOnePrime` walk
  completes; I estimate more than an hour for that frame chain.
- **`gLoop1`'s parametric walk**: about 1,300 CPU s, once.
- **The expected verdict.** Small cuts of the real listing end in `CAPACITY_NOT_ADMITTED` (peak
  qubits 1,081,145 > 1,000,000). E does not change that.
- **Tables whose value is an address or a count.** They decline. `Tanf`/`Tbar` reads are loop bounds
  inside gadgets, not call arguments; they are handled by the bounded-table trip rule, not by E.

## 8. Alternatives

### 8.1 (i) The compiler passes the value as a formal with a declared range; no VM rule

- For: the listing says what is universal; the VM needs no inference.
- Against: the VM still needs a way to walk a callee under a ranged formal, which is the mechanism E
  reuses, and the same keep condition. The range must come from the table, so the compiler would copy
  a fact the VM can read. It needs a `.sysprog` syntax change for one pattern.
- Verdict: not now. If the owner later wants ranges stated in the listing, E's label is the natural
  thing to check them against.

### 8.2 (ii) Value classes

- MEASURED on `execution.cold.inputs`: 21,640 primes, 21,640 distinct values of `Pm1` and of `Pmod`
  (`Pm1 = Pmod − 1` throughout). Every prime has its own bit pattern, so "one walk per distinct value"
  is one walk per prime.
- Grouping by what the figures could depend on if guards were counted exactly (the popcounts of the
  33 constants `m·2^(n−21)`, `2·2^n − m·2^(n−21)`, `2^n − m·2^(n−21)` for n = 21..31, and of p):
  114 classes. Grouping by (popcount(p−1), popcount(p)) alone: 17.
- But the VM's figures today do not depend on the bits at all (section 5.1): **one class**. Classes
  would only matter if the owner wanted the frame updates counted exactly, which the exact walk does
  not do either.
- A related extension (PROPOSAL, not prototyped): a trip count in [0, h] with h > 1 charged at h, as
  the bounded-table trip rule does (REPO `VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md`). Sound under the same
  storage condition; it would give ratios above 1 and needs its own gate.

### 8.3 (iii) Exact walks for a sample, plus the envelope

- The sample adds no soundness: the envelope already bounds every prime.
- It would show how loose the envelope is. Here it is not loose at all (ratio 1), so the sample buys
  nothing. Keep the 4-prime exact comparison of section 5.1 as a regression instead.

## 8.4 Addendum 2026-10-06 (after the owner's approval)

- **Declined calls are listed** (MEASURED on a small case): `"table_arguments_declined":[{"table","line",
  "callee","argument","reason","attempts"}]`, reason one of "summary depends on the table value",
  "sign depends on the table value", "refused under the abstraction: CODE". It is printed in the
  success JSON only; a run that ends in an error does not print it.
- **Flag off**: `ftq_vm` suite on working-tree file + A–D + E: 1,294 passed, 5,018 subtests (MEASURED).
- **Flag on, corpus**: 591/591 identical to the tree VM in both modes. No corpus program passes a
  table read as a call argument inside a loop, so the rule never fired there (0 labels, 0 declines):
  the corpus says nothing about the rule when it fires. The evidence for that is section 5.
- **Question 3 is answered**: the existing non-affine abstraction does admit wrongly. See
  `unsound/FINDING_nonaffine_argument.md`; guard F is `patches/*/F_after_E.patch`.
- Synthetic test on the final build: 340 programs x 2 modes, 0 violations (`out/synth_e_final.log`).

## 9. Gate I propose before any install (PROPOSAL)

1. Flag off: corpus identical in both modes (done on the prototype: 591/591 twice) and the `ftq_vm`
   suite (NOT RUN on the E build; it was 1,294 passed on A–D).
2. Flag on: the corpus run again, every difference explained by a label (NOT RUN).
3. `tools/synth_e.py` with a `record` shape that validates, and a shape with two table arguments.
4. The 4-prime and 64-prime cuts of section 5.1 as a standing exact-vs-envelope regression.
5. One full `gOnePrime` cut with the flag on, to its verdict (NOT RUN: the frame cost of section 7).

## 10. Open questions for the owner

1. Is an envelope over a **supplied** table acceptable in a reported figure when it equals the exact
   figure today (Gidney2025), given the label? Or should the flag be for feasibility runs only?
2. Should a declined call be reported in the JSON as well (line, reason), so that a run shows which
   table arguments were *not* abstracted?
3. The existing nonaffine abstraction has no "summary is free of the symbol" condition (section 3,
   point 3). Do you want that examined and, if confirmed, given the same guard? That changes
   behaviour with the flag off and needs its own corpus gate.
4. Contracts that mention the formal: decline (prototype), or evaluate them at the interval's ends?
5. The extension of 8.2 (counts in [0, h] charged at h): wanted, or out of scope?
