# Proving a `.prog` spec: the Textbook Shor walkthrough

**What this teaches.** How an obligation written in `Shor.prog` becomes a Lean theorem *about
that file* — not about a Lean paraphrase of it. The worked example is the `outcomes` column,
`Pr[ rFound(c[0,m), m, r, a, N) ] ≥ 4/(π²·K(N))` (K(N) the largest k with k! ≤ N; until 2026-10-13 the textbook `(4·exp(-2))/(π²·(ilog2 N)⁴)`), because it exercises every part
of the rail: the parser, the `define` evaluator, the lowering, the density semantics, and the
analytic core.

**Who it is for.** Someone adding a new `.prog` artifact, or closing a column on an existing one.

---

## 0. The one rule everything else follows from

> The obligation must **be** the parse.

Every theorem states its subject as something read out of the file — `shShorReq.outcomes`,
`shDefs.find? "cfDen"`, `GadgetEnv.find shGadgets "measurePhase"` — and pins it with `rfl`.
Nothing is retyped into Lean and proved *about the retyping*.

This is not style. A restatement is a **different proposition that happens to read the same**, and
the tree has been bitten by exactly that: `SProp'.holds` compares at **ℤ** with exact subtraction,
so a ℕ paraphrase of a `requires` conjunct is not the conjunct. `RequiresDecode.lean`'s header
records the incident.

### The test that catches a violation

Delete the `.prog` hypothesis from your theorem and try to prove the conclusion anyway.
If you can, the theorem was never about the artifact.

---

## 1. Pin the parse before proving anything

```lean
theorem sh_cfDen_lookup : shDefs.find? (fun p => p.1 == "cfDen") = some ("cfDen",
    { params := ["k","o","d","qp","qc"], second := [],
      body := SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "qc") … }) := rfl
```

Five of these landed before a single value lemma. They are **drift detectors**: edit the `.prog`
and they go red, rather than the proof silently continuing to be about the old text.

**Write the pins first.** If a pin is not `rfl`, your reading of the parse is wrong and every
downstream proof would have been built on it.

### ⚠ Not everything pins by `rfl`

`shShorReq.outcomes = Outcomes.prPred shPred CmpOp.ge shBound` **is** `rfl`.
`shPred.cBands = [(.lit 0, .var "m")]` **is not** — `cBands` recurses through `.app`'s argument
*list*, and that fold does not reduce at a symbolic `SProp'`. Take the width as a hypothesis and
discharge it at the call site where the `evalF` readings exist.

---

## 2. Value lemmas: parse on the left, *shipped* definition on the right

The `outcomes` predicate calls five recursive `define`s. Each gets one lemma:

```lean
theorem sh_cfDen_value :
    ∀ (k F o d qp qc pp pc : Nat) (c : Ctx) (Ke Oe De QPe QCe : SExpr), …
      SExpr.evalF shDefs (F + (k + 1)) c (SExpr.app "cfDen" [Ke, Oe, De, QPe, QCe])
        = (((cf_aux k o d pp pc qp qc).2 : Nat) : ℂ)
```

**Left**: `evalF` on the parsed body, at the pinned lookup.
**Right**: SQIR's own `cf_aux`. **Nothing of ours in between.**

### The mistake to avoid

The obvious route is to transcribe the `.prog`'s `cfDen` as a Lean `cfDenN`, prove
`cfDenN = cf_aux.2`, and separately link `evalF ⟦cfDen⟧` to `cfDenN`. Do **not**. The first half is
then a theorem relating two things *you* wrote, and if the second half is left unproved you have a
green file that says nothing about the artifact. Target the shipped definition directly.

### Fuel

`evalF` is fuel-indexed. State the lemma at `F + k + c` where `k` is the recursion depth, and
apply the induction hypothesis **at `F`**, not at the local `G = F + k`:

```lean
exact ih F d (o % d) qc ((o / d) * qc + qp) pc ((o / d) * pc + pp) c' _ _ _ _ _ …
```

`ih` concludes at `?F + (K+1)`; the goal sits at `G = F + (K+1)`. Passing `G` asks for one fuel
more than exists.

**Budget the constant honestly.** `sh_ofIter_value` needs `F + k + 4`: one for its own unfold, `k`
for the recursion, and the rest for a `cfStep` at depth `k-1` *nested inside `modexpF`'s
argument* — `modexpF` spends a fuel of its own before its arguments evaluate.

**A term appearing twice at different fuels needs two instances.** The `cfStep` in the `then`
branch sits at fuel `G`; the identical expression inside `modexp`'s argument sits at `G-1`.

### Eliminators live on the rail

`valN_add`, `valN_mul`, `valN_mod`, `valN_pow`, … are in `QParamSpec/Corpus/Rail.lean`.
`Shor.prog` needed two that did not exist:

* `valN_fdiv` — `cfDen` is the corpus's **first** `define` to use `//`
* `valN_iteCmp_ne` — `.iteCmp CmpOp.ne` appeared in no Lean file at all

Both went to **Rail**, not the lane. Check Rail before writing one; add to Rail, never to a lane.

---

## 3. Generalise, then instantiate — never copy

`Shor_correct_var_relaxed` concluded about `probability_of_success`, which is hard-wired to
`prob_partial_meas … (Shor_final_state …)`. Its ~90-line body touched that concrete object in
**four** places; everything else (the `s_closest` subset/injectivity step, the coprimality count,
the Euler bound) was already object-independent.

So it was restated once over an abstract per-outcome probability:

```lean
theorem shor_bound_of_peak (a r N m n : Nat) (P : Nat → ℝ)
    (h_basic_r : BasicSettingRelaxed a r N m n)
    (hP_nonneg : ∀ x, 0 ≤ P x)
    (hP_peak : ∀ i, i < r → P (s_closest m i r) ≥ 4 / (Real.pi ^ 2 * (r : ℝ))) :
    (∑ x ∈ Finset.range (2^m), r_found x m r a N * P x) ≥ κ / (Nat.log2 N : ℝ)^4
```

and the original became a **one-line instance**. A second lane computing its own per-outcome
probability now instantiates this rather than re-deriving the totient argument.

**Do this whenever a proof mentions a concrete object in only a few places.** Count the mentions
first — it is usually fewer than it looks.

---

## 4. Density-semantics traps

### The indicator is on the basis *index*

```lean
trace (outerOf dim f g) = if funbool_to_nat dim f = funbool_to_nat dim g then 1 else 0
```

**Not** `if f = g`. Two label functions agreeing on `[0, dim)` and differing past it denote the
same vector, so `f = g` is strictly stronger than the truth and the `≠` branch is unprovable.

### Do not assume label families are injective

Shor's labels `(x,y) ↦ mcpState m bits (revN m y) (modexpAcc m N aa m x)` **collide** for any two
control words in one `modexpAcc` fibre. **That collision is the entanglement**, not a defect. The
off-diagonal terms with equal index are precisely the interference the bound lives on; an
injective read-off deletes them and computes the wrong number.

### Born reads of superpositions

`bandProj_mul_f_to_vec` is per-basis-state. The coherent-sum companion
(`bandReadsProb_of_sum_outer`) had to be written; it expands `|ψ⟩⟨ψ|` into a double sum of
`outerOf`s, kills terms whose **left** label misses the band, and kills terms whose two labels
carry different indices.

---

## 5. Mechanical hazards that cost real time

| symptom | cause | fix |
|---|---|---|
| motive is not type correct | rewriting inside an `if` **condition** — the `Decidable` instance depends on it | prove the conditions equivalent, then `if_congr` |
| instance metavariable stuck | applying `Finset.sum_eq_zero` before the RHS `ite` collapsed | `rw [if_neg h]` first |
| `ih` reported *unused*, goal unclosed | `simp` rewrote `↑(x*y)` to `↑x * ↑y`, past the hypothesis | `simp only [...]` with a restricted set |
| `← Finset.mul_sum` will not fire | the pulled factor depends on the summation index | pull out term-by-term |
| unknown identifier, whole `open` dead | one bad name in an `open` list kills the line | verify every name's namespace first |
| build fails in a file you never touched | another session rebuilding the same tree | check *which* file failed before debugging your own |

**A `.prog` edit does not invalidate the `.olean`, and `touch` does not either** — lake hashes
content. Delete the `.olean` to force a genuine re-parse. A build that "passes" after `touch` may
have re-checked nothing.

**An LSP timeout is not a pass.** Treating one as a pass shipped a broken lemma in this lane.

---

## 6. The canonical path

```
   Shor.prog
        │  parse pins (rfl)                     — §1
        ▼
   parsed SExpr / SProp' / Writer
        │  value lemmas (evalF_app_any + valN_*) — §2
        ▼
   SQIR definitions (cf_aux, OF_post, r_found)
        │
   c_eval C ⟦assumes⟧
        │  lowering pins + composition
        ▼
   post-IQFT state ──▶ marginal ──▶ per-outcome probability P
        │                                        — §3, §4
        ▼
   shor_bound_of_peak at P  ──▶  specOutcomesOf
```

Each arrow is a separate obligation, and each can be attacked independently. The value of the
split is that a failure localises: a red pin means the file changed, a red value lemma means the
`define` was misread, a red composition means the circuit does not do what the state claims.

---

## 7. Checklist for a new column

1. Pin the block field by `rfl` (`sh_outcomes_pin`-style). If it is not `rfl`, stop.
2. Pin every `define` the column calls (`sh_*_lookup`). All `rfl`.
3. Write value lemmas from the parse **straight to shipped definitions**. No transcription.
4. Grep Rail for the eliminators you need; add missing ones **to Rail**.
5. Decode the predicate to the shipped one (`rFound_is_r_found`-style).
6. Compute the semantic side; state Born read-offs over **fibres**, never assuming injectivity.
7. Look for an existing assembly to instantiate before writing one.
8. Build the module you touched — not the aggregator.

---

## 8. What was open here, how it closed, and why the record matters

Until 2026-09-03 `vanillaShor_outcomes_closed` proved `specOutcomesOf shShorReq` **given three
hypotheses** (`hbound`, `hw`, `hterm`): the per-term probability equation at the program's own
lowering was never written. It was recorded as an explicit hypothesis rather than hidden, because
a tutorial that ends "and then it was closed" teaches the wrong habit. **Name what is assumed.**

It is closed now — but not on that route. `ChainOutcomes.vanillaShor_outcomes_via_chain_at_blockCtx`
discharges all three (`shBound_re`, `shPred_width`, `shor_hterm_via_chain`) **and** has the chained
`modMulMCP` row underneath instead of the arithmetic-layer equation. The legacy theorem is left in
place, un-cited, so that [ChainGate.lean](ChainGate.lean) can assert it is not used. The method is
in [CHAIN_METHOD.md](CHAIN_METHOD.md).

Two live illustrations of why, both found in this repo:

* A `#verify_clean`-gated Gidney-2025 headline was **axiom-clean and vacuous** — four of its
  hypotheses were jointly unsatisfiable. The gate checks axioms; it cannot see vacuity.
* A parse error in a new file produced `'…' does not depend on any axioms` — which reads like the
  strongest possible result and means the declaration is a stub.

**Green is not a proof. Read what was actually checked.**
