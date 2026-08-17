# THE SPEC NORM — how every specification in this project is written

**Purpose: reduce hallucination and conflict.** Not a new assertion language — a fixed FORMAT and a fixed
PRIORITY, so that two people (or two agents) writing a spec for the same gadget produce the same five
obligations in the same order, and a missing obligation is *visible as a missing line* rather than
silently absent.

⚠ **The rule that motivates all of this:** the reason this project accumulated sixteen semantics and five
overlapping spec systems is that each author wrote down the obligations *they* cared about. A fixed
format makes omission conspicuous.

---

## THE FIVE CATEGORIES, IN PRIORITY ORDER

### 1. `W` — WELL-FORMEDNESS (preconditions) — **highest priority**
The side conditions without which the gadget is not the gadget it claims to be.
Wire distinctness, control ∉ support of its body, index bounds, band fits `dim`, arity, capture-freedom.

**Why first:** these are *preconditions of the semantic claim being meaningful at all*. `CX q q`
type-checks, elaborates, lowers, and is **not reversible** — a semantic claim about "the CNOT" there is a
claim about a different operator. **The language cannot state these**, so they must appear as explicit
hypotheses or they are simply absent.

### 2. `S` — SEMANTIC ACTION
What the gadget does to the state. The point of the gadget.
Stated on the canonical path (`elab → lower → target`), ∀-parametric.

### 3. `A` — ANCILLA CLEANLINESS — **mandatory, never folded into `S`**
Every borrowed workspace qubit is returned to `|0⟩`.

**Why its own category:** **no value proof detects its failure.** A gadget can compute the right answer
and leave garbage entangled with the input; every `S` check passes and the interference the caller
depends on is destroyed. This is the obligation the repo's own backbone records as "the one most often
skipped". If a gadget borrows nothing, write **`A: none borrowed`** — explicitly. Omission is not the
same as none.

### 4. `R` — RESOURCE — **independent path, may be proved in parallel**
`count` (gates by type), `depth` (with the parallelism argument), `space` (qubits, and whether any are
reused).

**Why separate:** the resource path and the correctness path are independent below `elab`; they share
only elaboration. A resource claim never touches the state semantics. ⚠ **`depth` is a parallelism
claim**: where depth is below the gate count, the wire-disjointness is part of the obligation.

### 5. `N` — NON-VACUITY — **guards all of the above**
A state the gadget **moves**, and a named configuration where the spec is **FALSE**.

**Why mandatory:** a spec with no falsifying configuration is content-free, and this repo has adjudicated
twenty such obligations as refuted or vacuous. If you cannot name a config where it fails, you have not
written a spec.

---

## THE FORMAT — every spec looks like this

```
### <GadgetName> — <one-line purpose, in the paper's language>

**W.**  <preconditions, as explicit hypotheses; "none" if genuinely none>
**S.**  <state action, ∀-parametric>
**A.**  <what must be clean; or "none borrowed">
**R.**  count: <by gate type> | depth: <with the disjointness argument> | space: <qubits, reuse>
**N.**  moves: <a state it changes> | false at: <a named configuration>
**Paper.** <file:line + short quote, if paper-mandated; "internal" otherwise>
```

Every line is present, always. `none` is a legitimate value; a **missing line is a defect**.

---

## RULES

1. **∀-parametric.** Every obligation quantifies over the parameters (∀ n, ∀ base, ∀ env satisfying `W`).
   A spec at a fixed size is a test, not a spec.
2. **No spec names a reference CIRCUIT.** Where a post-condition needs a reference it is the paper's
   circuit-free object. Naming another circuit re-opens "which implementation are we proving?".
3. **No syntactic specs.** A spec demanding a particular compiled term shape is false for every
   loop-shaped gadget.
4. **One gadget, one spec, one place.** A spec may not be restated elsewhere — restatement is how five
   overlapping spec systems happened. Cite it; do not copy it.
5. **`W` before `S`.** If a spec's `S` is true only under conditions not listed in `W`, the spec is wrong,
   not the proof.
6. **Conflict resolution.** If two documents disagree, the spec file for that concern wins. There is
   exactly one spec file per concern.
7. **Naming.** `<gadget>_W`, `<gadget>_S`, `<gadget>_A`, `<gadget>_R_count`, `<gadget>_R_depth`,
   `<gadget>_N`. No ad-hoc abbreviations, no private per-author vocabulary.
8. **Weakening is a spec change, not a proof detail.** If the spec turns out unprovable as written, STOP
   and change the spec deliberately, recording why. Silently proving something weaker is the failure this
   norm exists to prevent.

---

## PRIORITY IN PRACTICE — the order to prove in

`W` → `S` → `A`, with `R` in parallel, and `N` written alongside each.

- `W` is cheap and everything else is about the wrong object without it.
- `S` is the deliverable.
- `A` is mandatory but comes after `S` because it is usually the harder induction — and it must never be
  dropped for being hard, since its failure is invisible.
- `R` is an independent path; it does not wait on `S`.
- `N` is written *with* each obligation, not retrofitted. A witness invented after the fact tends to
  witness the proof rather than the claim.

## WHAT A COMPLETE SPEC LOOKS LIKE — worked example

```
### hLayer base n — a layer of Hadamards, one per exponent wire

**W.**  the band fits: base + n ≤ dim.  (Unstatable inside `Circ`; carried as a hypothesis.)
**S.**  from |0…0⟩ on [base, base+n): output = 2^(-n/2) · Σ_{x ∈ {0,1}^n} |x⟩.   ∀ n, ∀ base.
**A.**  none borrowed.
**R.**  count: exactly n Hadamard, 0 others | depth: 1, because the wires base+i are pairwise
        disjoint | space: n qubits, no reuse.
**N.**  moves: |0…0⟩ ↦ a state with support 2^n (not the identity) | false at: n = 0, where the
        claim degenerates to |⟩ and the gadget elaborates to `skip`.
**Paper.** main.tex:485 — "The two exponent registers are initialized to uniform superpositions".
```
