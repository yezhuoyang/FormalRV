# The format of a gadget specification

Every gadget whose specification is stated in Lean carries the same five obligations in the same order: `W`,
`S`, `A`, `R`, `N`. The fixed form makes a missing obligation visible as a missing line. This document defines
the five obligations, the written form and the rules. [SPECS.md](SPECS.md) contains the specifications of the
standard gadgets in this form, [SPECS_SHOR.md](SPECS_SHOR.md) those of Shor's algorithm.

The priority order is W → S → A → R → N. The Lean record with these fields is `GadgetSpec` in
[Norm.lean](../QParamSpec/Norm.lean).

## 1. `W`: well-formedness

The conditions under which the gadget is the gadget it claims to be: distinct wires, a control outside the
support of its body, index bounds, a register that fits in `dim`, the arity of a call, capture-free names.

`W` comes first because the other obligations mean nothing without it. `CX q q` parses, elaborates and lowers,
but it is a different operator from a CNOT and is not reversible. The syntax of `Circ` cannot state these
conditions, so they are explicit hypotheses of the theorems.

## 2. `S`: action on the state

What the gadget does to the state, for all parameters, stated on the canonical path of
[CANONICAL.md](CANONICAL.md). A fact that mentions no circuit, for example a statement of number theory about
the measured value, is not an `S`: to put it there is a category error. It is a corollary beside the
specification.

## 3. `A`: clean ancillas

Every borrowed work qubit is returned to its initial value, usually `|0⟩`.

`A` is a category of its own and is never folded into `S`, because no proof about values detects its failure.
A gadget can compute the right value and leave its workspace entangled with the input. Every statement about
the value still holds, and the interference that the caller needs is destroyed. A gadget that borrows nothing
says `none borrowed`. Omission is not the same as none.

## 4. `R`: resources

The format is `count | depth | space`: gates by type, circuit depth, and qubits with their reuse. The resource
proof shares only elaboration with the correctness proof and can be done independently.

A depth is a claim of parallelism: where depth is below the gate count, the wire-disjointness is part of the
obligation. Where gates share a wire, the specification states the serial depth and names that wire.

## 5. `N`: non-vacuity

Two witnesses: a state that the gadget moves, and a named configuration where the spec is false. A
specification that is false nowhere has no content. The false configuration lies outside `W`, or the claim is
one that a wrong circuit would break.

## 6. The written form

```
### <gadget>: <one-line purpose>

**W.**  <preconditions as explicit hypotheses, or "none">
**S.**  <action on the state, for all parameters>
**A.**  <what is returned clean, or "none borrowed">
**R.**  count: <by gate type> | depth: <with the disjointness argument> | space: <qubits, reuse>
**N.**  moves: <a state it changes> | false at: <a named configuration>
**Paper.** <file:line and a short quotation, or "internal">
```

Every line is present. `none` is a legitimate value; a missing line is a defect. Example, for the gadget
`hLayer` of [Ex1_ParallelH.lean](Ex1_ParallelH.lean):

```
### hLayer base n: a layer of Hadamard gates

**W.**  base + n ≤ dim.
**S.**  |0…0⟩ on [base, base+n) goes to 2^(-n/2) · Σ_{x < 2^n} |x⟩, for all n and base.
**A.**  none borrowed.
**R.**  count: n H, no other gate | depth: 1, the wires base+i are pairwise disjoint | space: n qubits, no reuse
**N.**  moves: |0…0⟩, to a state with support 2^n | false at: n = 0, where the gadget is `skip`
```

A specification can also be written in the program file, as the `requires`, `ensures`, `assumes`, `resource`,
`depth` and `outcomes` lines of [GRAMMAR.md](../QParamSpec/QParam/GRAMMAR.md). The two forms correspond:

| Obligation | Field of `GadgetSpec` | Lines of a program file | Meaning in Lean |
|---|---|---|---|
| `W` | `W` | `requires` | `SpecBlock.pre` |
| `S`, `A` | `S`, `S_holds`, `A`, `A_holds` | `assumes`, `ensures` | `specTriple` |
| `R` count | `R_count`, `R_holds` | `resource` | `specCostOK` |
| `R` depth | `R_depth`, `R_depth_holds` | `depth`, `toffdepth` | `specLayeringOK` |
| `N` | `N_moves`, `N_false_at`, `N_refuted` | `outcomes` for a measured gadget | `specOutcomes` |

## 7. Rules and names

Rule 1. **Parametric.** Each obligation quantifies over all parameters that satisfy `W`. A `#guard` at one
size is a check of the statement, not a specification and not a proof.

Rule 2. **No reference circuit.** Where a post-condition needs a reference it is the paper's circuit-free
object: a number, a function, a state. A second circuit as the reference would leave open which of the two is
specified.

Rule 3. **No syntactic and no pointwise specification.** A statement about the shape of the compiled term is
false for a gadget with loops. A statement verified at a list of sizes is not a proof for all sizes.

Rule 4. **One gadget, one specification, one place.** Other files cite it. They do not restate it.

Rule 5. **`W` before `S`.** If `S` holds only under a condition that `W` does not list, the specification is
wrong.

Rule 6. **One document per subject.** If two documents disagree, the specification file of that subject
decides.

Rule 7. **Names.** The obligations of a gadget are named `<gadget>_W`, `<gadget>_S`, `<gadget>_A`,
`<gadget>_R_count`, `<gadget>_R_depth` and `<gadget>_N`.

Rule 8. **Weakening is a change of the specification, not a detail of a proof.** An obligation that cannot be
proved as written is changed in the specification, with the reason. A weaker theorem does not take its name. A
stronger statement is allowed.

The order of proof follows the priority: `W`, then `S`, then `A`. `R` can be proved in parallel. The two
witnesses of `N` are written together with the obligation they test, not after its proof.

## What Lean checks

A term of type `GadgetSpec` contains proofs of `S_holds`, `A_holds`, `R_holds`, `R_depth_holds`,
`N_moves_holds` and `N_refuted`, so a specification with an unproved field cannot be built.
`GadgetSpec.S_on_the_circuit` gives the action of the lowered circuit from the record, and
`GadgetSpec.R_holds_at_every_env` the count at every environment.

## Limits

- `GadgetSpec` has no field for space. The space part of `R` is a separate theorem or prose.
- Lean cannot check that `S` is the statement the paper needs, that `W` is complete, or that the two witnesses
  of `N` are good ones. These are read by a person.
- The field `loopsLive` excludes a specification whose loops never run. On an elaborated term it holds
  trivially, because elaboration unrolls every loop ([SPECS.md](SPECS.md), note D3).
