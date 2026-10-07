# Measured addition: clear carries with measurement

The measured adder replaces reversible carry uncomputation with a measurement-and-correction channel. Value correctness and phase correctness need separate attention.

## A small example

Measuring a computed carry can introduce a branch-dependent phase on the surviving data. A classical correction must cancel that phase before the branch can be discarded; resetting the carry bit alone is insufficient.

At the reverse-sweep sites the carry represents a negated-input AND. The physical justification uses that precise relation; the ordinary AND-uncompute rule cannot be substituted blindly.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [MeasuredAdderCorrectness.lean](MeasuredAdderCorrectness.lean)
- [MeasuredAdderDef.lean](MeasuredAdderDef.lean)
- [MeasuredAdderNoCarry.lean](MeasuredAdderNoCarry.lean)
- [MeasuredAdderResource.lean](MeasuredAdderResource.lean)

Related guides: [diagrams](diagrams/README.md).

## Circuit diagram

```mermaid
flowchart LR
  A["Forward carry computation"] --> B["Final CNOT sum stage"]
  B --> C["Reverse: measure carries + phase correction"]
  C --> D["Sum output; clean carry workspace"]
```

The picture shows the channel structure. A reversible reverse sweep uses
Toffoli gates instead and has a different resource count.
