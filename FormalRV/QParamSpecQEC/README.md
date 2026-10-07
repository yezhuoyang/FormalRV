# QParamSpecQEC: check the declared structural census

This layer recomputes QEC syntax counts and compares them with the declared resource columns. It does not schedule physical operations.

## A small example

A `mergeBatch` measuring three products contributes **one seam** to `merges` and **three products** to `ppms`. Those columns answer different questions; neither is a physical runtime or peak-memory bound.

An empty declaration can satisfy equality of all supplied fields vacuously; the presence check is therefore separate. Use [system certificates](../QParamSpecSys/README.md) for physical admission.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Spec.lean](Spec.lean)
- [Pins.lean](Pins.lean)
