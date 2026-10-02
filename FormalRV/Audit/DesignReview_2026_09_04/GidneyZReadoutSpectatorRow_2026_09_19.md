# Stronger coherent Z-readout contract


## Exact spectator Z-readout support checked, 2026-09-19

Four development modules pass 25 clean, seven dependency and one callee-use
checks. The actual lowered Z-readout retains a finite family's arbitrary
spectator amplitudes whenever its measured word is fixed. The exact output
places that word in the fresh records and resets the measured wires.

The QParamSpec writer uses the maintained full-register writer, followed by
the record and strided data writers. Its vector and density interpretations
are proved using the existing semantics. The universal Hoare row derives from
that channel; the complete semantic adapter consumes the row and preserves
the original probability-one outcome on the same physical run. It never
normalizes a branch or infers coherence from a diagonal basis proof.

Evidence: tmp/mz-spectator-row-checked/validation.json. The 858 copied import
artifacts and the installed normal aggregate's 1540 sources plus three build
metadata files were rehashed. During the separate swap source build, the
development check uses the immutable validated source archive matching those
artifacts; it is not certification of that concurrent source migration.

This is prospective stronger-row support. The actual mzDescending .prog row
has not changed, and no additional authored row is closed by these modules.
Its current authored fixed-word claim is already among the eight individually
certified leaves. The stronger source migration must preserve every existing
consumer by deriving their cell rows from the stronger row, bind its exact
parsed shapes, run the maintained source-aware build and a fresh full census.

The earlier failures are preserved. They concerned missing namespace imports,
a local list-membership simplification and Boolean simplification, not a
paper error or a failed circuit law. All final development checks are clean.


## Intended source assertion

Retain the present requires and probability-one outcome. Add the amplitude
binder and full spectator writer to the actual mzDescending spec:

```text
∀ x < 2^W . ∀α .
  assumes {{ Σ z < 2^dim . α(z) *
    ((|z⟩_q[0, dim) ⊗ |0⟩_q[cb, cb + W))
      ⊗ |x⟩_q[base, base + stride*W : stride)) }}
  ensures {{ Σ z < 2^dim . α(z) *
    ((|z⟩_q[0, dim) ⊗ |x⟩_q[cb, cb + W))
      ⊗ |0⟩_q[base, base + stride*W : stride)) }}
  outcomes Pr[ c[cb, cb + W) = x ] = 1
```

This is a pending contract strengthening, not a source edit or a claimed paper
bug. Bind the assertion context at the actual literal call's record origin.
HoareMzSpectatorRow.semantic_of_row is still parameterized by the source-block
shape equalities. Those equalities must come from the edited parsed source.
The outer parent must then consume that row at its actual final helper readout.
