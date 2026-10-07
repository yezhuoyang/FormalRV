# QParamSys: read the physical schedule

This folder parses `.sysprog` into the system syntax and connects file bytes to Lean terms. Parsing, round trips and resource admission answer different questions.

## A small example

`@1000 ns H ancilla[0]` names a start time and a concrete virtual identity. The machine supplies the duration; the resource checker must still establish that the identity is allocated and ready at 1000 ns.

See the [VM syscall guide](../../ftq_vm/README.md) for executable examples and [system specifications](../QParamSpecSys/README.md) for certificates.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Parser.lean](Parser.lean)
- [FromSys.lean](FromSys.lean)
- [RoundTrip.lean](RoundTrip.lean)
- [ChunkedRoundTrip.lean](ChunkedRoundTrip.lean)
- [TableMaxRoundTrip.lean](TableMaxRoundTrip.lean)
