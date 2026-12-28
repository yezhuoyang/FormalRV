# Streamed decoding

[Documentation guide](../README.md) · [Machine reference](../../MachineSpectable.md) ·
[Passes from `.qec` to `.sysprog`](QEC_TO_SYS_PASSES.md)

A decoder can take in the syndrome of a block while the rounds that produce it still run. The reaction time
after the last round is then the latency of the last piece of work, and not the time to read and decode the
whole record. A listing that uses this must say how much data the decoder takes in and over what time, because
otherwise the reaction time would be a constant that does not depend on the work. The streamed form of
`decode_syndrome` states both, and the resource VM derives the duration and the number of decoders from them.

## The operation

From `ftq_vm/ocaml/test/cases/decoder_latency_model.cases`:

```text
@30000 ns c[0:99] -> decode_syndrome rounds=10 bits=100 streamed window_ns=30000 ns
```

| Field | Meaning |
|---|---|
| `rounds=R` | the rounds that wrote the syndrome |
| `bits=N` | the volume of the syndrome |
| `streamed window_ns=W` | the decoder takes the syndrome in during the `W` ns before this instruction |

Without `streamed` the instruction is a batch decode: it reads its input after the last round.

## How it is charged

Let `t` be the start of the instruction. The machine fields are those of
[MachineSpectable.md](../../MachineSpectable.md#decoder-latency-as-a-function-of-the-input).

**Duration.**

- With `decoder_latency_ns` alone, the decode lasts that time after `t`.
- With `decoder_latency_model`, a function `F` of the number of input bits, the stream is decoded in jobs of
  `w = min(decoder_window_rounds, R)` rounds. The decode lasts `F` of the last job, which has ⌈N·w/R⌉ bits.
- With `decoder_bandwidth`, the time that the decoders still need after the window to take in the bits is
  added.

**Decoders.** The decode holds `k` decoders from `t − W` until its end. `k` is the largest of 1, the number
that lets the jobs of the latency model keep pace with their arrival, ⌈F / (W·w/R)⌉, and the number that takes
in `N` bits during `W` at `decoder_bandwidth`. A shorter window needs more decoders.

**Classical transfer.** The decode charges none. The measurements already sent the bits.

**Refusals of the VM.**

| Code | Case |
|---|---|
| `DECODE_INPUT` | the window is not positive, or it is absent and the listing states no maintenance round from which `R` rounds can be taken instead |
| `DECODE_WINDOW` | the window may start before the frame of the gadget that holds the decode |

The second rule keeps the summary of a gadget valid: a call cannot reserve a decoder before its own start.

## The compiler

`qec_sys_staged --opt stream-decodes` emits the streamed form for each decode of a literal syndrome band over
a literal number of rounds (`compiler/lib/qec_to_sys/sysc_schedule.ml`).

| Option | Effect |
|---|---|
| `stream-decodes` | syndrome decodes are streamed |
| `stream-records` | with `stream-decodes`: also a band of records that several rounds write, such as the joint outcome of a merge |
| `cell-decode` | with `parallel-decode`: one decode for each block, or for each independent patch of a block |

The readout of a single round stays a batch decode.

**The window.** The compiler states `R` times the shortest span of a round among the helpers scheduled so far.
With `cell-decode` it knows the helper whose calls wrote the records and takes the span of that one. Two calls
of a helper on the same block act on the same qubits, so they run one after another, and the product is a
lower bound of the time that the rounds took. This matters for a program with several codes. A block whose
round takes longer than the shortest one of the program would otherwise state too short a window and hold more
decoders than it needs.

**The schedule.** The compiler computes duration and decoders with the same formulas as the VM
(`Sysc_machine.streamed_decode`). It reserves the decoders from the start of the window, and moves the decode
later if the machine has too few. With `derive-contracts` it also counts, for a window that opens before its
statement, what the earlier statements still hold (`Sysc_schedule.window_holds`), so that the contract of a
gadget states the number of decoders that the VM measures.

## Why a too short window is safe

The rounds last at least as long as the declared window. A decode with a window shorter than the rounds
describes decoders that start late: the earlier rounds wait in memory, and the decoders work through all `N`
bits in the time that is left. The charge is for that schedule, with more decoders over a shorter time, and
the machine can carry it out. A window longer than the rounds would claim that the decoders read bits before
they exist. The compiler's choice is a lower bound, under the condition stated under [Limits](#limits).

## How it is checked

- `compiler/test/decoder_latency.ml` compares the compiler's duration and number of decoders with
  hand-computed values.
- `compiler/test/cell_decode.ml` checks the window of each job, block by block.
- `compiler/test/stream_decode_input.ml` checks that the direct compiler `qec_sys` never prints `streamed`
  without a volume and a window. There the environment variable `FORMALRV_STREAM_DECODE=1` selects the form.
- `ftq_vm/ocaml/test/cases/decoder_latency_model.cases` holds the VM cases.

## Limits

- The VM checks that the window lies in the frame of its gadget. It does not check that the rounds that wrote
  the records ran inside the window. The lower bound of the compiler assumes that no loop of rounds starts its
  trips closer together than the span of one round. For two rounds on one block the trip check of the compiler
  reports such a loop.
- A decode over a symbolic number of rounds, or a decode that the compiler places before any round helper is
  scheduled, is a batch decode.
- The rate and the latency of the decoder are inputs of the machine. That a decoder reaches its accuracy while
  it works in windows is an assumption.
