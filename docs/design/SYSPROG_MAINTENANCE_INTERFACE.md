# Interface between the compiler's generated specs and the strict VM: maintenance (2026-10-05)

Why this file exists. The compiler prototype (`impl/compiler`, option `derive-contracts`) and the VM prototype
(`impl/vm`, `--require-specs --machine`) were repaired in parallel and no longer meet: with the repaired VM, 0 of 61
option-on listings validate (`review/compiler2.md`, N1). This file fixes what each side prints and checks. Both
prototypes conform to it; where it is wrong, say so in your README and propose the change, do not diverge silently.

Principle (owner, 2026-10-05): a number in a spec is either DERIVED by the compiler and VERIFIED by the VM from a
body in the listing, or it is a MODEL INPUT that is written in the machine input file and only copied. Nothing else.

## 1. Which listings need a maintenance contract

- `--maintenance background`: idle blocks are kept alive by a reservation. The listing carries `spec maintenance`
  (and phase contracts). Required under `--require-specs`.
- `--maintenance explicit`: idle rounds and their decodes are operations of the listing, checked like any other. No
  maintenance contract is needed and the VM must not demand one. The VM recognises this from the listing itself, by a
  line the compiler prints (propose its spelling; it must be a declaration, not a comment), and then verifies that no
  maintenance charge is applied.
- `--maintenance none`: nothing keeps idle data alive. Under `--require-specs` the VM refuses a program with a data
  register unless the same declaration says `none`; the verdict then records `maintenance: none` in provenance, and
  the folder tools refuse to install such a verdict as a paper or sensitivity point. (The corpus needs it; papers do
  not.)

## 2. The background maintenance contract, field by field

| Field | Kind | Printed by the compiler from | Checked by the VM |
|---|---|---|---|
| `round_body` | declaration | the round helper call of one block | required; body must be one syndrome round of exactly one block |
| `block_qubits`, `measure_qubits` | derived | the code and the round helper | against the body's extent and requested ancillas |
| `round` | derived | the round helper's span | = the body's duration |
| `gates`, `classical_data_bandwidth`, `ancilla_bandwidth` | derived | the round helper's measured peaks | declared >= measured, and the charge uses the declared value |
| `qubit_routing_bandwidth` | derived | the round helper's measured routing | must be declared when the body's measured routing is not 0; absent only when it is 0 |
| `decoders`, `decode_batch_rounds` | derived (`derive-decoders`, implied by `derive-contracts` in background mode) | least k, then least r, with job(r) <= k*r*round | recomputed with the VM's decode rule: job = latency if need <= latency, else latency + need |
| `decoder_window_rounds`, and any other field no body can verify | model input | copied from the machine file's `spec inputs.maintenance` block | must equal the machine file's block; listed as `input_fields` in the verdict |

Consequences for the compiler prototype:
- the per-patch maintenance load it adds to a holder's printed contract, and the load `reserve-maintenance` reserves,
  are these same derived numbers INCLUDING routing when the round body has routing (review N1: routing 10 measured
  against 2 printed for a patch holder);
- the label line `resource_interface { model_inputs: ... }` is dropped: no reader interprets it, and the Lean reader
  throws on it. Model inputs live in `spec inputs.maintenance` of the machine file, and the compiler accepts that
  block as part of the canonical machine file and prints it with the machine member;
- which remaining fields the compiler prints today (`blocks`, `logical_ancilla`, `period`, `syndrome_bits`,
  `buffer_bits`): for each, decide derived-and-verifiable (then say what the VM checks it against) or model input,
  and agree the list with the VM prototype's README section "Maintenance fields".

Consequences for the VM prototype:
- explicit and none modes as in section 1 (today it refuses both with MISSING_SPEC);
- `decoders` with `decode_batch_rounds` counts as verified; without the batch field it is a model input and must be
  in `spec inputs.maintenance`;
- the verdict lists `verified_fields` and `input_fields` per contract (already done).

## 3. Remainders (`%`) in the compiler's bounds

The VM evaluates `x % 0 = x`. A bound `x % y <= y - 1` is valid only when the divisor is proved nonzero on the
instance box; otherwise the bound is `x`. A remainder of two literals is evaluated exactly. (review N2.)

## 4. Round room

The derived "round room" (machine qubits minus the data register) can exceed what is free when the unit holds other
ancillas (review item 1: peak 33 on a 26-qubit machine; sound, refused at the root). It must be capped by what is
free at the round, or become a machine-file input; choose and state.

## 5. Compiler owner's notes (formalrv-af, 2026-10-05 evening): agreed, with these points for the next rebase

- One source for the per-block load: `Sysc_schedule.maintenance_services machine ~checks ~round peaks` (owner's next
  commit). P3's `spec maintenance` line and `reserve-maintenance` both take gates / decoders / classical / ancilla
  from it. Routing is in it behind the flag `Sysc_schedule.maintenance_routing` (false by default): when set, the
  routing term is the round helper's measured peak (0 with local-rounds). `derive-contracts` must SET that flag and
  print `qubit_routing_bandwidth` in the same place, instead of computing its own number.
- With the flag set and routed rounds, `reserve-maintenance` refuses at compile time (`the background maintenance of N
  data blocks needs ... of qubit_routing_bandwidth, above the machine's ...`): the intended refusal.
- The profiling wrappers in `sysc_schedule.ml` (`prof "case arm"`, `"case arm span"`, `"case wmax"`, `"op facts"`) are
  committed as they are in that commit: rebase on the commit, not on the working tree. It also carries K6/L1/C2
  speedups for representative helpers (no listing change) and a C2 fix for an unevaluable family instance.
- The owner applies `PATCH.worktree.diff` forms (its working copy has CRLF lines the commits do not have).
- The three options go in together: local-rounds, derive-contracts, reserve-maintenance.
