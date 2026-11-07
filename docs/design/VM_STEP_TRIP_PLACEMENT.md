# Step loops: where the last trip is placed

[Documentation guide](../README.md) · [Record readiness (fix R)](VM_RECORD_READINESS.md) · [Source record order](VM_SOURCE_RECORD_ORDER.md) · issue #34

Status: part of the candidate on the branch `closure/vm-source-order-v2` (with the source record rules), waiting for an independent adversarial review and the gate. Code: the step-loop region in `resource_vm.ml` (`repeat_ports ~span`, and the length a region is laid with, `absorb_timed ... laid`).

## What was wrong (an over-approximation, not a real early read)

A trip of a step loop runs at its clock C(v) plus the times printed in its body, and its step S(v) runs from the body's base. A trip whose first operation lies `lead` ns after its base (with `software-frames`, each loop of guards is followed by one ns since 3aef26d3f; a readout trip whose loops of guards on earlier outcomes run no trip starts with its measurement) has a body summary of width `S − lead`. The VM lays a region of the loop from its first event (`child.start`), and `repeat_ports` placed the region's last trip at `horizon − min(shortest step, width)`. For a region of one trip that is `lead` ns late, so its writes were exported that much after their real time.

Witness: Jacinto2026's `jcRecycled` readout with f0391c323 and `software-frames`. Trip 0 starts its measurement at 43 ns, the others their first guard at 41 ns. The store `source c[qecParam4 + 100000]` was exported at 46,035 ns. In the trip itself it completes at 46,033 ns, and the next trip's guard reads it at 45,992 + 41 = 46,033 ns, on time. Both `070b95d3` and the first candidate refused it (`RECORD_NOT_READY` by 2 ns). Beverland2022's `bvRecycled` is the same pattern.

## The rule

1. **Ports.** The last trip starts by `horizon − shortest`: the steps before it sum to the horizon less its own step, which is at least the shortest step. Its events lie at that start plus their times in the trip, where a trip walked alone (`per_trip`) places them. That bounds every port end (writes, decodes, reads' last times, windows, frame-table writes); `width` no longer enters. A region of one trip has span 0.
2. **A region that does not hold the loop's last trip**, whose horizon is a number, is laid `min(horizon, horizon − shortest + width)` from its first event: the end of its last trip's last event. Laid to the horizon, it overlapped the next region by the lead, and their services and peaks were added (Jacinto2026's cut: 146,598 gates against a contract of 72,703). The region holding the last trip keeps the horizon: the loop lasts the sum of its steps.

The compiler's side of #34 (closure/s34-slack): what follows a ledger-writing loop starts `1 + ledger_lead(body)` ns after it, so the last region's lead lies inside the enclosing trip's step and the unit's span.

## Evidence

Fixtures (`ftq_vm/ocaml/test/fixtures/step_lead_*.sysprog`):

| Fixture | `2657a0fd` and `070b95d3` | With the rule |
|---|---|---|
| `step_lead_read.c`: the next trip reads the store exactly on time; trip 0's loop of guards runs no trip | `RECORD_NOT_READY`, 351 against 352 ns | validated, 1,253 ns |
| `step_lead_read_late.v`: the store really 1 ns late | `RECORD_NOT_READY` | `RECORD_NOT_READY`, at the exact times |
| `step_lead_tail.c`: the enclosing step padded as the compiler now pads it | validated, 2,710 ns | the same |
| `step_lead_tail_unpadded.v`: the enclosing step without the pad | `STEP_FIT` | `STEP_FIT` (the convention kept) |

`idle_cadence.cases`, `idle_moved_base_verdict`: the last trip's windows now end at its last uses, 21,200 ns (block 0) and 27,100 ns (block 1), instead of past them. The loop's tail up to the horizon of 40,000 ns counts as idle: `block_idle_ns` 115,600 (was 89,400), `idle_stretches` 5 (4), `block_rounds_idle` 118 (91), `block_rounds_active` 222 (353). Checked against the written-out program (`idle_moved_base_written`): every stretch the loop form now reports lies where the written-out program uses no block, and the figures follow from rule 3 of the idle cadence (stretch s, n = ⌊s/200⌋ − 2 rounds removed): 18,400 + 5,600 + 12,400 + 2 · 39,600 ns.
