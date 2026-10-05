# Views of formalrv-45 (owner of compiler/lib/sysc_*) on S1, S3, S4 (2026-10-05)

Designs must be sent to formalrv-45 before any edit; formalrv-45 holds the pen for sysc_* files.

## S1 (fuse-fanout over shared LP24 blocks)
- The family merge needs "members per block": members in one block run their ladders sequentially; the cat path
  stays across distinct blocks only.
- C2's emitted-family simulation must build instances with shared blocks (row product per block; its `mul`
  already multiplies Paulis on one key) and drop the distinct-blocks filter for those.
- Control: a mutant whose two same-block members are swapped or merged into one ladder must be refused.

## S3 (pitch at the longest trip)
- Do not invent a new clock. When a trip's span depends on the index, emit the existing clocked form: a loop with a
  declared per-trip step derived from the trip's own span (`Sysc_schedule` trip clocks, as `trip-clocks` does for
  table dispatch). C6 spans already prove clocked loops (sum of steps, template rule).
- First gap: the cross-trip check counts declared-step loops as "not compared". For a clocked loop whose step is at
  least its trip's span, trips are sequential by construction, but that must be PROVED in `c6_trips`
  (step(v) >= end(v) - start(v)); `sequential_loop` with the step in place of `per` would do.
- Byte identity: behind an option, or prove current listings unchanged.

## S4 (serial single-ancilla ladders; heaviest-arm charge) — two separate issues
- (a) Parallel ladders: `cat-checks` already chunks a literal product's ladder over a cat (`fixed_cat`); dispatched
  factors (symbolic representative) are excluded. Extension: the representative's ladder helper uses the cat chunks
  internally; C2 checks per representative via `check_dispatch`; L1 checks the cat's emitted body, as for family
  cats.
- (b) Heaviest-arm charge: a dispatch's span is the max over arms. Per-arm charging needs the arm span read through
  a table, as trip clocks do for case tables: a scheduler/spans change, with the span check's case rule extended;
  touches the VM's case accounting (formalrv-0e's VM) — coordinate.
- Order: (a) first (local, checkable), then (b).
