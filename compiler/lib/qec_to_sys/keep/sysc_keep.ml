(* P4, P5 and P6 keep each unit's operations (design 4.8; finding F20).

   C2 validates the gate content of the expanded program (VPC).  The three checks here carry
   that result to the listing: each compares a pass's output with its input, unit by unit,
   symbolically, so the comparison holds at every parameter point.

   K4  P4 only inserts system calls: the VSC without its requests, releases and routes is
       the VPC, statement for statement.
   K5  P5 only chooses addresses: the ASC is the VSC with every group qubit `g[e]` at
       `base(g) + e` and every invented record `g[e]` at `base(g) + e`, for one base per
       group; a `.qec` record stays at its place in the unit's `.qec` frame; a call passes
       the same arguments, with the group bases substituted.
   K6  P6 only chooses times: in every scope the listing holds the ASC's operations and calls
       (as a multiset: a segment is emitted in program order, but the check does not rely on
       it) and its loops, guards and dispatches in order, with equal bounds, conditions and
       selectors.  Three shapes P6 introduces are recognized: a request of `count` qubits at
       `base` split into batches of at most L (trip v requests `min(L, count - v*L)` qubits at
       `base + v*L`, for `[count >= 1] + (count - 1)/L` trips), an operation of symbolic width
       under a 0/1-trip loop, and two exclusive 0/1-trip loops merged into a dispatch.

   Not checked here: that distinct groups get disjoint addresses (C5), and that the times
   respect the dependences (C6). *)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Presence_bounds.reset ();
  Known_facts.reset ();
  Allocation_overlap.reset ();
  Canonical_keys.reset ();
  End_within.reset ();
  Span_scope.reset ();
  Order_report.reset ();
  Operation_keys.reset ();
  Operation_durations.reset ();
  Call_footprints.reset ();
  Serial_loops.reset ();
  Point_instances.reset ()
