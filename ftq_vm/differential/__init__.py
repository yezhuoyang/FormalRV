"""Differential tests of the resource VM (ftq_vm/ocaml/resource_vm.ml).

One listing description (`model.Case`) is written in three forms:
  loop         the listing as a compiler would print it: loops and calls with symbolic indices;
  flat_calls   every program-level loop unrolled, each index a number; calls kept;
  flat_inline  everything written out: loops unrolled, calls replaced by the callee's statements.
`runner` gives a form to a VM binary in one of four configurations, `compare` checks
  P1  no wrong admission: the loop form does not validate where a written-out form is refused;
  P2  no figure of the loop form below the written-out form's;
  P3  statistics: how often the figures are equal, how often the loop form is refused alone.
`sweep` is an oracle that shares no code with the VM: a time sweep of the written-out statements.

Entry point: python -m ftq_vm.differential.campaign --help   (run from the repository root).
Plan and inventory: compiler/_scratch/vm-differential-campaign-20261006/PLAN.md.
"""
