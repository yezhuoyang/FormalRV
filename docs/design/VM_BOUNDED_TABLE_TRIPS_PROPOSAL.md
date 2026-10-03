# Proposal: upper-bound trip counts over bounded tables in `resource_vm`

Status: proposal, awaiting the owner's decision (2026-10-02). Nothing is implemented.

## Problem

Gidney2025's `.sysprog` at the RSA-2048 point reads two lookup tables in loop trip counts:

- **Where:** 14 loops, all in the lookup gadgets (`gLoop1`, `gLoop3`, `gLoop4`, `gUnloop3`). Each is
  a 0-or-1-trip loop such as `for 0 <= rv_g < Tanf[S + j*2^w1 + tOff]/2^b%2 every 40 ns:`, followed
  by a Pauli-frame update. The same pattern appears in the complementary arm `< 1 - bit`.
- **Table sizes:** `Tanf` has 21640·32768 = 709,099,520 entries; `Tbar` has 4096 times as many
  (2.9·10¹²).
- **What the VM accepts:** explicit tables of at most 10⁶ entries, or `bound[extent, lo, hi]` tables.
  A bounded table is usable only by interval guard analysis.
- **The refusal:** a trip count that reads a bounded table is refused with `NONUNIFORM_LOOP`
  ("universally bounded table Tanf cannot provide an exact execution value").
- **Consequence:** the VM produces no runtime, peak-qubit or service figure for Gidney2025 at paper scale.

## Proposal (general, not Gidney-specific)

In `resource-only-upper-bound` mode only, a loop trip count or step that reads a bounded table is
charged at the upper end of its interval:

- the VM evaluates the trip expression with interval arithmetic over the table's `[lo, hi]` (it
  already has `bounded_table_interval` and `table_affine` for guards) and uses the interval maximum;
- for a bit test `T[i]/2^b%2` the interval is `[0, 1]`, so both arms of an if/else pair are charged.
  This is sound as an upper bound and over-counts by at most one arm per pair. The over-count is
  reported as its own figure: the count of charged arms whose trip came from a bounded table;
- the rule also applies under `--validate-resources` (allocation admission). This is sound because
  the trips that actually run are a prefix of the charged trips, at the same times. A step that reads
  a bounded table is charged at its maximum only after a step-fit check: the step's table-derived
  parts (at most 64 value combinations) are fixed one value at a time. The body is walked under
  each value, and a trip that outlasts its own step refuses with `STEP_FIT`. A table read in an
  `every` period, a timestamp, an address or a loop's lower bound still refuses;
- the JSON gains a field naming every bounded-table read charged this way, so a result never hides
  that it is an envelope. Bounded-table trip counts with interval `[0, 1]` were already charged at
  their maximum before this change, so they are not listed in the field.

## Alternatives

- **Explicit tables:** impossible at paper scale (2.9·10¹² entries).
- **A small instance:** not the paper's scale; AGENTS.md forbids presenting it as the paper result.
- **Compiler side:** emit the bit-conditioned frame updates with a fixed-time slot (`every 40 ns` for
  both arms). This removes the table read from the step expression but not from the trip count, so
  the VM change is still needed.
- **Leave it open:** report Gidney2025's `.sysprog` as compiled and checked (C2/C4/C6) with no VM figure.

## Effect on other audits

None by construction: GE2021 and CainXu do not read bounded tables in trip counts, which is why
their runs pass today. Their figures must be byte-identical after the change, and that is the
regression test.
