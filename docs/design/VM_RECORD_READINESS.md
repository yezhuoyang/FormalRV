# Fix R: record reads against producers of later trips and of later siblings

Patch `../patches/R.patch` on the H+I source (`resource_vm.ml` sha1 a41392a6… → e5fea925…). Binaries
`../vm_HIR.exe` (H+I+R) and `../vm_HIR_O1.exe` (H+I+R+O1, source f46de2be…). R and O1 apply in either order.
Nothing in the tree is changed.

## What was unsound

A record bit must be written (and, for a value read, decoded) before it is read. The VM checks this in each
frame, and for a loop it checks one trip and then compares trips. Two cases were not examined.

**R1, inside one loop.** `repeat_record_check` compared a trip's read only with what EARLIER trips produce.
A trip that reads a bit which a LATER trip is producing was admitted. In a pipelined loop the later trip has
already started, so the read can fall between the later trip's measurement and the end of its decode.
Witness: `loop.sysprog` (validated) against `written_out.sysprog` (`RECORD_UNDECODED`).

**R2, between statements of one frame.** A loop, a call or a guard reports the record bits it reads from
outside as "these bits, first read at time t". `check_records` then ignored every producer issued after t,
because a producer issued after a read cannot be that read's producer. But the port stands for many reads:
a producer issued after the first read and before a later read of the same bits was ignored too. Witness:

    for 0 <= k < 6 every 1000 ns:
      @0 ns  c[k] -> pauli_frame_update  X data[40 + k]
    @3100 ns  measure  basis=Z  data[5]  -> c[5]
    @3400 ns  c[5] -> decode_syndrome  rounds=1

validated by the installed VM; written out, trip 5 reads `c[5]` at 5,000 ns and its decode ends at 5,400 ns
(`RECORD_UNDECODED`). It does not matter whether the producer stands before or after the loop in the text.

Both are older than H and I: the VM before A–G, the installed VM and `vm_HI.exe` give the same verdicts.

## The rule now

1. **A read port carries a window.** Every read port is (bits, first time, last time). A statement's own
   read has first = last. A loop's port runs from the first trip's first read to the last trip's last read.
   Call, guard, case and region boundaries carry the window unchanged.
2. **Frame check (R2).** A producer of another statement is the read's possible producer when it is issued
   at or before the read's LAST time; it must then be complete by the read's FIRST time. (Before: issued at or
   before the first time.) For a statement's own read nothing changes.
3. **Loop check (R1).** For every read r and producer w of one trip, on the same register: let the later
   trips j >= 1 that have started by r's last time and have not completed w by r's first time be
   `jlo..jhi` (trip k+j starts at origin + j·period, so nothing in it is issued earlier; it completes w at
   tw + j·period). If there is no such j, nothing to show.
   - Same address shape and stride a: w(k+j) meets r(k) exactly when x < a·j < y (x, y from the two bands).
     If some j in `jlo..jhi` satisfies it, the loop is not proved.
   - Shapes that differ through a parameter of a parametric walk: the two whole-loop bands are assumed
     apart and that is recorded as a disjointness obligation, checked with numbers at every use of the
     summary (the mechanism the earlier-trip direction already uses).
   - Any other difference in shape: if the whole-loop bands cannot be shown apart, the loop is not proved.
4. **Not proved means partition, not admit.** The loop is split in halves (the VM's existing partition
   path), down to single trips. Single trips are separate statements of the enclosing frame, with numbers
   for the index and their own times, and rule 2 compares them. A real conflict is refused there with
   `RECORD_NOT_READY` / `RECORD_UNDECODED`; a false alarm validates with the figures of the partitioned walk.
   A loop of more than 4,096 trips is not partitioned: it is refused with `LOOP_RECORD_NOT_READY`.

## What it refuses that is in fact fine

- Rule 2 treats a producer of a loop or call as issued at that statement's start, and a read port as one
  window for all its bits. A loop that reads bit k at trip k, beside a statement that rewrites one of those
  bits after the trip that reads it, is refused although no read is early.
- Read bands are hulls. A loop reading every tenth bit, beside a producer of a bit in between issued inside
  the window, is refused unless the refined disjointness test separates them.
- Rule 3 takes "the later trip has started" for "its producer is issued". After the partition the single
  trips are compared with the later trip's start as the issue time, so a trip that reads a bit before a
  later, already started trip measures it is refused. The written-out program is accepted there (the read
  is of a bit never written, which the VM skips by convention).
- Loops over 4,096 trips that need the partition are refused without it.

None of these occurs in the corpus (below). Whether one occurs in a paper listing is what the GE2021 run
and `EXPOSURE.md` are for.

## Cost

- No new walk when nothing is unproved: the loop rule is one more pass over the same (read, producer)
  pairs. Corpus (591 listings, four configurations): 47–51 s against 55–58 s for `vm_HI.exe` on the same
  machine under load, so no measurable cost; `summary_nodes_visited` is identical on all 591.
- When a loop is partitioned, its cost is that of the trip-by-trip walk of that loop (at most 4,096 trips).
  The diagnostic counter `record-later-trip line N` (FORMALRV_VM_DIAG) names every loop that took it.

## Gate

See `GATE_R.md` in this folder.

## Not covered by R

- A read of a bit that is never written anywhere stays admitted (existing convention; the independent
  sweep objects to it in 194 of 600 generated runs). Since issue #37 this holds for the `c` and
  `syndrome` registers only: a source record read that no write covers is refused, and a store
  written before a read must complete by it ([VM_SOURCE_RECORD_ORDER.md](VM_SOURCE_RECORD_ORDER.md)).
- The address-disjointness obligations of parametric summaries are unchanged.
