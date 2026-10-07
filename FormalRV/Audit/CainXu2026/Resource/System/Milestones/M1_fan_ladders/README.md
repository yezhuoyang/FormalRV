# M1: full program with `fan-ladders` (S4) — NOT COMPLETED

**Historical compile attempt.** Read this record with its own input and compiler revision. [The system guide](../../README.md) identifies the later accepted M6 milestone and its remaining checks; this attempt supplies no full resource verdict.

Compile of the installed `CainXu2026.qec` with the staged compiler at `b6c24938`
(`scripts/regenerate_paper_listings.py --papers CainXu2026 --dump`), started 2026-10-05 06:16.

It did not finish. After 28,962 s, during the L1 listing checks, the session's own memory guard
stopped the compiler (`guard.log`: free memory 0.6 GB at 14:18; other sessions' jobs were running).
No listing was written and no checker verdict exists for this run, so there is no runtime figure here.

What the log shows (`compile.stderr.log`): P6 scheduling took 14,655 s (the whole previous compile
took 12,521 s) and L1 on `fanLadderZ` alone took 3,866 s.

Later milestones revisit this option; M2's first attempt was also refused. Use the system guide for the accepted full-program milestone.
