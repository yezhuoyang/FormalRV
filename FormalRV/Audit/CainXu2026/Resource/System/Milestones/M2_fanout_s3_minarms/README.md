# M2 (first attempt): fuse-fanout + S3 + min-arms — REFUSED

Input: the installed `.qppm` prepared with the installed R1 pass list plus `--opt fuse-fanout`
(`qec.md5`, log `r1.log`). Staged compiler at `compiler_head.txt`, options in `compile.stderr.log`'s
command (GE2021's set + `adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms`).

Result: refused 470 s in, after P2 expand:
`Gexpr.Refused("natural index multiplication overflow or negative operand")`.

Bisection (2026-10-05, same binary): the fuse-fanout input is refused with the old option set too;
the installed input (no fuse-fanout) with the new options passes P2, C2 templates and P4.
So the refusal belongs to the fused families (S1 phase 1) on the full program. Reported to the
staged compiler's owner. No listing, no figure.
