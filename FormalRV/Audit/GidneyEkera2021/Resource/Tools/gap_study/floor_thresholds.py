"""Thresholds of the schedule-free floor (report 6.5) per per-cycle resource.
T >= T0 * stretch, T0 = 2.698e9 CCZ x 135 cycles / 28 factories at the paper's 1 us cycle (3.613 h).
stretch = how much a machine below the design's per-cycle need must lengthen each round:
  syndrome link or decoder throughput below the stream: the whole round waits, stretch = 1/x (paper numbers; decoders use our 728 bits/us);
  gates in flight below one layer's need: only the gate layers lengthen, round = 1075 - 275 + 275/x (our primitive split);
  ancilla resets below one round's need: only the reset lengthens, round = 1075 - 250 + 250/x (our split)."""
tiles = 12276; S = tiles * (27 * 27 - 1)          # stabilizers measured per round = 8,936,928
T0 = 2.698e9 * 135e-6 / 28 / 3600                 # hours
ROUND, GATES, RESET = 1075, 275, 250              # our split of the cycle, ns
rows = []
for target, label in ((24, '1 day'), (24 * 7, '1 week'), (24 * 30, '1 month'), (24 * 365, '1 year')):
    f = target / T0                                # stretch needed for the floor to reach the target
    x_link = 1 / f
    x_gate = GATES / (ROUND * f - (ROUND - GATES)) # round' = ROUND - GATES + GATES/x = ROUND*f
    x_reset = RESET / (ROUND * f - (ROUND - RESET))
    rows.append((label, x_link * S * 1e6 / 8 / 1e9, x_link * S / 728, x_gate * S, x_reset * S))
print(f"T0 = {T0:.3f} h, per-round need S = {S:,}")
print("| The lower bound exceeds | if syndrome throughput is below | or decoders (at 728 bits/us each) below | or gates in flight below | or ancilla resets per round below |")
print("|---|---|---|---|---|")
for l, a, b, c, d in rows:
    print(f"| {l} | {a:,.1f} GB/s | {b:,.0f} | {c:,.0f} | {d:,.0f} |")
