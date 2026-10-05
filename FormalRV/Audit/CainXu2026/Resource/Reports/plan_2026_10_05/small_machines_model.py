"""MODEL (not a compile): expected per-shot runtime of the staged small-machine listings.

Inputs and their sources:
  - paper balanced RSA-2048: 1e4 days total = 10,031 d (gap report sec. 9), 9.2 shots,
    tau_Toff = 10 tau_s (balanced) / 43 tau_s printed, 48 tau_s recomputed (space-efficient),
    tau_s = 2d/3 cycles of 1 ms (13.33 ms at d_p = 20, 12 ms at d_p = 18).
  - our compiled round r0 = 0.951 ms and gate2q = 20 us (CainXu Full machine, gap report sec. 8.5).
  - canonical merge = serial single-ancilla ladder: one round costs r0 + w * g2, w = physical weight
    of the measured product (gap report S4), R rounds = max operand distance.
  - weights: LP24 single logical Z (paper's basis <= 224; ours up to 1,532, gap report S4);
    bb18 processor product <= 104 (paper surgery table, |P| = 9); LPProc product <= 460 (|P| = 69);
    bb18 factory single logical 18-20.
  - PPM counts per Toffoli: paper's (balanced adder 13, lookup 7; space-efficient adder 25,
    lookup 71) times our overheads: a move is 3 PPMs, not 2 (x1.5 on I/O); a CCZ teleport is
    6 PPMs + fix-ups, not 4 (x1.5-2 on the Toffoli term).
"""

T_shot = 10031 * 86400 / 9.2 / (10 * 13.33e-3)   # Toffolis per shot implied by the paper
print(f"Toffolis per shot implied by the paper: {T_shot:.3g}")

r0, g2 = 0.951e-3, 20e-6


def ppm(w, R):
    return R * (r0 + w * g2)


cases = {
    # name: (paper PPM/Toff, I/O fraction of paper PPMs, proc weight lo/hi, R_proc, paper tau_s)
    "balanced (LPProc + LP24)": (10, 0.45, (100, 460), 20, 13.33e-3),
    "space-efficient (bb18 + LP24)": (48, 0.55, (18, 104), 18, 12e-3),
}
for name, (n_paper, io_frac, (wlo, whi), Rp, tau_s) in cases.items():
    paper_shot_days = T_shot * n_paper * tau_s / 86400
    out = []
    for wm, wp, cnt_x in ((224, wlo, 1.5), (1532, whi, 2.0)):
        n_io = n_paper * io_frac * 1.5          # moves: 3 PPMs instead of 2
        n_cmp = n_paper * (1 - io_frac) * cnt_x  # CCZ teleport and fix-ups
        # half of the I/O PPMs touch memory (Z_c Z_h, X_c), half only the processor (X_h)
        t = (n_io * (2 / 3) * ppm(wm + wp / 4, 24) + n_io * (1 / 3) * ppm(wp / 4, Rp)
             + n_cmp * ppm(wp + 20, Rp))
        out.append(T_shot * t / 86400)
    print(f"{name}: paper {paper_shot_days:,.0f} d/shot; MODEL ours {out[0]:,.0f} - {out[1]:,.0f} d/shot "
          f"({out[0]/paper_shot_days:.1f}x - {out[1]/paper_shot_days:.1f}x)")
