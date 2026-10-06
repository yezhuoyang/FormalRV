"""Phase 0, item REF: arithmetic on the formulas and table entries of the six
newly read references, evaluated at the paper's parameters and at LP24.

No file is read. Every input is a constant QUOTED from a source line named in
the `src` text next to it; every output is MODEL (arithmetic on quoted values;
nothing is compiled, no code is constructed, no distance is computed).
Memory and time: negligible.

Source tags (files under Library/):
  CX  2603.28627/source/main.tex            Cain-Xu 2026
  ZL  2408.01339/source/arxiv.tex           Zhang-Li (zhang2025time)
  CO  2110.10794/source/apssamp.tex         Cohen et al. (cohen2022low)
  XC  2308.08648/source/Main2.tex, SI.tex   Xu et al. (xu2024constant)
  XF  2407.18490/source/main_arXiv.tex      Xu et al. (xu2024fast / xu2025fast)
  XB  2510.06159/source/main_arxiv.tex      Xu et al. (xu2025batched)
  QG  2603.05398/source/main.tex            Gu et al. (gu2026qgpu...)
  R3  ../notes/R3_lp24_and_compiler.md      LP24 header facts
"""


def line(text=""):
    print(text)


def section(title):
    line()
    line("== " + title)


def main():
    line("All outputs MODEL (REF_model_numbers.py); inputs QUOTED at the named lines.")

    n, k, d = 5278, 1480, 24
    rx = 1911
    row_w = 10
    section("0. Inputs")
    line("LP24: n=%d k=%d d<=%d (CX:368, :370); X checks %d, check weight %d, qubit in 3+3 or 7+7 checks (R3:60-63)"
         % (n, k, d, rx, row_w))
    line("paper: tau_s = 2d/3, d = 20, 3 layers = 2d (CX:766); ancilla gamma*(6P/r), gamma = 1-3 (CX:778);")
    line("       r = 20 % for P < 600, 30 % for P >= 600 (CX:774); P = 100 and 1,160 for RSA (CX:780)")

    section("1. The paper's operation zone, gamma*(6P/r)")
    for P, r in ((100, 0.20), (1160, 0.30)):
        base = 6 * P / r
        line("P=%5d r=%.2f: 6P/r = %7.0f data qubits; gamma 1,2,3 -> %7.0f %7.0f %7.0f"
             % (P, r, base, base, 2 * base, 3 * base))
    line("rounds per layer: 2d/3 = %.2f at d=20; three layers = %d rounds" % (2 * 20 / 3.0, 2 * 20))

    section("2. Zhang-Li devised sticking: one measurement sticker")
    line("sticker = HGP(H_G, repetition d_R): qubits = (d_R-1)*n_G + d_R*r_G (ZL:453-457);")
    line("distance >= min(d/|S|, d_R), so d_R = d (ZL:186, :1342); n_G >= n_N, r_G <= w_max(H_X)*n_N + 2(k_N-q)(q+1) (ZL:845-853)")
    line("lower bound used here: qubits >= (d-1)*n_N (drops the r_G term and any redundancy)")
    line("largest union support n_N for which the sticker is <= gamma*n:")
    for dd in (10, 16, 20, 24):
        line("  d=%2d: n_N/n <= %.3f (gamma=1)  %.3f (gamma=2)  %.3f (gamma=3)"
             % (dd, 1.0 / (dd - 1), 2.0 / (dd - 1), 3.0 / (dd - 1)))
    full_lo = (d - 1) * n
    full_mid = (d - 1) * n + d * rx
    full_hi = (d - 1) * n + d * row_w * n
    line("LP24, union support = whole block, zero redundancy:")
    line("  (d-1)n = %d = %.1f n;  + d*r_X = %d = %.1f n;  with the theorem's r_G bound = %d = %.1f n"
         % (full_lo, full_lo / n, full_mid, full_mid / n, full_hi, full_hi / n))
    w = 224
    one_lo = (d - 1) * w
    one_hi = (d - 1) * w + d * 3 * w
    line("LP24, one operator of weight %d (CX:450), qubits of the 3+3 kind: %d to %d = %.2f to %.2f n"
         % (w, one_lo, one_hi, one_lo / n, one_hi / n))
    line("asymptotic bounds as printed: ds O(n_N d q), with thickness t O(n_N d t) (ZL:207, :227, :1342-1344);")
    line("  bfb O(L d q (d + log q)) (ZL:1355); 'In this case, the bound n_N = Theta(n)' for q = Theta(k) (ZL:207)")

    section("3. Cohen et al.: n_a = (1 + q/2) * w_L * r (CO:333)")
    chk = (1 + 5 / 2.0) * 63 * 16
    line("check against the paper's own example: q=5, w_L=63, r=d=16 -> %.0f (CO:348 prints 'around 3528')" % chk)
    for label, n_data, n_anc, par in (("[[1922,50,16]]", 1922, 5000, 20),
                                      ("[[7938,578,16]]", 7938, 15000, 68),
                                      ("[[7938,578,16]]", 7938, 120000, 578)):
        line("  table (CO:86-94): %s parallelism %3d: n_anc %6d = %.1f n_data" % (label, par, n_anc, n_anc / n_data))
    for half_q in (3, 7):
        na = (1 + half_q) * w * d
        line("LP24, one operator, w_L=%d, r=d=%d, q/2=%d: n_a = %d = %.1f n" % (w, d, half_q, na, na / n))
    line("'if we want to make a parity measurement of all X logical operators in the code we would require Omega(nd) ancilla qubits' (CO:344)")

    section("4. QGPU clustered-cyclic codes: rate is at most 1/d")
    line("CC code: N = 2 p n_a n_b, k = 2 n_a n_b, d <= p, p prime (QG:209-210, :528) -> k/N = 1/p <= 1/d")
    for name, N, kk, dd, p in (("[[136,8,14]]", 136, 8, 14, 17), ("[[198,18,10]]", 198, 18, 10, 11)):
        line("  %s (p=%d, QG:592): rate %.3f; auxiliary patch = one copy = %d data qubits + %d check qubits (QG:1208, :1234)"
             % (name, p, kk / N, N, N))
    for dd, p in ((20, 23), (24, 29)):
        line("  d=%d needs prime p >= %d: rate <= %.3f; the paper assumes r = 0.20 or 0.30 (CX:774)" % (dd, p, 1.0 / p))
    line("  at most k/2 same-type merges per round (QG:1177-1183); each surgery takes d rounds (QG:1001, :1482)")

    section("5. Batched single-shot surgery: ancilla blocks per batch")
    line("BSE on k_C blocks uses 2(n_C - k_C) ancillary blocks of the same (merged) code, classical code [n_C,k_C,d_C], d_C >= d (XB:226)")
    for name, nc, kc, dc in (("Hamming [7,4,3]", 7, 4, 3), ("quasi-cyclic [12,3,6]", 12, 3, 6)):
        line("  %s (XB:236): ancilla blocks per data block = %.2f; d_C = %d" % (name, 2.0 * (nc - kc) / kc, dc))
    line("  for the paper's d = 20 a classical expander code with d_C >= 20 is required; none is named (XB:1446-1452)")
    line("  the batch is k_C copies of the same surgery on k_C blocks (XB:133, :155)")

    section("6. Rounds per parallel layer, d = 20")
    rows = (
        ("paper, assumed (CX:766)", "2d/3", 2 * 20 / 3.0),
        ("Zhang-Li (ZL:181, :205)", "d_T = Theta(d)", float("nan")),
        ("Cohen et al. (CO:206)", "d", 20.0),
        ("xu2024constant (XC Main2:1671)", "d after merge + d after split", 40.0),
        ("xu2024fast GPPM (XF:1189)", "d + O(1); the d is the ancilla preparation (XF:1189)", 20.0),
        ("QGPU (QG:1001)", "d", 20.0),
        ("xu2025batched (XB:226, :1981)", "1, for a batch of identical surgeries", 1.0),
    )
    for who, formula, val in rows:
        shown = "not a number" if val != val else "%.1f" % val
        line("  %-34s %-56s %s" % (who, formula, shown))


if __name__ == "__main__":
    main()
