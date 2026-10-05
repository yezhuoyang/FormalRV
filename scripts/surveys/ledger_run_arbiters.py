#!/usr/bin/env python
"""scripts/surveys/ledger_run_arbiters.py -- RUN THE PAPERS THAT SHIP THEIR OWN COST MODEL.

The ledger (`FormalRV/Audit/Resource/Reports/RESOURCE_LEDGER.md`) compares our PROVED `resource` lines against
each paper's own arbiter.  Two of the three papers ship executable arbiters:

  * Gidney-Ekera 2021 -- `Library/1905.09749/source/anc/estimate_costs.py`  (`ec.eh_rsa(n, 1e-3)`)
  * Gidney 2025       -- the vendored repo `Library/2505.15917/software/gidney2025-code`
                         (`facto.algorithm.estimates._cost_config.CostConfig.from_params`)

CainXu 2026 ships no Toffoli model of its own; its arbiter is Draper (quant-ph/0406142), whose
counts are closed forms and are checked against our lines by `--draper` below.

    python scripts/surveys/ledger_run_arbiters.py --ge2021
    python scripts/surveys/ledger_run_arbiters.py --gidney2025
    python scripts/surveys/ledger_run_arbiters.py --draper

*** The OURS column in each table below is NOT computed here.  It is pasted from
    `lake env lean --run scripts/probes/LedgerEvalAtPaper.lean ...`, whose commands are printed with
    each table so every number can be re-derived.  Nothing in this file re-implements a
    `resource` line -- where a decomposition is used it is ASSERTED equal to the pasted value,
    so a drift is a crash, not a silently wrong row. ***
"""
import argparse
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

# OURS: `lake env lean --run scripts/probes/LedgerEvalAtPaper.lean
#          FormalRV/Audit/GidneyEkera2021/GE2021.prog ge2021Ideal <point> --keys toffoli`
OURS_GE = {1024: 409395176, 1536: 1380558480, 2048: 2758974004, 3072: 10182072320,
           4096: 23866536432, 6144: 78723600624, 8192: 184779999424}
# OURS: same tool on CainXu2026.prog / cainxu2026, at the SAME points (plus lgPiece).
OURS_CX = {1024: 1472285160, 1536: 5995852944, 2048: 11412654004, 3072: 47134469120,
           4096: 112267522512, 6144: 376523930304, 8192: 891350276032}
# OURS: same tool on Gidney2025.prog / gidney2025 at P=1 and P=2.  The line is EXACTLY linear
# in P (checked at P = 1, 2, 10, 1000, 4000), so (P=2)-(P=1) is the per-prime slope.
OURS_G25_P1P2 = {1024: (47076, 68358), 1536: (71375, 103600), 2048: (89783, 127072),
                 3072: (125317, 171964), 4096: (171981, 237312), 6144: (244922, 329894),
                 8192: (319875, 425546)}
# our two `toffQft` terms, which the paper's cost model does not count at all
# (`_cost_config.py` skips `alloc_gradient`); gradBits=26 was used in the runs above.
G25_MXMY = {1024: (576, 64), 1536: (864, 96), 2048: (1152, 128), 3072: (1728, 192),
            4096: (2304, 256), 6144: (3456, 384), 8192: (4608, 512)}
G25_GRADBITS = 26


def ge2021(ns):
    sys.path.insert(0, os.path.join(ROOT, "Library", "1905.09749", "source", "anc"))
    import matplotlib
    matplotlib.use("Agg")
    import estimate_costs as ec
    print("GE2021 -- ours vs `ec.eh_rsa(n, 1e-3)`.  Paper tbl:comparison publishes 0.4 / 2.7 / 9.9")
    print("billions at n = 1024 / 2048 / 3072; the script reproduces those to 2 s.f.")
    print("%6s %15s %16s %8s  %11s %11s %8s  %11s %11s %8s" %
          ("n", "OURS toffoli", "SCRIPT toffoli", "ratio", "iters ours", "iters scr", "r_it",
           "per-it ours", "per-it scr", "coset%"))
    for n in ns:
        r = ec.eh_rsa(n, 1e-3)
        p = r.params
        dev = ec.compute_deviation_properties(p)
        num_mults = math.ceil(p.n_e / p.exp_window)
        num_win_mul = -(-(dev.piece_count * dev.piece_len) // p.mul_window)
        it_o = 2 * num_mults * num_win_mul
        it_s = dev.inner_loop_count
        w = p.exp_window + p.mul_window
        lo = w // 2
        hi = w - lo
        pio = ((2 ** w - 1) + dev.piece_count * 2 * dev.piece_len
               + (2 ** lo - lo - 1) + (2 ** hi - hi - 1))
        pis = ((2 * dev.piece_len - 1) * dev.piece_count + (2 ** w - 1)
               + 2 * math.sqrt(2 ** w - 1))
        coset = 2 * ((p.deviation_padding * 2 * n) + (n * 2 * n) + 2 * n)
        o = OURS_GE.get(n)
        if o is None:
            print("%6d  (no OURS value; run LedgerEvalAtPaper at bits=%d cm=%d wExp=%d wMul=%d "
                  "gSep=%d pieceLen=%d numMults=%d numWinMul=%d)" %
                  (n, n, p.deviation_padding, p.exp_window, p.mul_window, p.runway_sep,
                   dev.piece_len, num_mults, num_win_mul))
            continue
        # the decomposition must reproduce the Lean-evaluated value EXACTLY, or this crashes
        assert it_o * pio + coset == o, (n, it_o * pio + coset, o)
        print("%6d %15s %16s %8.5f  %11s %11s %8.5f  %11s %11.1f %7.4f%%" %
              (n, format(o, ","), format(int(r.toffoli_count), ","), o / r.toffoli_count,
               format(it_o, ","), format(it_s, ","), it_o / it_s,
               format(pio, ","), pis, coset / r.toffoli_count * 100))
    print()
    print("Two-parameter sweep -- the gap lives in pieceCount, NOT in n:")

    def n_e(n):
        m = math.ceil(n / 2) - 1
        return m + 2 * (m - 20)

    def pair(n, sep, pad=38):
        pc = -(-n // sep)
        pl = sep + pad
        per_o = (2 ** 10 - 1) + pc * 2 * pl + 2 * (2 ** 5 - 5 - 1)
        per_s = (2 * pl - 1) * pc + (2 ** 10 - 1) + 2 * math.sqrt(2 ** 10 - 1)
        N = n_e(n)
        it_o = 2 * (-(-N // 5)) * (-(-(pc * pl) // 5))
        it_s = math.ceil(N * 2 * (n + pad + 2) / 25)
        cos = 2 * ((pad * 2 * n) + (n * 2 * n) + 2 * n)
        return (it_o * per_o + cos) / (it_s * per_s), it_o / it_s

    print("  A) pieceCount pinned at 2 (gSep = n/2), pad 38, g0 = g1 = 5 -- CONVERGES to 1")
    for n in [512, 1024, 2048, 4096, 8192, 16384, 65536, 262144]:
        t, i = pair(n, n // 2)
        print("     n=%7d  total=%.6f  iters=%.6f" % (n, t, i))
    print("  B) n pinned at 8192, pieceCount swept -- DRIFTS")
    for pc in [1, 2, 4, 8, 16, 32]:
        t, i = pair(8192, 8192 // pc)
        print("     pc=%3d sep=%6d  total=%.6f  iters=%.6f" % (pc, 8192 // pc, t, i))


def gidney2025(ns):
    import collections
    sys.path.insert(0, os.path.join(ROOT, "Library", "2505.15917", "software", "gidney2025-code", "src"))
    from facto.algorithm.prep import simplified_costs
    from scatter_script import CostKey
    from facto.algorithm.estimates._cost_config import CostConfig
    rows = {1024: (8, 18, 6, 3, 6, 28), 1536: (8, 21, 6, 3, 5, 31), 2048: (8, 21, 6, 3, 5, 33),
            3072: (8, 21, 6, 3, 5, 35), 4096: (8, 24, 6, 3, 5, 36), 6144: (8, 24, 6, 3, 5, 39),
            8192: (8, 24, 6, 3, 5, 40)}

    def toff(cnt):
        """The paper's own Toffoli map, `_cost_config.py:55-76`, verbatim."""
        t = 0
        for k, v in cnt.items():
            if k.name == "add":
                t += v * k.get("n", 35)
            elif k.name == "qrom":
                nn = k.get("N", 64)
                t += v * max(0, nn - nn.bit_length() - 1)
            elif k.name == "phase_lookup":
                nn = k.get("N", 64)
                b = nn.bit_length()
                a1 = b // 2
                a2 = b - a1
                t += v * (max(0, 2 ** (a1 // 2 - a1 - 1)) + max(0, 2 ** (a2 // 2 - a2 - 1)))
            else:
                raise NotImplementedError(k)
        return t

    def worst(c):
        """The SAME model with every 50%-probability branch TAKEN -- the quantity our
        `resource` lines are (a worst-case bound), rather than the paper's expectation.
        The 0.5 weights are `_execution_config.py:406-412` (loop4) and the single
        `phase_flip_if_cmp: inner_iters` for TWO branch sites in `_estimate_cost_unloop3`."""
        pbl = c.rns_primes_bit_length
        w4 = c.window4
        la = c.len_accumulator
        nw4 = -(-pbl // w4)
        l4 = collections.Counter()
        l4[CostKey("init_lookup", {"N": 1 << w4, "w": la + 1})] += nw4
        l4[CostKey("__iadd__", {"n": la + 1})] += nw4
        l4[CostKey("init_lookup", {"N": 2, "w": la})] += nw4
        l4[CostKey("__iadd__", {"n": la})] += nw4
        l4[CostKey("init_lookup", {"N": 1 << w4, "w": la})] += nw4      # was * 0.5
        l4[CostKey("phase_flip_if_cmp", {"n": la})] += nw4              # was * 0.5
        l4[CostKey("phaseflip_by_lookup", {"N": 1 << w4})] += nw4
        ii = max(0, c.num_windows3a - 2) * c.num_windows3b
        a = c.window3a
        b = c.window3b
        u3 = collections.Counter()
        u3[CostKey("phaseflip_by_lookup", {"N": 1 << (a * 2)})] += 1
        u3[CostKey("__iadd__", {"n": pbl + 1})] += ii * 2
        u3[CostKey("__iadd__", {"n": pbl})] += ii * 2
        u3[CostKey("init_lookup", {"N": 1 << (a + b), "w": pbl + 1})] += ii * 2
        u3[CostKey("init_lookup", {"N": 2, "w": pbl})] += ii * 2
        u3[CostKey("phase_flip_if_cmp", {"n": pbl})] += ii * 2          # was ii, for TWO sites
        u3[CostKey("init_lookup", {"N": 1 << (a + b), "w": pbl})] += ii * 2      # was ii
        u3[CostKey("phaseflip_by_lookup", {"N": 1 << (a + b)})] += ii * 2
        pc = c.estimated_subroutine_costs_per_call
        tot_w = 0
        tot_e = 0
        for nm in ["loop1", "loop2", "loop3", "loop4", "unloop3", "unloop2"]:
            e = toff(simplified_costs(pc[nm]))
            tot_e += e
            if nm == "loop4":
                tot_w += toff(simplified_costs(l4))
            elif nm == "unloop3":
                tot_w += toff(simplified_costs(u3))
            else:
                tot_w += e
        return tot_w, tot_e, toff(simplified_costs(pc["loop1"]))

    print("Gidney2025 -- OUR per-shot Toffoli (a WORST-CASE BOUND) against the same model's")
    print("WORST case and against its EXPECTATION.  The paper's `Toffolis` column is the")
    print("expectation times E(shots).  The paper has NO Clifford, T or measurement column,")
    print("so `toffoli` is the only key here comparable to a published number.")
    print("%6s %8s %15s %15s %8s %15s %8s %16s %16s %8s" %
          ("n", "P", "ours/shot", "worst/shot", "r", "exp/shot", "r",
           "ours*E(shots)", "published", "r"))
    for n in ns:
        s, l, w1, w3, w4, f = rows[n]
        tt = CostConfig.from_params(n=n, l=l, s=s, w1=w1, w3=w3, w4=w4, len_acc=f)
        c = tt.conf
        pcount = len(c.periods)
        tw, te, l1 = worst(c)
        p1, p2 = OURS_G25_P1P2[n]
        per = p2 - p1
        const = p1 - per
        mx, my = G25_MXMY[n]
        qft = (mx - 1) * (G25_GRADBITS - 1) + (my - 1) * (G25_GRADBITS - 1)
        ours = per * pcount + (const - qft)   # modexp only; the paper counts no QFT Toffolis
        es = c.num_shots / tt.keep_rate
        print("%6d %8s %15s %15s %8.5f %15s %8.5f %16s %16s %8.5f" %
              (n, format(pcount, ","), format(ours, ","), format(int(tw * pcount + l1), ","),
               ours / (tw * pcount + l1), format(int(te * pcount + l1), ","),
               ours / (te * pcount + l1), format(int(ours * es), ","),
               format(tt.toffolis, ","), ours * es / tt.toffolis))


def draper():
    def wgt(x):
        return bin(x).count("1")

    def fl(x):
        return x.bit_length() - 1

    # OURS: `lake env lean --run scripts/probes/LedgerEvalAtPaper.lean
    #          FormalRV/Audit/CainXu2026/CainXu2026.prog <unit> n=<n> lg=<floor lg n>
    #          --keys toffoli,clifford,meas`
    ns = [5, 8, 15, 16, 17, 31, 32, 33, 63, 64, 100, 127, 128, 1024, 1062]
    ip = [20, 38, 102, 106, 128, 250, 254, 282, 558, 562, 928, 1186, 1190, 10114, 10524]
    ipc = [23, 41, 83, 89, 95, 179, 185, 191, 371, 377, 593, 755, 761, 6137, 6365]
    oop = [12, 27, 53, 64, 66, 127, 141, 143, 281, 298, 472, 595, 615, 5086, 5267]
    oopc = [14, 23, 44, 47, 50, 92, 95, 98, 188, 191, 299, 380, 383, 3071, 3185]
    car = [7, 19, 38, 48, 49, 96, 109, 110, 218, 234, 372, 468, 487, 4062, 4205]
    print("CainXu2026 QCLA -- ours against DRAPER quant-ph/0406142, the paper CainXu cites.")
    print("  qclaInPlace    toffoli  vs log-adder.tex:654  10n - 6w(n-1) - 6floor(lg(n-1)) - 12")
    print("  qclaInPlace    clifford vs same line          (4n - 5) CNOTs + (2n - 2) negations")
    print("  qclaOutOfPlace toffoli  vs log-adder.tex:521   5n - 3w(n) - 3floor(lg n) - 1")
    print("  qclaOutOfPlace clifford vs same line           3n - 1 CNOTs")
    print("  qclaCarry      toffoli  vs log-adder.tex:423   4n - 3w(n) - 3floor(lg n) - 1")
    print("%6s | %7s %7s %3s | %8s %7s %3s | %6s %7s %3s | %8s %7s %3s | %6s %7s %3s" %
          ("n", "ip", "Draper", "d", "ipCliff", "Draper", "d", "oop", "Draper", "d",
           "oopCliff", "Draper", "d", "carry", "Draper", "d"))
    bad = 0
    for i, n in enumerate(ns):
        d_ip = 10 * n - 6 * wgt(n - 1) - 6 * fl(n - 1) - 12
        d_ipc = (4 * n - 5) + (2 * n - 2)
        d_oop = 5 * n - 3 * wgt(n) - 3 * fl(n) - 1
        d_oopc = 3 * n - 1
        d_car = 4 * n - 3 * wgt(n) - 3 * fl(n) - 1
        ds = [ip[i] - d_ip, ipc[i] - d_ipc, oop[i] - d_oop, oopc[i] - d_oopc, car[i] - d_car]
        bad += sum(1 for d in ds if d != 0)
        print("%6d | %7d %7d %3d | %8d %7d %3d | %6d %7d %3d | %8d %7d %3d | %6d %7d %3d" %
              (n, ip[i], d_ip, ds[0], ipc[i], d_ipc, ds[1], oop[i], d_oop, ds[2],
               oopc[i], d_oopc, ds[3], car[i], d_car, ds[4]))
    print()
    print("  disagreements over %d widths x 5 columns: %d" % (len(ns), bad))
    print()
    print("QCLA vs ripple, both from OUR proved lines at the same points:")
    for n in sorted(OURS_CX):
        print("     n=%5d  cainxu2026=%15s  ge2021Ideal=%15s  ratio=%.4f" %
              (n, format(OURS_CX[n], ","), format(OURS_GE[n], ","),
               OURS_CX[n] / OURS_GE[n]))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ge2021", action="store_true")
    ap.add_argument("--gidney2025", action="store_true")
    ap.add_argument("--draper", action="store_true")
    args = ap.parse_args()
    NS = [1024, 1536, 2048, 3072, 4096, 6144, 8192]
    if not (args.ge2021 or args.gidney2025 or args.draper):
        args.ge2021 = args.gidney2025 = args.draper = True
    if args.ge2021:
        ge2021(NS)
        print()
    if args.gidney2025:
        gidney2025(NS)
        print()
    if args.draper:
        draper()
