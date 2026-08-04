"""Quantify the QFT-synthesis term GE2021 omits from its retry-risk budget.

All inputs are taken from Library/1905.09749/source/main.tex, cited inline.
Nothing here is a Lean proof; this is the arithmetic that decides whether the
omitted term is repairable or a genuine undercount.
"""
import math

# --- inputs from the paper -------------------------------------------------
# main.tex:1145 table: n_e = 3(n/2 - 1) - 40 for the RSA rows.
def n_e_of(n):
    return 3 * (n // 2 - 1) - 40

# main.tex:1147 row n=2048: d1=15, d2=27, dev_off=4, g_mul=5, g_exp=5, g_sep=1024, retry=31%
ROWS = {  # n : (dev_off, g_mul, g_exp, g_sep, retry_risk)
    1024:  (5, 5, 5, 1024, 0.06),
    2048:  (4, 5, 5, 1024, 0.31),
    3072:  (6, 4, 5, 1024, 0.09),
    4096:  (9, 4, 5, 1024, 0.05),
    8192:  (4, 4, 5, 1024, 0.05),
}

# main.tex:743  g_pad = 2 lg n + lg n_e + dev_off
def g_pad(n, ne, dev_off):
    return 2 * math.log2(n) + math.log2(ne) + dev_off

# main.tex:739  LookupAdditionCount ~ 0.1 * n_e * n
def lookup_add_count(n, ne):
    return 0.1 * ne * n

# main.tex:712  Toffoli count of a lookup addition = 2n + n*g_pad/g_sep + 2^(g_exp+g_mul)
def toffoli_per_lookup_add(n, gp, g_sep, g_exp, g_mul):
    return 2 * n + n * gp / g_sep + 2 ** (g_exp + g_mul)

# main.tex:741-750  total deviation from runways + coset, and trace distance 2*sqrt(eps)
def paper_approx_trace_distance(n, ne, gp, g_sep):
    total_dev = lookup_add_count(n, ne) * n / (g_sep * 2 ** gp)
    return total_dev, 2 * math.sqrt(total_dev)

# Ross-Selinger / RUS single-qubit z-rotation synthesis: ~3*log2(1/eps) T gates
# (the paper cites bocharov2015rus at main.tex:530 but states NO precision).
def t_per_rotation(eps):
    return 3 * math.log2(1 / eps)

print("=" * 96)
print("GE2021 retry-risk budget (main.tex:1088-1092) enumerates FOUR sources:")
print("  topological | approximation (runways+coset ONLY) | distillation | classical post-processing")
print("The QFT synthesis error is NOT among them -- excluded by the assumption at main.tex:533.")
print("=" * 96)
print()

hdr = ("n", "n_e", "g_pad", "Toffoli", "paper approx", "eps needed", "T/rot", "total T",
       "T_qft/T_tot")
print("%-7s %-6s %-7s %-11s %-13s %-11s %-7s %-10s %-11s" % hdr)
print("-" * 96)

for n, (dev_off, g_mul, g_exp, g_sep, retry) in sorted(ROWS.items()):
    ne = n_e_of(n)
    gp = g_pad(n, ne, dev_off)
    lac = lookup_add_count(n, ne)
    tof = lac * toffoli_per_lookup_add(n, gp, g_sep, g_exp, g_mul)
    dev, td = paper_approx_trace_distance(n, ne, gp, g_sep)

    # Require the omitted QFT term to sit at or below the paper's own approximation term.
    # Deviation is subadditive (Gidney 1905.08488 thm subadditive-compose-deviation),
    # so n_e rotations each within eps give total <= n_e * eps.
    eps_needed = td / ne
    tpr = t_per_rotation(eps_needed)
    t_qft = ne * tpr
    t_total = 4 * tof          # ~4 T per Toffoli
    print("%-7d %-6d %-7.1f %-11.3g %-13.4f %-11.2g %-7.1f %-10.3g %-11.2g"
          % (n, ne, gp, tof, td, eps_needed, tpr, t_qft, t_qft / t_total))

print()
print("=" * 96)
print("READ-OFF FOR RSA-2048 (the headline case)")
print("=" * 96)
n = 2048
dev_off, g_mul, g_exp, g_sep, retry = ROWS[n]
ne = n_e_of(n)
gp = g_pad(n, ne, dev_off)
lac = lookup_add_count(n, ne)
tof = lac * toffoli_per_lookup_add(n, gp, g_sep, g_exp, g_mul)
dev, td = paper_approx_trace_distance(n, ne, gp, g_sep)
eps_needed = td / ne
t_qft = ne * t_per_rotation(eps_needed)

print("  exponent qubits n_e                      : %d" % ne)
print("  => classically-controlled QFT rotations   : %d  (one per exponent qubit, main.tex:529)" % ne)
print("  paper's approximation term (runway+coset) : %.4f  (main.tex:757, '~0.1%%')" % td)
print("  paper's stated retry risk                 : %.0f%%   (main.tex:1147 table)" % (retry * 100))
print("  of which topological alone                : ~27%%   (main.tex:913)")
print()
print("  per-rotation precision needed so that the OMITTED QFT term")
print("  sits at or below the paper's own approximation term        : eps <= %.2g" % eps_needed)
print("  T gates per rotation at that precision (~3 log2(1/eps))    : %.0f" % t_per_rotation(eps_needed))
print("  total T for the whole QFT                                  : %.3g" % t_qft)
print("  total T for the modular exponentiation (~4T per Toffoli)   : %.3g" % (4 * tof))
print("  ratio                                                      : %.1e" % (t_qft / (4 * tof)))
print()
print("  VERDICT: the omitted term is REPAIRABLE at negligible cost -- the paper's")
print("  headline survives. But the paper states no eps, counts no rotations, and")
print("  never adds n_e*eps into the retry risk. The 31%% is therefore conditional")
print("  on an unstated parameter, and the expected-runtime column (which divides")
print("  by 1-eps) inherits that conditionality.")
print()
print("=" * 96)
print("SECOND, INDEPENDENT ISSUE: main.tex:1093 combines the four error probabilities")
print("'assuming independence'. For a failure-union, independence gives")
print("  1 - prod(1-p_i)  <=  sum p_i  (union bound),")
print("i.e. the OPTIMISTIC side. Positively-correlated errors would exceed it.")
print("=" * 96)
ps = [0.27, 0.001, 0.02, 0.01]   # topological, approximation, distillation, post-processing
indep = 1 - math.prod(1 - p for p in ps)
union = sum(ps)
print("  illustrative p = %s" % ps)
print("  independent combination : %.4f" % indep)
print("  union bound             : %.4f" % union)
print("  gap                     : %.4f  (%.1f%% relative)" % (union - indep, 100 * (union - indep) / indep))
