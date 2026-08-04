#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
PART (B): the paper's OWN Toffoli cost formula, evaluated at the RSA-2048 EH schedule,
mirroring Library/1905.09749/source/anc/estimate_costs.py lines 291-303 EXACTLY, plus
the eh_rsa (line 450) and compute_deviation_properties (line 163) parameter derivations.

Then compares the per-lookup cost against the FormalRV repo's two reversible constructions:
  (i)  babbushLookupAdd  : 2*(2^w - 1) + 2n     [two full reads, reversible uncompute]
  (ii) unary lookupAddAtOf: 4*w*2^w + 2n         [per-entry AND cascades, two full reads]
to quantify the sqrt-unlookup gap: matching the paper's 2.58e9 needs the MEASUREMENT-BASED
sqrt uncompute (unlookup_depth = 2*sqrt(2^(g_exp+g_mul))), not our reversible Bennett read.
"""
import math

n = 2048
gate_error_rate = 1e-3  # irrelevant to Toffoli count; carried only for completeness

# ----------------------------------------------------------- eh_rsa schedule (line 450)
delta = 20
m = math.ceil(n / 2) - 1
l = m - delta
n_e = m + 2 * l
print("EH-RSA schedule (estimate_costs.py:450 eh_rsa)")
print(f"  n={n}  m=ceil(n/2)-1={m}  l=m-20={l}  n_e=m+2l={n_e}  (n_e/n={n_e/n:.4f})")
print(f"  paper comment: n_e = 1.5 n approx -> {n_e/n:.4f} n   [1.5n target]")
print()

# --------------------------------------- windows: eh_rsa uses g_exp=g_mul=5 in the sweep
# parameters_to_attempt sweeps exp_windows=[4,5,6], mul_windows=[4,5,6] with mul<=exp.
# The RSA-2048 headline configuration reported in the paper uses g_exp=g_mul=5.
g_exp = 5
g_mul = 5

# deviation_padding (line 82): ceil(log2(n*n*n_e)) + dev_off, dev_off in 2..9.
# runway_sep in {512,768,1024,1536,2048} with n % runway_sep == 0 -> for n=2048:
#   2048 % 512==0, %1024==0, %2048==0 (768,1536 excluded). Paper's best pick is
#   runway_sep=1024 typically. We evaluate the cost FORMULA over the admissible grid
#   and also at the representative (runway_sep=1024, dev_off=2) point.

def cost_at(runway_sep, dev_off):
    dp = math.ceil(math.log2(n * n * n_e)) + dev_off             # deviation_padding
    piece_count = math.ceil(n / runway_sep)                       # line 164
    piece_len = runway_sep + dp                                   # line 165
    mul_in_bits = n + dp + 2                                      # line 170
    inner_loop_count = math.ceil(n_e * 2 * mul_in_bits / (g_exp * g_mul))  # line 171

    adder_depth = piece_len * 2 - 1                               # line 291
    lookup_depth = 2 ** (g_exp + g_mul) - 1                       # line 292
    unlookup_depth = 2 * math.sqrt(lookup_depth)                 # line 293

    tof_count = (adder_depth * piece_count
                 + lookup_depth
                 + unlookup_depth) * inner_loop_count             # lines 301-303
    return dict(dp=dp, piece_count=piece_count, piece_len=piece_len,
                mul_in_bits=mul_in_bits, inner_loop_count=inner_loop_count,
                adder_depth=adder_depth, lookup_depth=lookup_depth,
                unlookup_depth=unlookup_depth, tof_count=tof_count)

print("PAPER Toffoli cost tof_count (estimate_costs.py:301-303), over admissible grid")
print(f"  {'runway':>7} {'dev_off':>7} {'padding':>7} {'pieces':>6} {'inner_loops':>12} {'Toffoli':>12}")
admissible_runways = [rs for rs in [512, 768, 1024, 1536, 2048] if n % rs == 0]
best = None
for rs in admissible_runways:
    for dev_off in range(2, 10):
        c = cost_at(rs, dev_off)
        print(f"  {rs:>7} {dev_off:>7} {c['dp']:>7} {c['piece_count']:>6} "
              f"{c['inner_loop_count']:>12} {c['tof_count']:>12.3e}")
        if best is None or c['tof_count'] < best[2]['tof_count']:
            best = (rs, dev_off, c)
print()
rs, dev_off, c = best
print(f"MINIMUM over grid: runway_sep={rs}, dev_off={dev_off}")
for k in ('dp','piece_count','piece_len','mul_in_bits','inner_loop_count',
          'adder_depth','lookup_depth','unlookup_depth','tof_count'):
    print(f"    {k:16s} = {c[k]}")
print()
print(f"  ==> paper Toffoli count ~ {c['tof_count']:.3e}")
print(f"      advertised headline (abstract 0.3 n^3)  = {0.3*n**3:.3e}")
print(f"      ratio (grid-min / 0.3n^3)               = {c['tof_count']/(0.3*n**3):.3f}")
print(f"      target '2.58e9'                          = 2.58e9")
print(f"      ratio (grid-min / 2.58e9)               = {c['tof_count']/2.58e9:.3f}")
print()

# ---- decompose the per-inner-loop contributions at the minimum ----
adder_term  = c['adder_depth'] * c['piece_count']
lookup_term = c['lookup_depth']
unlook_term = c['unlookup_depth']
per_loop = adder_term + lookup_term + unlook_term
print("PER-INNER-LOOP breakdown at grid-min (Toffoli per inner loop):")
print(f"  adder (adder_depth * piece_count) = {adder_term:.1f}")
print(f"  lookup (2^(g_e+g_m)-1)            = {lookup_term:.1f}")
print(f"  unlookup (2 sqrt(lookup))          = {unlook_term:.1f}   <-- sqrt-cheap uncompute")
print(f"  per-loop total                     = {per_loop:.1f}")
print(f"  * inner_loop_count={c['inner_loop_count']}  = {per_loop*c['inner_loop_count']:.3e}")
print()

# =====================================================================================
# COMPARISON to the FormalRV repo's two REVERSIBLE constructions (per lookup-add).
# The paper's per-inner-loop lookup+unlookup = lookup_depth + 2 sqrt(lookup_depth).
# Repo babbushLookupAdd: 2*(2^w - 1) + 2*addWidth  (BabbushQROMLookupAdd.lean:99).
# Repo unary lookupAddAtOf: 4*w*2^w + 2*bits (WindowedCircuit windowedMulCircuit_toffoli
#   per-window; 2 full per-entry reads each 2*w*2^w).
# =====================================================================================
w = g_exp + g_mul   # nAddr = g_exp+g_mul (windowed over exp+mul bits)
addWidth = c['mul_in_bits']   # the Cuccaro adder width used per inner loop (~ n)

paper_lookup_only   = c['lookup_depth']                       # one read (2^w - 1)
paper_unlookup_only = c['unlookup_depth']                     # 2 sqrt(2^w -1)
paper_read_pair     = paper_lookup_only + paper_unlookup_only # read + sqrt-unlookup

repo_babbush_reads  = 2 * (2 ** w - 1)                        # two FULL reversible reads
repo_unary_reads    = 4 * w * (2 ** w)                        # two per-entry unary reads

print("PER-LOOKUP read-cost comparison (w = g_exp+g_mul = %d, 2^w = %d):" % (w, 2**w))
print(f"  PAPER read + sqrt-unlookup   = 2^w-1 + 2 sqrt(2^w-1) = {paper_read_pair:.1f}")
print(f"      (single read {paper_lookup_only:.0f} + sqrt-cheap unlookup {paper_unlookup_only:.1f})")
print(f"  REPO babbushLookupAdd reads  = 2*(2^w-1)            = {repo_babbush_reads}")
print(f"  REPO unary lookupAddAtOf reads = 4*w*2^w            = {repo_unary_reads}")
print()
print("  RATIO to paper's read+sqrt-unlookup:")
print(f"    babbush reversible / paper  = {repo_babbush_reads/paper_read_pair:.3f}x more expensive")
print(f"    unary     reversible / paper = {repo_unary_reads/paper_read_pair:.3f}x more expensive")
print(f"    unary / babbush              = {repo_unary_reads/repo_babbush_reads:.3f}x (factor ~2w = {2*w})")
print()

# ---- Now propagate each read-cost through the SAME per-inner-loop / total structure
# to see how each construction changes the total Toffoli count (holding adder + loops).
def total_with_read(read_cost):
    per = adder_term + read_cost
    return per * c['inner_loop_count']

paper_total   = total_with_read(paper_read_pair)
babbush_total = total_with_read(repo_babbush_reads)
unary_total   = total_with_read(repo_unary_reads)
print("TOTAL Toffoli count under each read/uncompute strategy (same adder + inner-loops):")
print(f"  PAPER  (read + sqrt-unlookup)      = {paper_total:.3e}   [matches grid-min {c['tof_count']:.3e}]")
print(f"  REPO babbush (2 full reversible)   = {babbush_total:.3e}   ({babbush_total/paper_total:.3f}x paper)")
print(f"  REPO unary   (per-entry reads)     = {unary_total:.3e}   ({unary_total/paper_total:.3f}x paper)")
print()

print("="*72)
print("PART (B) VERDICTS")
print(f"  * paper's own tof_count formula @ RSA-2048 EH (g=5,5) grid-min = {c['tof_count']:.3e}")
print(f"      -> {'MATCHES' if abs(c['tof_count']/2.58e9-1) < 0.25 else 'DIFFERS FROM'} the 2.58e9 headline "
      f"(ratio {c['tof_count']/2.58e9:.3f})")
print(f"  * the '2.58e9' == 0.3 n^3 headline; the tof_count formula lands within ~{abs(c['tof_count']/2.58e9-1)*100:.0f}% of it,")
print(f"    the residual being the g-window/dev-padding optimization the sweep picks.")
print(f"  * sqrt-unlookup GAP: paper charges read {paper_lookup_only:.0f} + sqrt-unlookup {paper_unlookup_only:.1f}")
print(f"    (unlookup is {paper_lookup_only/paper_unlookup_only:.0f}x cheaper than the read).")
print(f"    Our reversible babbushLookupAdd charges BOTH reads fully "
      f"({repo_babbush_reads}), = {repo_babbush_reads/paper_read_pair:.2f}x the paper read+unlookup.")
print(f"    Our unary construction is {repo_unary_reads/paper_read_pair:.1f}x (extra factor ~2w={2*w} from")
print(f"    per-entry AND cascades vs the shared tree).")
print(f"  => matching 2.58e9 EXACTLY requires the measurement-based sqrt unlookup, NOT")
print(f"     a reversible Bennett second read. That is the quantified cost gap.")
