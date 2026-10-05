# Model of S3 (QCLA level-loop clocks) at the CainXu2026 paper point.  Read-only.
T = 7030869000   # Toffoli slot, ns (qclaPLevel trip pitch)
X = 1567328000   # CX slot, ns (qclaInitP / SumIn trip)
NOT = 1000
def sub(a, b): return max(0, a - b)
# level trip counts (exact, as the .prog loops)
def P(N, s): return sub(N // 2**s, 1)
def G(N, s): return N // 2**s
def C(N, s): return sub((N // 2**s + 1) // 2, 1)
def exact(N, LG):
    pr  = sum(P(N, s) for s in range(1, LG))
    gr  = sum(G(N, s) for s in range(1, LG + 1))
    cr  = sum(C(N, s) for s in range(0, LG))
    pri = sum(P(N, s) for s in range(1, LG))          # s = 0 skipped by the case
    cri = cr
    gri = sum(G(N, s) for s in range(1, LG + 1))       # s = 0 skipped by the case
    return dict(pr=pr, gr=gr, cr=cr, pri=pri, cri=cri, gri=gri)
def declared(N, LG):   # the listing's uniform pitches (headers of the Rounds gadgets)
    return dict(pr=(LG-1)*sub(N//2, 1), gr=LG*(N//2), cr=LG*sub((N+1)//2, 1),
                pri=LG*(N-1), cri=LG*sub((N+1)//2, 1), gri=(LG+1)*N)
def telescoped(N, LG):  # closed-form steps S(s) = phi(s-1) - phi(s) - 1 >= trip(s)
    # P: trip = N//2^s - 1 ; step = (N//2^(s-1) - N//2^s) - 1
    pr = sum(sub(N//2**(s-1) - N//2**s, 1) for s in range(1, LG))
    gr = sum(N//2**(s-1) - N//2**s for s in range(1, LG + 1))
    return pr, gr
def adder(t, N, LG, n):
    carry    = (t['pr'] + t['gr'] + t['cr'] + t['pri']) * T
    carryinv = (t['pr'] + t['cri'] + t['gri'] + t['pri']) * T
    return (N * T + n * X + carry + N * X + N * NOT + (n - 2) * X
            + carryinv + (N - 1) * X + N * T + N * NOT)
n, lg = 2086, 11
N, LG = n - 1, lg - 1 + (sub(n - 2**lg, 0) - sub(n - 2**lg, 1))
e, d = exact(N, LG), declared(N, LG)
print("N, LG =", N, LG)
for k in e: print(f"  {k:4s} declared {d[k]:6d}  exact {e[k]:6d}  ratio {d[k]/max(e[k],1):.2f}")
A_d, A_e = adder(d, N, LG, n), adder(e, N, LG, n)
print(f"adder declared {A_d/1e9:,.3f} s  (listing: 928,798.454 s)")
print(f"adder exact    {A_e/1e9:,.3f} s  (report: 159,016-159,017 s)   factor {A_d/A_e:.3f}")
print("telescoped P, G sums vs exact:", telescoped(N, LG), e['pr'], e['gr'])
# only clock, no case fix (inverse loops still charge the s = 0 trip at its arm-1 span)
e2 = dict(e); e2['pri'] = e['pri'] + (N - 1); e2['gri'] = e['gri'] + N
print(f"adder with clocks but s=0 case charged: {adder(e2, N, LG, n)/1e9:,.3f} s")
# program effect
LA, prog = 506616, 64133806.2 * 86400   # s (the report's '5.541e18 s' is 5.541e12 s)
day = 86400
slack = (A_d - A_e) / 1e9
print(f"slack per adder {slack:,.0f} s; total {slack*LA/day:,.0f} d = {100*slack*LA/prog:.2f} % of program")
for name, before in [("compiled", 64133806.2), ("after S1,S2 (report)", 5.68e6)]:
    after = before - slack * LA / day
    print(f"  {name}: {before:,.0f} d -> {after:,.0f} d  (x{before/after:.2f})")

# ---- the proposed dyadic telescoping clocks (closed form, Sigma-free) ----
# D(v) = A/2^(E-1) - A/2^E >= A/2^E (majorant of a quotient trip); (Q+1)/2 = Q - Q/2 exactly.
# The constant -1 per trip is dropped (the gadget's requires cannot show the monus inactive).
def tele(N, LG):
    q = lambda e: N // 2**e
    pr  = q(0) - q(LG - 1)                 # s in [1, LG): sum (q(s-1) - q(s))
    gr  = q(0) - q(LG)                     # s in [1, LG]
    cr  = q(0) - q(LG)                     # s in [0, LG): sum (q(s) - q(s+1)) = ceil(q(s)/2)
    pri = pr                               # after peel-last drops s = 0
    cri = cr
    gri = gr                               # after peel-last drops s = 0
    return dict(pr=pr, gr=gr, cr=cr, pri=pri, cri=cri, gri=gri)
t = tele(N, LG)
for k in t: print(f"  {k:4s} telescoped {t[k]:6d}  exact {e[k]:6d}  slack {t[k]-e[k]}")
A_t = adder(t, N, LG, n)
print(f"adder telescoped {A_t/1e9:,.3f} s (factor {A_d/A_t:.3f} vs declared; +{(A_t-A_e)/1e9:,.0f} s over exact)")
prog_s = 64133806.2 * day
for name, before in [("compiled", 64133806.2), ("after S1,S2 (report)", 5.68e6)]:
    after = before - (A_d - A_t) / 1e9 * LA / day
    print(f"  {name}: {before:,.0f} d -> {after:,.0f} d  (x{before/after:.3f}); share removed {(A_d-A_t)/1e9*LA/prog_s*100:.2f} %")
# without peel-last (clocks only): inverse loops keep the s = 0 trip at its arm-1 step
t2 = dict(t); t2['pri'] = t['pri'] + (N - 1) + 1; t2['gri'] = t['gri'] + N + N  # majorant at s=0 -> 2N - N
print(f"adder telescoped, no peel-last ~ {adder(t2, N, LG, n)/1e9:,.0f} s")
# powerProduct-type loops (geometric 2^i trips) for the record: exact sum 2^k - 1 - k vs k*(2^(k-1)-1)
for k in (5,):
    print("powerProduct-like k=5: declared slots", k*(2**(k-1)-1), "exact", 2**k-1-k)
