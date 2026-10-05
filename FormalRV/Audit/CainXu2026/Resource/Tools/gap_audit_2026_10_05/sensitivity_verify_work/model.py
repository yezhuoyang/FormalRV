"""Calibrated machine-sensitivity model of the CainXu2026 full listing (MODEL).

runtime(m) = sum_c n_c * (V_c . t(m)) + (r - 24) * sum_c n_c * (Vr_c . t(m))
  n_c  : count of time literal c in the program's declared end (linform.json, COMPILED)
  V_c  : machine-field counts on the critical chain of c (vectors.json, explained from the
         listing body; unexplained ns scaled with the explained part)
  Vr_c : derivative per surgery round (24-trip loops on the chain)
usage: python model.py  -> model_out.txt, model.json
"""
import json, itertools, math
BASE = dict(g1=10000, g2=20000, meas=400000, reset=100000, route=1000, dec=1000000, magic=1000, frame=1000)
F = list(BASE)
D = 8.64e13
vec = json.load(open('vectors.json'))
lf = json.load(open('linform_fast.json'))
total = {int(c): n for c, n in lf['total'].items()}
END = lf['end']

def vns(v, m=BASE): return sum(x * m[f] for f, x in v.items() if f in m)
def split(v):
    a = {f: x for f, x in v.items() if f in BASE}
    r = {f[2:]: x for f, x in v.items() if f.startswith('r:') and f[2:] in BASE}
    return a, r, v.get('resid', 0), v.get('r:resid', 0)

known = {}
def put(c, v, src):
    a, r, res, rres = split(v)
    ex = vns(a)
    if ex == 0: return
    k = c / ex          # scale the explained chain to the full literal (resid spread proportionally)
    known[c] = dict(v={f: x * k for f, x in a.items()}, r={f: x * k for f, x in r.items()},
                    resid_share=res / c, src=src)
for g, d in vec['gadgets'].items(): put(d['span'], d['vec'], 'span ' + g)
for P, d in vec['pitches'].items():
    if int(P) >= 10**8: put(int(P), d['vec'], 'pitch in ' + d['where'])
# the unlookup row pitch: two conditional-unit slots per grid cell (explained half + one idle unit)
v = vec['pitches']['3178816000']['vec']; a, r, res, rres = split(v)
known[3178816000] = dict(v={f: 2 * x for f, x in a.items()}, r={f: 2 * x for f, x in r.items()},
                         resid_share=0.0, src='2 x conditional CZ unit (maskedPhaseFlips row pitch)')
# 1000 / 2000 ns literals in the spans are frame updates (logicalFrame*, synthItemZ3/Z11/ZZ10/ZZ2)
known[1000] = dict(v={'frame': 1}, r={}, resid_share=0, src='frame update')
known[2000] = dict(v={'frame': 2}, r={}, resid_share=0, src='2 frame updates')

prims = sorted([c for c in known if c >= 10**8], reverse=True)
def decompose(c):
    """c = sum k_i p_i + rem (rem < 1e6 ns, as frame/route-sized slack): smallest #terms"""
    best = None
    def dfs(rem, i, used, terms):
        nonlocal best
        if rem < 10**6:
            cand = (len(terms), rem, list(terms))
            if best is None or cand[:2] < best[:2]: best = cand
            return
        if used >= 6 or i >= len(prims): return
        p = prims[i]
        for k in range(min(rem // p, 6), -1, -1):
            if k: terms.append((p, k))
            dfs(rem - k * p, i + 1, used + (1 if k else 0), terms)
            if k: terms.pop()
            if best and best[1] == 0 and best[0] <= used: return
    dfs(c, 0, 0, [])
    return best

rows = []
model_v, model_r = {}, {}
unexpl_ns = 0
for c, n in sorted(total.items(), key=lambda x: -x[0] * x[1]):
    if c in known:
        k = known[c]; how = k['src']; rem = 0
        v, r = k['v'], k['r']; unexpl_ns += n * c * k['resid_share']
    else:
        b = decompose(c)
        if b is None:
            # proportional to the CX surgery unit (no exact decomposition found)
            b = (1, 0, [(1567328000, c / 1567328000)])
        _, rem, terms = b
        v, r = {}, {}
        for p, kk in terms:
            for f, x in known[p]['v'].items(): v[f] = v.get(f, 0) + kk * x
            for f, x in known[p]['r'].items(): r[f] = r.get(f, 0) + kk * x
            unexpl_ns += n * kk * p * known[p]['resid_share']
        if rem: v['frame'] = v.get('frame', 0) + rem / BASE['frame']
        how = ' + '.join(f'{kk}x{p}' for p, kk in terms) + (f' + {rem}' if rem else '')
    rows.append((c, n, how))
    for f, x in v.items(): model_v[f] = model_v.get(f, 0) + n * x
    for f, x in r.items(): model_r[f] = model_r.get(f, 0) + n * x

def runtime(m=BASE, rounds=24):
    return vns(model_v, m) + (rounds - 24) * vns(model_r, m)
base = runtime()
out = open('model_out.txt', 'w', encoding='utf-8')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n')
P(f'listing program end (sum of declared spans): {END:,} ns = {END/D:,.1f} d')
P(f'model at baseline machine:                   {base:,.0f} ns = {base/D:,.1f} d   error {(base-END)/END*100:+.2e} %')
P(f'unexplained ns spread proportionally: {unexpl_ns/END*100:.3f} % of the end')
P('literal decomposition (top 25 by share):')
for c, n, how in rows[:25]:
    P(f'  {c:>16,} x {n:>20,} = {c*n/END*100:9.5f} %   {how}')
P('field shares of the baseline end (n_f * t_f / end):')
for f in F:
    P(f'  {f:6s} count {model_v.get(f,0):>26,.0f}   share {model_v.get(f,0)*BASE[f]/base*100:8.4f} %')
P('per-round derivative (d end / d rounds):', f'{vns(model_r)/D:,.0f} d per round;',
  f'24 rounds carry {24*vns(model_r)/base*100:.2f} % of the end')

# --------------------------------------------------------------- sweeps
R = lambda m: vns({'reset': 1, 'route': 1, 'g1': 1, 'g2': 22, 'meas': 1}, m)   # compiled round (surfaceRound)
PAPER = 97.0
def gaps(m, rounds=24):
    t = runtime(m, rounds) / D
    paper_star = PAPER * R(m) / 1e6
    return t, t / PAPER, t / paper_star, R(m)
sweeps = {
    'g2':    ('gate2q_ns (one serial 2q gate incl. any per-gate transport)', [200, 1000, 5000, 10000, 20000, 50000, 100000, 200000, 500000, 1000000]),
    'meas':  ('measure_ns', [1000, 10000, 100000, 400000, 1000000, 2000000, 5000000]),
    'reset': ('reset_ns (request_ancilla)', [1000, 10000, 100000, 500000, 1000000, 5000000]),
    'g1':    ('gate1q_ns', [100, 1000, 10000, 100000]),
    'route': ('route_latency_ns', [100, 1000, 100000, 1000000, 5000000]),
    'dec':   ('decoder_latency_ns', [10000, 100000, 1000000, 10000000, 100000000]),
    'frame': ('pauli_frame_update_ns', [10, 1000, 100000]),
}
res = {}
for f, (label, vals) in sweeps.items():
    P(f'\n{label}  (baseline {BASE[f]:,} ns)')
    E = model_v.get(f, 0) * BASE[f] / base
    slope = model_v.get(f, 0)
    t10 = BASE[f] + 0.1 * base / slope if slope else math.inf
    t2 = BASE[f] + 1.0 * base / slope if slope else math.inf
    P(f'  elasticity {E:.4f};  +10 % at {t10:,.0f} ns;  2x at {t2:,.0f} ns')
    tab = []
    for x in vals:
        m = dict(BASE); m[f] = x
        t, g97, gst, r = gaps(m)
        tab.append((x, t, g97, gst, r))
        P(f'  {x:>12,} ns  runtime {t:>16,.0f} d  gap/97d {g97:>14,.0f}  paper*={PAPER*r/1e6:7.1f} d  gap/paper* {gst:>14,.0f}  round {r/1e3:8.1f} us')
    res[f] = dict(E=E, plus10=t10, x2=t2, table=tab)
P('\nrounds per surgery (all 24-trip loops on the chain; MODEL from d/dT)')
for rr in (13.333, 15, 16, 20, 24):
    t = runtime(BASE, rr) / D
    P(f'  {rr:6.2f} rounds: runtime {t:,.0f} d  ({t/(base/D):.3f} x)  gap/97d {t/PAPER:,.0f}')
# magic latency: every CCZ/T request has >= 30.66 ms slack (magic_slack.py); above it each serial CCZ adds L - slack
json.dump(dict(base=base, end=END, model_v=model_v, model_r=model_r, rows=rows, sweeps=res), open('model.json', 'w'), indent=1, default=str)

# --------------------------------------------------------------- magic latency (piecewise, MODEL)
# CCZ/T-carrying units on the serial chain, from the literal decomposition: one state per unit
ccz_units = {7030869000: 1, 9335327000: 1, 10119657000: 1, 7104968000: 1, 6529749000: 1, 7221390000: 1}
N = 0
for c, n, how in rows:
    if c in ccz_units: N += n; continue
    for term in how.split(' + '):
        mm = __import__('re').fullmatch(r'([\d.]+)x(\d+)', term.strip())
        if mm and int(mm.group(2)) in ccz_units: N += n * float(mm.group(1))
# QROM internal nodes: 2 per literal 35097894000 (= 2 x node 17548947000), one CCZ each (magic_slack.py, line 3903819)
N += 2 * total.get(35097894000, 0)
SLACK = 30660000   # ns, every CCZ site (magic_slack.py)
P('\nmagic_state_latency_ns (piecewise: free up to the 30.66 ms slack, then + (L - slack) per serial CCZ/T unit)')
P(f'  serial CCZ/T-state units on the declared chain: {N:,.0f}  ({N/506616:,.0f} per lookup-addition)')
for Lm in (1000, 10e6, 30.66e6, 100e6, 240e6, 1e9):
    extra = N * max(0, Lm - 1000 - SLACK)
    t = (base + extra) / D
    P(f'  {Lm:>14,.0f} ns: runtime {t:,.0f} d  (+{extra/base*100:.3f} %)  gap/97d {t/PAPER:,.0f}')

# --------------------------------------------------------------- joint scenarios (MODEL)
P('\njoint scenarios')
scen = {
  'baseline (listing machine)': dict(BASE),
  'optimistic neutral-atom: 0.2 us CZ w/o motion, 10 us readout, 1 us reset, 0.1 us 1q, 0.1 us route, 10 us decoder':
      dict(BASE, g2=200, meas=10000, reset=1000, g1=100, route=100, dec=10000),
  'paper-like 1 ms cycle with motion per 2q layer 20 us (= baseline)': dict(BASE),
  'pessimistic: 200 us per 2q gate incl. transport, 1 ms readout, 500 us reset, 100 us route, 10 ms decoder':
      dict(BASE, g2=200000, meas=1000000, reset=500000, route=100000, dec=10000000),
}
for k, m in scen.items():
    t, g97, gst, r = gaps(m)
    P(f'  {k}: round {r/1e3:.1f} us, runtime {t:,.0f} d, gap/97d {g97:,.0f}, paper* {PAPER*r/1e6:.1f} d, gap/paper* {gst:,.0f}')
for rr in (13.333,):
    m = dict(BASE, g2=200, meas=10000, reset=1000, g1=100, route=100, dec=10000)
    t = runtime(m, rr) / D
    P(f'  optimistic + 13.33 rounds: runtime {t:,.0f} d, gap/97d {t/PAPER:,.0f}')
P(f'\npaper P=100 point (870 d, figure 3b): gap {base/D/870:,.0f} (listing time does not depend on P; see notes)')
