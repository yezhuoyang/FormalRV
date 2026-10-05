"""Critical-chain explainer for a compiled .sysprog (read-only).

Every literal start offset in a gadget body is, by construction of the staged compiler's
scheduler, the end of some earlier item (max-plus schedule with machine latencies as
durations).  For a literal span or loop pitch we walk the chain of items backwards from
the end time to the scope start and add up the machine-latency fields of the ops on it.
The result is a vector  {g1, g2, meas, reset, route, dec, magic, frame, resid}  of counts
(resid in ns = the part no chain explained), plus a per-round derivative vector
(d span / d trips of every 24-trip loop on the chain), used for the rounds-per-surgery
sweep.

usage: python explain.py LISTING  -> writes vectors.json, ladders.json, explain_log.txt
"""
import re, sys, json, collections
sys.setrecursionlimit(1000000)
LISTING = sys.argv[1]
BASE = dict(g1=10000, g2=20000, meas=400000, reset=100000, route=1000, dec=1000000,
            magic=1000, frame=1000)
FIELDS = list(BASE)
LADDERS = {'logicalLadderX', 'logicalLadderY', 'logicalLadderZ'}
log = open('explain_log.txt', 'w', encoding='utf-8')

# ---------------------------------------------------------------- vectors
def vz(): return {}
def vadd(a, b, k=1):
    r = dict(a)
    for f, x in b.items(): r[f] = r.get(f, 0) + k * x
    return {f: x for f, x in r.items() if x != 0}
def vns(v, m=BASE):
    return sum(x * m[f] for f, x in v.items() if f in m) + v.get('resid', 0)

# ---------------------------------------------------------------- read bodies
lines_of = {}
for l in open('gadget_lines.txt'):
    g, s, e, n = l.rstrip('\n').split('\t'); lines_of[g] = (int(s), int(e))
spans = {}
for l in open('gadget_headers.txt', encoding='utf-8'):
    p = l.rstrip('\n').split('\t')
    if len(p) >= 4 and p[3].startswith('SPAN='): spans[p[1]] = p[3][len('SPAN='):]
want = {g for g in lines_of if g != 'program'}
bodies = {g: [] for g in want}
ladder_cases = {g: [] for g in LADDERS}   # per case: (n_route, n1, n2, end)
order = sorted((lines_of[g][0], lines_of[g][1], g) for g in want)
ti = 0
rx = re.compile(r'^(\s*)@(\d+) ns\s+(.*)$')
cur_case = None
with open(LISTING, encoding='utf-8') as f:
    for i, line in enumerate(f, 1):
        while ti < len(order) and i > order[ti][1]: ti += 1
        if ti >= len(order): break
        s, e, g = order[ti]
        if i <= s: continue
        if g in LADDERS:
            st = line.strip()
            if re.fullmatch(r'\d+:', st):
                cur_case = [0, 0, 0, 0]; ladder_cases[g].append(cur_case); continue
            m = rx.match(line)
            if m and cur_case is not None:
                off = int(m.group(2)); kind = m.group(3).split()[0]
                if kind == 'route': cur_case[0] += 1; d = BASE['route']
                elif kind in ('CZ', 'CNOT', 'CY'): cur_case[2] += 1; d = BASE['g2']
                elif kind in ('H', 'X', 'Y', 'Z', 'S'): cur_case[1] += 1; d = BASE['g1']
                elif kind == 'pauli_frame_update': d = 0
                else: raise SystemExit('ladder op ' + kind)
                cur_case[3] = max(cur_case[3], off + d)
            continue
        bodies[g].append(line.rstrip('\n'))

# ---------------------------------------------------------------- parse
def indent(s): return len(s) - len(s.lstrip(' '))
def parse_block(ls, i, ind):
    """nodes at indentation `ind` starting at ls[i]; returns (nodes, next i)"""
    out = []
    while i < len(ls):
        s = ls[i]
        if not s.strip(): i += 1; continue
        d = indent(s)
        if d < ind: break
        t = s.strip()
        m = re.match(r'for (\S+) <= (\w+) < (.*) every (.*) ns:$', t)
        if m:
            body, i = parse_block(ls, i + 1, d + 2)
            out.append(dict(t='loop', lo=m.group(1), var=m.group(2), hi=m.group(3), per=m.group(4), body=body)); continue
        m = re.match(r'case (.*):$', t)
        if m:
            arms = []; i += 1
            while i < len(ls) and indent(ls[i]) == d + 2 and re.fullmatch(r'\s*[-\w]+:', ls[i]):
                lab = ls[i].strip()[:-1]
                body, i = parse_block(ls, i + 1, d + 4); arms.append((lab, body))
            out.append(dict(t='case', expr=m.group(1), arms=arms)); continue
        m = re.match(r'(when .*|else):$', t)
        if m:
            body, i = parse_block(ls, i + 1, d + 2)
            out.append(dict(t='when', body=body)); continue
        if t == 'skip': i += 1; continue
        m = re.match(r'@(.*?) ns\s+(.*)$', t)
        if m:
            off = m.group(1)
            out.append(dict(t='op', off=int(off) if off.isdigit() else None, offs=off, rest=m.group(2)))
            i += 1; continue
        log.write(f'unparsed: {t[:120]}\n'); i += 1
    return out, i

trees = {}
for g, ls in bodies.items():
    trees[g], _ = parse_block(ls, 0, 2)
del bodies

# ---------------------------------------------------------------- op durations
def op_dur(rest, env_calls):
    """(vector, numeric) duration of an op line; None if symbolic/unknown"""
    w = rest.split()
    k = w[0]
    if k == 'call':
        g = rest[5:rest.index('(')]
        if g in LADDERS: return ladder_vec[g], vns(ladder_vec[g])
        sp = spans.get(g)
        if sp is not None and sp.isdigit():
            v = gadget_vec(g); return v, int(sp)
        return None
    if k in ('H', 'X', 'Y', 'Z', 'S', 'Sdg'): return {'g1': 1}, BASE['g1']
    if k in ('CNOT', 'CZ', 'CY'): return {'g2': 1}, BASE['g2']
    if k == 'measure': return {'meas': 1}, BASE['meas']
    if k == 'request_ancilla': return {'reset': 1}, BASE['reset']
    if k == 'release_ancilla': return {}, 0
    if k == 'route': return {'route': 1}, BASE['route']
    if k == 'pauli_frame_update': return {'frame': 1}, BASE['frame']
    if 'request_magic' in rest: return {'magic': 1}, BASE['magic']
    if '-> decode_syndrome' in rest: return {'dec': 1}, BASE['dec']
    if '-> parity' in rest: return {'frame': 1}, BASE['frame']
    if '-> pauli_frame_update' in rest: return {'frame': 1}, BASE['frame']
    log.write(f'unknown op kind: {rest[:100]}\n')
    return {}, 0

# ladder vectors: the declared span is the max case
ladder_vec, ladder_stats = {}, {}
for g, cases in ladder_cases.items():
    sp = int(spans[g])
    best = max(cases, key=lambda c: c[3])
    assert best[3] == sp, (g, best, sp)
    v = {'route': best[0], 'g1': best[1], 'g2': best[2]}
    assert vns(v) == sp, (g, v, sp)
    ladder_vec[g] = v
    lens = [c[3] for c in cases]
    ladder_stats[g] = dict(cases=len(cases), span=sp, max=max(lens), mean=sum(lens) / len(lens),
                           min=min(lens), max_g2=best[2], mean_g2=sum(c[2] for c in cases) / len(cases))

# ---------------------------------------------------------------- items
class Item:
    __slots__ = ('s', 'e', 'vec', 'node', 'pr')
    def __init__(s, st, en, vec, node=None, pr=None): s.s, s.e, s.vec, s.node, s.pr = st, en, vec, node, pr

class Pool:
    def __init__(s, parent=None, items=()):
        s.parent = parent; s.by_end = {}; s.items = []
        for x in items: s.append(x)
    def append(s, x):
        s.items.append(x); s.by_end.setdefault(x.e, []).append(x)
    def __iadd__(s, xs):
        for x in xs: s.append(x)
        return s
    def find(s, t):
        p = s; out = []
        while p is not None:
            out += p.by_end.get(t, []); p = p.parent
        return out
    def all(s):
        p = s; out = []
        while p is not None: out += p.items; p = p.parent
        return out

def items_of(nodes, pool_parent):
    """explain every node at this level; returns list of Items (trip-0 frame for ops;
    loop items carry their last-trip end) — each Item's vec is the vector of its END time."""
    pool = Pool(pool_parent if isinstance(pool_parent, Pool) else Pool(None, pool_parent))
    out = []
    for n in nodes:
        if n['t'] == 'op':
            if n['off'] is None: raise Symbolic(n['offs'])
            d = op_dur(n['rest'], None)
            if d is None: raise Symbolic(n['rest'][:60])
            dv, dn = d
            sv = explain_time(n['off'], pool)
            it = Item(n['off'], n['off'] + dn, vadd(sv, dv), n, LAST[0])
            out.append(it); pool.append(it)
        elif n['t'] == 'when':
            sub = items_of(n['body'], pool)
            out += sub; pool += sub
        elif n['t'] == 'case':
            best = None
            for lab, body in n['arms']:
                sub = items_of(body, pool)
                if sub:
                    e = max(x.e for x in sub)
                    if best is None or e > best[0]: best = (e, sub)
            if best:
                out += best[1]; pool += best[1]
        elif n['t'] == 'loop':
            lo = int(n['lo']) if n['lo'].isdigit() else None
            hi = n['hi']
            T = (int(hi) - (lo or 0)) if (hi.isdigit() and lo is not None) else None
            if not n['per'].isdigit(): raise Symbolic('period ' + n['per'][:60])
            P = int(n['per'])
            sub = items_of(n['body'], pool)
            if not sub: continue
            if T is None:
                T = 1; log.write(f'  symbolic trips {hi[:60]}: explained as 1 trip\n')
            if T <= 0: continue
            pv = pitch_vec(sub, pool, P) if (T > 1 and P > 0) else {}
            for x in sub:
                y = Item(x.s, x.e + (T - 1) * P, vadd(x.vec, pv, T - 1), x.node, ('loop', T, P, x))
                if T == 24 and P > 0:
                    y.vec = vadd(y.vec, {('r:' + f): c for f, c in pv.items() if not f.startswith('r:')})
                out.append(y); pool.append(y)
    return out

class Symbolic(Exception): pass
LAST = [None]
def trace(x, depth=0, maxd=60):
    while x is not None and depth < maxd:
        if isinstance(x, tuple):
            if x[0] == 'RESID': print('   '*0 + f'  RESID gap {x[1]:,}'); x = x[2]; continue
            if x[0] == 'loop': print(f'  [loop T={x[1]} P={x[2]:,}] last trip of:'); x = x[3]; continue
        r = x.node['rest'][:90] if x.node else '?'
        print(f'  {x.s:>14,} -> {x.e:>14,}  {r}')
        x = x.pr; depth += 1

def explain_time(t, pool):
    """vector of the chain ending at numeric time t (scope start = 0)"""
    LAST[0] = None
    if t == 0: return {}
    if not isinstance(pool, Pool): pool = Pool(None, pool)
    cands = pool.find(t)
    if cands:
        x = max(cands, key=lambda x: (x.s, -len(x.vec)))
        LAST[0] = x
        return x.vec
    below = [x for x in pool.all() if x.e < t]
    if not below:
        stats['resid_events'] += 1; return {'resid': t}
    x = max(below, key=lambda x: x.e)
    LAST[0] = ('RESID', t - x.e, x)
    stats['resid_events'] += 1; stats['resid_ns'] += t - x.e
    return vadd(x.vec, {'resid': t - x.e})

def pitch_vec(sub, pool, P):
    """vector of the loop pitch P: an item X of the body with e_X - s_Y = P for a body item Y"""
    starts = {}
    for y in sub: starts.setdefault(y.s, y)
    best = None
    for x in sorted(sub, key=lambda x: x.s):
        y = starts.get(x.e - P)
        if y is not None:
            # chain from y.s to x.e: x.vec - vec(start of y)
            sv = explain_time(y.s, Pool(pool, [z for z in sub if z.e <= y.s]))
            v = vadd(x.vec, sv, -1)
            if all(c >= 0 for f, c in v.items()):
                if x is y or best is None: best = v
                if x is y: break
    if best is None:
        stats['pitch_unexplained'] += 1
        log.write(f'  pitch {P} unexplained\n')
        return {'resid': P}
    if vns(best) != P:
        log.write(f'  pitch {P} explained as {vns(best)}\n')
    return best

stats = collections.Counter()
memo = {}
def gadget_vec(g):
    if g in memo: return memo[g]
    sp = int(spans[g])
    try:
        its = items_of(trees[g], [])
        v = explain_time(sp, its) if its else {'resid': sp}
    except Symbolic as e:
        log.write(f'{g}: symbolic ({e})\n'); v = {'resid': sp}
    memo[g] = v
    return v

def loop_pitch_vectors(g):
    """for a gadget with symbolic span: vectors of every literal loop pitch at top level"""
    res = {}
    def walk(nodes, pool):
        for n in nodes:
            if n['t'] == 'loop' and n['per'].isdigit() and int(n['per']) > 1000:
                try:
                    sub = items_of(n['body'], [])
                    P = int(n['per'])
                    # the pitch of a top-level unit loop = the whole body: chain from 0 to P
                    v = explain_time(P, sub)
                    res.setdefault(P, v)
                except Symbolic as e:
                    walk(n['body'], [])
            elif n['t'] == 'case':
                for lab, body in n['arms']: walk(body, [])
            elif n['t'] == 'when': walk(n['body'], [])
            elif n['t'] == 'loop': walk(n['body'], [])
    walk(trees[g], [])
    return res

import os
if os.environ.get('DBG'):
    g = os.environ['DBG']
    for n in trees[g]:
        if n['t'] == 'loop':
            sub = items_of(n['body'], [])
            P = int(n['per']); v = explain_time(P, sub); x = LAST[0]
            print('pitch', P, v); trace(x)
            break
    raise SystemExit
out = {'ladders': ladder_stats, 'gadgets': {}, 'pitches': {}}
for g in trees:
    sp = spans.get(g, '')
    if sp.isdigit():
        v = gadget_vec(g)
        out['gadgets'][g] = dict(span=int(sp), vec=v, check=vns(v))
for g in trees:
    sp = spans.get(g, '')
    if not sp.isdigit():
        for P, v in loop_pitch_vectors(g).items():
            out['pitches'].setdefault(str(P), dict(where=g, vec=v, check=vns(v)))
for g, v in ladder_vec.items():
    out['gadgets'][g] = dict(span=int(spans[g]), vec=v, check=vns(v))
out['stats'] = dict(stats)
json.dump(out, open('vectors.json', 'w'), indent=1, default=str)
for g, d in sorted(out['gadgets'].items()):
    print(f"{g:28s} span {d['span']:>16,} check {d['check']:>16,} {'OK' if d['check']==d['span'] else 'DIFF'} {d['vec']}")
for P, d in sorted(out['pitches'].items(), key=lambda x: int(x[0])):
    print(f"pitch {int(P):>16,} in {d['where']:22s} check {d['check']:>16,} {'OK' if d['check']==int(P) else 'DIFF'} {d['vec']}")
print(dict(stats))
