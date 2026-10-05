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


# ---------------------------------------------------------------- flatten + explain (v2)
class Symbolic(Exception): pass

class It:
    __slots__ = ('s', 'e', 'dur', 'path', 'excl', 'base', 'loop', 'vec', 'node', 'pred')
    def __init__(s, st, en, dur, path, node=None):
        s.s, s.e, s.dur, s.path, s.node = st, en, dur, path, node
        s.excl = None; s.base = None; s.loop = None; s.vec = None; s.pred = None

class Loop:
    __slots__ = ('id', 'T', 'P', 'body', 'pv', 'path')

def flatten(nodes, path, out, loops):
    mine = []
    for n in nodes:
        if n['t'] == 'op':
            if n['off'] is None: raise Symbolic(n['offs'][:60])
            d = op_dur(n['rest'], None)
            if d is None: raise Symbolic(n['rest'][:60])
            dv, dn = d
            it = It(n['off'], n['off'] + dn, dv, path, n)
            out.append(it); mine.append(it)
        elif n['t'] == 'when':
            mine += flatten(n['body'], path, out, loops)
        elif n['t'] == 'case':
            best = None
            for lab, body in n['arms']:
                tmp = []
                sub = flatten(body, path, tmp, loops)
                if sub:
                    e = max(x.e for x in sub)
                    if best is None or e > best[0]: best = (e, sub, tmp)
            if best:
                out += best[2]; mine += best[1]
        elif n['t'] == 'loop':
            lo = int(n['lo']) if n['lo'].isdigit() else None
            hi = n['hi']
            T = (int(hi) - (lo or 0)) if (hi.isdigit() and lo is not None) else None
            if not n['per'].isdigit(): raise Symbolic('period ' + n['per'][:60])
            P = int(n['per'])
            if T is None:
                T = 1; log.write(f'  symbolic trips {hi[:60]}: as 1 trip\n')
            if T <= 0: continue
            L = Loop(); L.id = len(loops); loops.append(L); L.T, L.P, L.pv, L.path = T, P, None, path
            sub = flatten(n['body'], path + (L.id,), out, loops)
            L.body = sub
            if True:
                for x in sub:
                    if x.base is not None: continue
                    y = It(x.s, x.e + (T - 1) * P, None, path, x.node)
                    y.excl = L.id; y.base = x; y.loop = L
                    out.append(y); mine.append(y)
    return mine

stats = collections.Counter()

def explain_scope(nodes):
    items, loops = [], []
    flatten(nodes, (), items, loops)
    real = sorted([x for x in items if x.base is None], key=lambda x: (x.s, x.e))
    shifted = sorted([x for x in items if x.base is not None], key=lambda x: x.e)
    by_end = collections.defaultdict(list); done = []
    def visible(c, it):
        if c.node is not None and c.node['rest'].startswith('release'): return False
        lp = len(c.path)
        if it.path[:lp] != c.path: return False
        if c.excl is not None and c.excl in it.path: return False
        return True
    def vec_of(c):
        if c.vec is not None: return c.vec
        L = c.loop
        if L.pv is None: L.pv = pitch(L)
        v = vadd(vec_of(c.base), L.pv, L.T - 1)
        if L.T == 24:
            v = vadd(v, {('r:' + f): x for f, x in L.pv.items() if not f.startswith('r:')})
        c.vec = v
        return v
    def pitch(L):
        best = None
        body = [x for x in L.body if x.base is None]
        starts = collections.defaultdict(list)
        for y in body: starts[y.s].append(y)
        for x in sorted(body, key=lambda x: x.s):
            if x.vec is None: continue
            if x.e - x.s == L.P and vns(x.dur) == L.P:
                return dict(x.dur)
        for x in sorted(body, key=lambda x: x.s):
            if x.vec is None: continue
            for y in starts.get(x.e - L.P, []):
                if y.vec is None: continue
                v = vadd(vec_of(x), vadd(y.vec, y.dur, -1), -1)
                if all(c >= 0 for f, c in v.items()) and vns(v) == L.P:
                    if best is None: best = v
        if best is None:
            stats['pitch_unexplained'] += 1
            log.write(f'  pitch {L.P} unexplained\n')
            return {'resid': L.P}
        return best
    def explain_t(t, it):
        if t == 0: return {}, None
        cands = [c for c in by_end.get(t, []) if visible(c, it)]
        if cands:
            best = None
            for c in sorted(cands, key=lambda c: -c.s):
                v = vec_of(c)
                if best is None: best = (v, c)
                if 'resid' not in v: best = (v, c); break
            return best
        below = [c for c in done if c.e < t and visible(c, it)]
        stats['resid_events'] += 1
        if not below: return {'resid': t}, None
        c = max(below, key=lambda c: c.e)
        stats['resid_ns'] += t - c.e
        return vadd(vec_of(c), {'resid': t - c.e}), c
    si = 0
    for it in real:
        while si < len(shifted) and shifted[si].e <= it.s:
            by_end[shifted[si].e].append(shifted[si]); done.append(shifted[si]); si += 1
        sv, pr = explain_t(it.s, it)
        it.vec = vadd(sv, it.dur); it.pred = pr
        by_end[it.e].append(it); done.append(it)
    while si < len(shifted):
        by_end[shifted[si].e].append(shifted[si]); done.append(shifted[si]); si += 1
    root = It(0, 0, {}, ())
    def end_vec(t):
        return explain_t(t, root)
    return end_vec, loops

memo = {}
def gadget_vec(g):
    if g in memo: return memo[g]
    sp = int(spans[g])
    try:
        end_vec, _ = explain_scope(trees[g])
        v, c = end_vec(sp)
    except Symbolic as e:
        log.write(f'{g}: symbolic ({e})\n'); v = {'resid': sp}
    memo[g] = v
    return v

def unit_pitches(g):
    res = {}
    def walk(nodes):
        for n in nodes:
            if n['t'] == 'loop' and n['per'].isdigit() and int(n['per']) > 1000:
                P = int(n['per'])
                try:
                    end_vec, _ = explain_scope(n['body'])
                    v, c = end_vec(P)
                    res.setdefault(P, (v, c))
                except Symbolic:
                    walk(n['body'])
            elif n['t'] == 'case':
                for lab, body in n['arms']: walk(body)
            elif n['t'] in ('when', 'loop'): walk(n['body'])
    walk(trees[g])
    return res

def trace(c, maxd=40):
    d = 0
    while c is not None and d < maxd:
        if c.base is not None:
            print(f'  [last trip of loop T={c.loop.T} P={c.loop.P:,}; pitch {c.loop.pv}]'); c = c.base; continue
        r = c.node['rest'][:80] if c.node else '?'
        print(f'  {c.s:>14,} -> {c.e:>14,}  {r}')
        c = c.pred; d += 1

import os
if os.environ.get('DBG'):
    g = os.environ['DBG']
    if spans[g].isdigit():
        end_vec, _ = explain_scope(trees[g]); v, c = end_vec(int(spans[g])); print('span', vns(v), v); trace(c, 200)
    for P, (v, c) in unit_pitches(g).items():
        print('pitch', P, vns(v), v); trace(c, 200)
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
        for P, (v, c) in unit_pitches(g).items():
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
