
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
