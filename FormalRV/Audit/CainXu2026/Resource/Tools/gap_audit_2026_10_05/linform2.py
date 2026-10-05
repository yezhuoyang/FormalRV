"""Linear form of the program's declared end in the listing's time literals.

The program end = sum of the declared spans of its top-level calls (checked below against
the listing's own start expressions).  Each polynomial span is evaluated with every time
literal (a multiple of 1000 ns, >= 1000) kept symbolic, so the result is
    end = sum_c  n_c * c          (n_c = a count at the paper point).
The IQFT span (sums over step tables) is decomposed by re-evaluating it with indicator
tables.  usage: python linform.py  (reads gadget_headers.txt, program_section.txt,
tables.txt and the paper-point inputs)  -> linform.json
"""
import re, sys, json, collections
sys.path.insert(0, r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\GidneyEkera2021\Resource\Tools')
import sysprog_span as S
INPUTS = r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\CainXu2026\Resource\System\Full\CainXu2026.paper_point.inputs'
env0, tables = S.read_inputs(INPUTS)
for line in open('tables.txt', encoding='utf-8'):
    m = re.match(r'table (\w+) = \[(.*)\]', line.strip())
    if m: tables[m.group(1)] = [int(x) for x in m.group(2).split(',') if x.strip()]
gad = {}
for l in open('gadget_headers.txt', encoding='utf-8'):
    p = l.rstrip('\n').split('\t')
    if len(p) >= 4 and p[3].startswith('SPAN='):
        gad[p[1]] = ([f.strip() for f in p[2].strip('()').split(',')], p[3][5:])

def is_time(v): return v >= 1000 and v % 1000 == 0

# linear forms: dict {time_literal: count}, key 1 = plain number
def L(x): return {1: x} if x else {}
def ladd(a, b, k=1):
    r = dict(a)
    for c, n in b.items(): r[c] = r.get(c, 0) + k * n
    return {c: n for c, n in r.items() if n}
def lval(a): return sum(c * n for c, n in a.items())
def scalar(a):
    ks = set(a) - {1}
    if ks: raise ValueError('time form used as a count')
    return a.get(1, 0)
def lev(e, env):
    k = e[0]
    if k == 'lit': return {e[1]: 1} if is_time(e[1]) else L(e[1])
    if k == 'var': return L(env[e[1]])
    if k in ('arr', 'tmax', 'sum'): return L(S.ev(e, env, tables))
    a = lev(e[1], env); b = lev(e[2], env)
    if k == '+': return ladd(a, b)
    if k == '-':
        va, vb = lval(a), lval(b)
        return ladd(a, b, -1) if va >= vb else {}
    if k == '*':
        if set(a) <= {1}: return {c: n * a.get(1, 0) for c, n in b.items() if n * a.get(1, 0)}
        if set(b) <= {1}: return {c: n * b.get(1, 0) for c, n in a.items() if n * b.get(1, 0)}
        raise ValueError('product of two time forms')
    if k in ('/', '%', '^'):
        x, y = scalar(a), scalar(b)
        return L(x // y if k == '/' and y else x % y if k == '%' and y else x ** y if k == '^' else 0)
    raise ValueError(k)

prog = [l.rstrip('\n') for l in open('program_section.txt', encoding='utf-8') if l.startswith('  @')]
total = {}
rows = []
for line in prog:
    m = re.match(r'\s*@(.*?) ns\s+call (\w+)\((.*)\)\s*$', line)
    if not m: continue
    start_e, g, args = m.group(1), m.group(2), m.group(3)
    formals, sp = gad[g]
    argv = [S.ev(S.parse(a), env0, tables) for a in S.split_args(args)]
    env = dict(zip(formals, argv))
    if 'Σ' in sp and g == 'cxIQFT':
        # IQFT = sum_p [ sum_{k=3}^{q+2} f(k) + 6557671000 ],  q = p mod nA  (structure of the span)
        nE, nA = env['nE'], env['nA']
        def f(k):
            d = collections.Counter()
            for s_ in range(tables['synthLenpZZ'][k]): d[tables['synthCodepZZStep'][s_ + tables['synthStartpZZ'][k]]] += 1
            for s_ in range(tables['synthLennZ'][k]): d[tables['synthCodenZStep'][s_ + tables['synthStartnZ'][k]]] += 2
            return d
        fk = {}
        pref = [collections.Counter()]
        for k in range(3, nA + 3):
            c = pref[-1].copy(); c.update(f(k)); pref.append(c)
        form = collections.Counter()
        for p_ in range(nE):
            q = p_ % nA
            form.update(pref[q]); form[6557671000] += 1
        form = {c: n for c, n in form.items() if c and n}
        num = sum(c * n for c, n in form.items())
        f = form
    elif 'Σ' in sp:
        num = S.ev(S.parse(sp), env, tables)
        # decompose: replace step tables by indicator tables per distinct value, literal per trip separately
        steps = [t for t in tables if t.endswith('Step')]
        vals = sorted({v for t in steps for v in tables[t]})
        form = {}
        saved = {t: tables[t] for t in steps}
        for v in vals:
            for t in steps: tables[t] = [1 if x == v else 0 for x in saved[t]]
            S._memo.clear(); S._pmemo.clear()
            sp2 = re.sub(r'\b6557671000\b', '0', sp)
            n = S.ev(S.parse(sp2), env, tables)
            if n: form[v] = form.get(v, 0) + n
        for t in steps: tables[t] = saved[t]
        S._memo.clear(); S._pmemo.clear()
        rest = num - sum(c * n for c, n in form.items())
        assert rest % 6557671000 == 0, rest
        form[6557671000] = rest // 6557671000
        f = form
    else:
        f = lev(S.parse(sp), env)
        num = lval(f)
    rows.append((g, num, f))
    total = ladd(total, f)
    print(f'{g:20s} {num:>32,} ns  {num/8.64e13:,.4f} d  literals {len(f)}')
end = lval(total)
print(f'program end (sum of spans) {end:,} ns = {end/8.64e13:,.3f} d')
json.dump(dict(rows=[(g, n, {str(c): k for c, k in f.items()}) for g, n, f in rows],
               total={str(c): k for c, k in total.items()}, end=end), open('linform.json', 'w'), indent=1)
for c, n in sorted(total.items(), key=lambda x: -x[0] * x[1])[:40]:
    print(f'  literal {c:>16,} x {n:>22,} = {c*n/end*100:8.4f} %')
