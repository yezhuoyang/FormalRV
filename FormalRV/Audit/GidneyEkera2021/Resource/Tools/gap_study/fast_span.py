"""Evaluate a .sysprog's top-level schedule at an inputs point (fast, exact).

usage: python fast_span.py LISTING INPUTS [param=value ...] [--terms GADGET] [--top K] [--stats]

Same interface, arithmetic and printed lines as
FormalRV/Audit/GidneyEkera2021/Resource/Tools/sysprog_span.py: every program-level operation's
start and, for calls, its callee's declared span at the call's arguments; the program's end is
the largest start + span.  Naturals (Python integers, exact), truncated `-`, floor `/` and `%`
(0 when the divisor is 0), `^`, `tablemax(t, n)` = max of t[0..n), `Σ v < n . body`.

What makes it fast (each step is an exact identity, see fast_span.md):
  1. expressions are hash-consed, so one expression written many times is one node and one cache;
  2. every node is compiled once to a Python closure (no tree walk per evaluation);
  3. a sum is cached on (n, values of its maximal sub-expressions that do not mention a binder);
  4. a sum's body is cached on the values of its "cut": sub-expressions that occur more than once
     in the body, and the variables outside them (used only when the binder is not itself a cut item);
  5. `Σ v < n . t[v + c]` is a difference of prefix sums of t; a body that does not mention v is n * body;
  6. `tablemax` reads cached prefix maxima.

--terms GADGET   print GADGET's declared span, split into its additive terms, at the arguments of
                 each top-level call of GADGET (or, when it is not called at top level, at formals
                 bound by name from INPUTS and the param=value overrides).
--top K          with --terms: print only the K largest terms (default: all).
--stats          wall time and peak memory on stderr.
"""
import re, sys, time
import pathlib as _pathlib
sys.path.insert(0, str(next(q for q in _pathlib.Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())))
from scripts.program_sources import read_program

sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- syntax (hash-consed)

_TOK = re.compile(r"\s*(?:(\d+)|(Σ)|([^\W\d][\w']*)|(\S))")

def tokenize(s):
    toks = []
    pos, n = 0, len(s)
    while pos < n:
        m = _TOK.match(s, pos)
        if m is None: break            # trailing whitespace
        pos = m.end()
        if m.group(1) is not None: toks.append(('num', int(m.group(1))))
        elif m.group(2) is not None: toks.append(('sum', 'Σ'))
        elif m.group(3) is not None: toks.append(('id', m.group(3)))
        else: toks.append(('op', m.group(4)))
    return toks

_intern = {}
def mk(*node):
    """The unique node with this head and these (already unique) children."""
    key = tuple(id(x) if isinstance(x, tuple) else x for x in node)
    r = _intern.get(key)
    if r is None:
        r = node; _intern[key] = r
    return r

class Parser:
    def __init__(self, toks): self.t = toks; self.p = 0
    def peek(self): return self.t[self.p] if self.p < len(self.t) else ('eof', None)
    def eat(self, v=None):
        k = self.peek()
        if v is not None and k[1] != v: raise SyntaxError(f'expected {v}, got {k}')
        self.p += 1; return k
    def expr(self):
        if self.peek()[0] == 'sum':
            self.eat(); v = self.eat()[1]; self.eat('<'); n = self.add(); self.eat('.')
            body = self.expr()
            return mk('sum', v, n, body)
        return self.add()
    def add(self):
        e = self.mul()
        while self.peek()[1] in ('+', '-'):
            o = self.eat()[1]; e = mk(o, e, self.mul())
        return e
    def mul(self):
        e = self.pw()
        while self.peek()[1] in ('*', '/', '%'):
            o = self.eat()[1]; e = mk(o, e, self.pw())
        return e
    def pw(self):
        b = self.atom()
        if self.peek()[1] == '^':
            self.eat(); return mk('^', b, self.pw())
        return b
    def atom(self):
        k = self.peek()
        if k[0] == 'num': self.eat(); return mk('lit', k[1])
        if k[1] == '(':
            self.eat(); e = self.expr(); self.eat(')'); return e
        if k[0] == 'sum': return self.expr()
        if k[0] == 'id':
            self.eat(); name = k[1]
            if name == 'tablemax' and self.peek()[1] == '(':
                self.eat('('); t = self.eat()[1]; self.eat(','); n = self.expr(); self.eat(')')
                return mk('tmax', t, n)
            if self.peek()[1] == '[':
                self.eat('['); i = self.expr(); self.eat(']'); return mk('arr', name, i)
            return mk('var', name)
        raise SyntaxError(f'unexpected {k}')

_parsed = {}
def parse(s):
    r = _parsed.get(s)
    if r is not None: return r
    p = Parser(tokenize(s)); e = p.expr()
    if p.peek()[0] != 'eof': raise SyntaxError(f'trailing {p.peek()} in {s[:80]}')
    _parsed[s] = e
    return e

def children(e):
    k = e[0]
    if k in ('lit', 'var'): return ()
    if k in ('arr', 'tmax'): return (e[2],)
    if k == 'sum': return (e[2], e[3])
    return (e[1], e[2])

_fv = {}
def freevars(e):
    r = _fv.get(id(e))
    if r is not None: return r
    k = e[0]
    if k == 'lit': r = frozenset()
    elif k == 'var': r = frozenset([e[1]])
    elif k in ('arr', 'tmax'): r = freevars(e[2])
    elif k == 'sum': r = freevars(e[2]) | (freevars(e[3]) - {e[1]})
    else: r = freevars(e[1]) | freevars(e[2])
    _fv[id(e)] = r
    return r

def atoms_under(x, bound, out, seen):
    """Maximal sub-expressions of x (literals aside) that mention no variable of `bound`,
    binders met on the way down included: x's value is a function of their values."""
    if x[0] == 'lit': return
    if not (freevars(x) & bound):
        if id(x) not in seen: seen.add(id(x)); out.append(x)
        return
    if x[0] == 'var': return
    if x[0] in ('arr', 'tmax'): atoms_under(x[2], bound, out, seen); return
    if x[0] == 'sum':
        atoms_under(x[2], bound, out, seen); atoms_under(x[3], bound | {x[1]}, out, seen); return
    atoms_under(x[1], bound, out, seen); atoms_under(x[2], bound, out, seen)

def body_cut(body):
    """Sub-expressions of `body`, evaluable in the body's own environment, whose values determine
    the body's value: a sub-expression written more than once is taken whole, a variable outside
    such a sub-expression is taken as itself, and an inner sum is entered only through the
    sub-expressions that do not mention its binders (it is a function of those)."""
    order, seen = [], set()
    def topo(x):
        if id(x) in seen: return
        seen.add(id(x))
        for c in children(x): topo(c)
        order.append(x)
    topo(body)
    count = {id(x): 0 for x in order}
    count[id(body)] = 1
    for x in reversed(order):                      # parents before children
        for c in children(x): count[id(c)] += count[id(x)]
    cut, got = [], set()
    def take(x):
        if id(x) not in got: got.add(id(x)); cut.append(x)
    def walk(x):
        k = x[0]
        if k == 'lit': return
        if k == 'var': take(x); return
        if x is not body and count[id(x)] >= 2: take(x); return
        if k == 'sum':
            inner = []
            atoms_under(x[2], frozenset(), inner, set())
            atoms_under(x[3], frozenset([x[1]]), inner, set())
            for a in inner: walk(a)
            return
        for c in children(x): walk(c)
    walk(body)
    return cut

# ---------------------------------------------------------------- evaluation (closures)

class Evaluator:
    BODY_MEMO_CAP = 2_000_000

    def __init__(self, tables):
        self.tables = tables
        self._f = {}
        self._pmax = {}
        self._psum = {}
        self.stats = {'sum_hit': 0, 'sum_miss': 0, 'slice': 0, 'const': 0}

    def prefix_max(self, name):
        r = self._pmax.get(name)
        if r is None:
            r = [0]; m = None
            for x in self.tables[name]:
                m = x if m is None or x > m else m
                r.append(m)
            self._pmax[name] = r
        return r

    def prefix_sum(self, name):
        r = self._psum.get(name)
        if r is None:
            r = [0]; s = 0
            for x in self.tables[name]:
                s += x; r.append(s)
            self._psum[name] = r
        return r

    def fn(self, e):
        f = self._f.get(id(e))
        if f is None:
            f = self.compile(e); self._f[id(e)] = f
        return f

    def ev(self, e, env): return self.fn(e)(env)

    def compile(self, e):
        k = e[0]
        if k == 'lit':
            c = e[1]
            return lambda env: c
        if k == 'var':
            name = e[1]
            return lambda env: env[name]
        if k == 'arr':
            name, fi, tables = e[1], self.fn(e[2]), self.tables
            def arr(env):
                i = fi(env)
                return tables[name][i]
            return arr
        if k == 'tmax':
            name, fnn, tables, me = e[1], self.fn(e[2]), self.tables, self
            def tmax(env):
                n = fnn(env)
                t = tables[name]
                if n <= 0: return 0
                pm = me.prefix_max(name)
                return pm[n] if n < len(pm) else pm[-1] if len(pm) > 1 else max(t[:n])
            return tmax
        if k == 'sum': return self.compile_sum(e)
        if k in ('+', '-'):
            # the left spine of a +/- chain, folded left to right
            steps = []; x = e
            while x[0] in ('+', '-'):
                steps.append((x[0] == '+', self.fn(x[2]))); x = x[1]
            f0 = self.fn(x); steps.reverse()
            if all(p for p, _ in steps):
                fs = [f for _, f in steps]
                def plus(env):
                    acc = f0(env)
                    for f in fs: acc += f(env)
                    return acc
                return plus
            def chain(env):
                acc = f0(env)
                for p, f in steps:
                    if p: acc += f(env)
                    else:
                        acc -= f(env)
                        if acc < 0: acc = 0
                return acc
            return chain
        fa, fb = self.fn(e[1]), self.fn(e[2])
        if k == '*': return lambda env: fa(env) * fb(env)
        if k == '/':
            def div(env):
                a = fa(env); b = fb(env)
                return a // b if b else 0
            return div
        if k == '%':
            def mod(env):
                a = fa(env); b = fb(env)
                return a % b if b else 0
            return mod
        if k == '^': return lambda env: fa(env) ** fb(env)
        raise ValueError(k)

    def compile_sum(self, e):
        v, nexp, body = e[1], e[2], e[3]
        fn_n = self.fn(nexp)
        stats = self.stats
        fbody = self.fn(body)

        # 5a. the body does not mention the binder: n * body
        if v not in freevars(body):
            def const_sum(env):
                n = fn_n(env)
                if n <= 0: return 0
                stats['const'] += 1
                return n * fbody(env)
            return const_sum

        # 5b. Σ v < n . t[v + c] or t[c + v], c free of v: a difference of prefix sums of t
        if body[0] == 'arr' and body[2][0] == '+':
            a, b = body[2][1], body[2][2]
            off = b if a == ('var', v) and a[0] == 'var' else a if b[0] == 'var' and b[1] == v else None
            if off is not None and v not in freevars(off):
                name, foff, tables, me = body[1], self.fn(off), self.tables, self
                def slice_sum(env):
                    n = fn_n(env)
                    if n <= 0: return 0
                    c = foff(env)
                    t = tables[name]
                    if c + n > len(t): raise IndexError(f'{name}[{c + n - 1}] out of range ({len(t)})')
                    ps = me.prefix_sum(name)
                    stats['slice'] += 1
                    return ps[c + n] - ps[c]
                return slice_sum

        # 3. cache on (n, values of the binder-free maximal sub-expressions of the body)
        atoms = []
        atoms_under(body, frozenset([v]), atoms, set())
        atom_fs = [self.fn(a) for a in atoms]

        # 4. cache the body on its cut, when the binder is hidden inside the cut items
        cut = body_cut(body)
        use_cut = all(not (c[0] == 'var' and c[1] == v) for c in cut) and len(cut) <= 4
        cut_fs = [self.fn(c) for c in cut]
        bmemo = {}
        cap = self.BODY_MEMO_CAP
        if use_cut and len(cut_fs) == 1:
            c0 = cut_fs[0]
            def body_f(env):
                key = c0(env)
                r = bmemo.get(key)
                if r is None:
                    r = fbody(env)
                    if len(bmemo) < cap: bmemo[key] = r
                return r
        elif use_cut:
            def body_f(env):
                key = tuple([c(env) for c in cut_fs])
                r = bmemo.get(key)
                if r is None:
                    r = fbody(env)
                    if len(bmemo) < cap: bmemo[key] = r
                return r
        else:
            body_f = fbody

        memo = {}
        def sum_f(env):
            n = fn_n(env)
            if n <= 0: return 0
            key = (n, *[a(env) for a in atom_fs])
            r = memo.get(key)
            if r is not None:
                stats['sum_hit'] += 1
                return r
            stats['sum_miss'] += 1
            had = v in env; old = env.get(v)
            tot = 0
            try:
                for w in range(n):
                    env[v] = w
                    tot += body_f(env)
            finally:
                if had: env[v] = old
                else: env.pop(v, None)
            memo[key] = tot
            return tot
        return sum_f

# ---------------------------------------------------------------- listing and inputs (as the original)

def split_args(s):
    out, depth, cur = [], 0, []
    for c in s:
        if c in '([': depth += 1
        if c in ')]': depth -= 1
        if c == ',' and depth == 0: out.append(''.join(cur).strip()); cur = []
        else: cur.append(c)
    last = ''.join(cur).strip()
    if last: out.append(last)
    return out

def terms_of(e):
    out = []
    while e[0] == '+':
        out.append(e[2]); e = e[1]
    out.append(e); out.reverse()
    return out

def show(e):
    k = e[0]
    if k == 'lit': return str(e[1])
    if k == 'var': return e[1]
    if k == 'arr': return f'{e[1]}[{show(e[2])}]'
    if k == 'tmax': return f'tablemax({e[1]}, {show(e[2])})'
    if k == 'sum': return f'(Σ {e[1]} < {show(e[2])} . {show(e[3])})'
    return f'({show(e[1])} {k} {show(e[2])})'

def read_inputs(path, overrides=()):
    """`name=value` lines of an execution-inputs file (tables as `[a, b, ...]`), then overrides."""
    env, tables = {}, {}
    for line in open(path, encoding='utf-8'):
        m = re.match(r'(\w+)=(.*)', line.strip())
        if not m: continue
        v = m.group(2)
        try:
            if v.startswith('['): tables[m.group(1)] = [int(x) for x in v.strip('[]').split(',') if x.strip()]
            else: env[m.group(1)] = int(v)
        except ValueError:
            pass   # a range declaration (bound[...]) or another non-literal input
    for a in overrides:
        k, v = a.split('='); env[k] = int(v)
    return env, tables

def read_listing(path, tables, every_line=False):
    """Gadget formals and declared spans, the listing's tables (added to `tables`) and the
    program's lines: its timed operations, or every line with `every_line`."""
    gadgets, prog, in_prog = {}, [], False
    for line in read_program(path).splitlines(keepends=True):
        if line.startswith('table '):
            m = re.match(r'table (\w+) = \[(.*)\]', line.strip())
            tables[m.group(1)] = [int(x) for x in m.group(2).split(',') if x.strip()]
        elif line.startswith('gadget '):
            name = line[7:line.index('[')]
            m = re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$', line)
            if m: gadgets[name] = ([f.strip() for f in m.group(1).split(',')], m.group(2))
        elif line.startswith('program['):
            in_prog = True
        elif in_prog and (every_line or line.startswith('  @')):
            prog.append(line.rstrip('\n'))
    return gadgets, prog

# ---------------------------------------------------------------- main

def schedule(gadgets, prog, env, E):
    """(start, span or None, label, callee or None, argument values or None) per program line."""
    rows = []
    for line in prog:
        m = re.match(r'\s*@(.*?) ns\s+(.*)$', line)
        start = E.ev(parse(m.group(1)), env)
        rest = m.group(2)
        span, callee, args = 0, None, None
        cm = re.match(r'call (\w+)\((.*)\)\s*$', rest)
        if cm and cm.group(1) in gadgets:
            callee = cm.group(1)
            formals, sp = gadgets[callee]
            args = [E.ev(parse(a), env) for a in split_args(cm.group(2))]
            if len(args) == len(formals):
                # a callee's declared span may read the program's params (bound by the inputs); formals shadow them
                span = E.ev(parse(sp), {**env, **dict(zip(formals, args))})
            else:
                span = None
            label = 'call ' + callee
        else:
            label = rest.split()[0]
        rows.append((start, span, label, callee, args))
    return rows

def print_terms(name, gadgets, rows, env, E, top):
    if name not in gadgets:
        print(f'--terms: no gadget {name} with a declared span'); return
    formals, sp = gadgets[name]
    e = parse(sp)
    calls = [(start, args) for start, span, label, callee, args in rows
             if callee == name and args is not None and len(args) == len(formals)]
    if not calls:
        missing = [f for f in formals if f not in env]
        print(f'gadget {name}: not called at top level; formals bound by name from the inputs'
              + (f' (unbound: {", ".join(missing)})' if missing else ''))
        calls = [(None, None)]
    terms = terms_of(e)
    for start, args in calls:
        genv = dict(zip(formals, args)) if args is not None else {f: env[f] for f in formals if f in env}
        vals = []
        for t in terms:
            try: vals.append(E.ev(t, dict(genv)))
            except (KeyError, IndexError) as x: vals.append(None)
        total = sum(x for x in vals if x is not None)
        where = f'call at {start:,} ns' if start is not None else 'at the inputs'
        whole = all(x is not None for x in vals)
        print(f'gadget {name} ({where}): ' + ('declared span' if whole else 'PARTIAL sum of the evaluable terms only')
              + f' {total:,} ns'
              + f', {len(terms)} additive terms')
        order = sorted(range(len(terms)), key=lambda i: -(vals[i] if vals[i] is not None else -1))
        if top is not None: order = order[:top]
        for i in order:
            s = show(terms[i])
            if len(s) > 200: s = s[:197] + '...'
            if vals[i] is None: print(f'{"?":>30}             {s}')
            else: print(f'{vals[i]:>30,} ns  {100 * vals[i] / total if total else 0:7.3f}%  {s}')

def main():
    t0 = time.perf_counter()
    argv = sys.argv[1:]
    terms_gadgets, top, want_stats, pos = [], None, False, []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == '--terms': terms_gadgets.append(argv[i + 1]); i += 2
        elif a == '--top': top = int(argv[i + 1]); i += 2
        elif a == '--stats': want_stats = True; i += 1
        else: pos.append(a); i += 1
    listing, inputs = pos[0], pos[1]
    env, tables = read_inputs(inputs, pos[2:])
    gadgets, prog = read_listing(listing, tables)
    t1 = time.perf_counter()
    E = Evaluator(tables)
    rows = schedule(gadgets, prog, env, E)
    end = 0
    for start, span, label, callee, args in rows:
        print(f'{start:>26,} ns  +{span if span is not None else "?":>26,} ns  {label}' if span is not None
              else f'{start:>26,} ns  +{"?":>26}  {label}')
        if span is not None: end = max(end, start + span)
    print(f'program end: {end:,} ns = {end/3.6e12:.3f} h = {end/8.64e13:.3f} d')
    for g in terms_gadgets:
        print_terms(g, gadgets, rows, env, E, top)
    if want_stats:
        t2 = time.perf_counter()
        peak = None
        try:
            import psutil
            mi = psutil.Process().memory_info()
            peak = getattr(mi, 'peak_wset', None) or mi.rss
        except Exception:
            pass
        print(f'[fast_span] read {t1 - t0:.2f} s, evaluate {t2 - t1:.2f} s, total {t2 - t0:.2f} s'
              + (f', peak memory {peak / 2**20:.0f} MiB' if peak else '') + f', {E.stats}', file=sys.stderr)


if __name__ == '__main__':
    main()
