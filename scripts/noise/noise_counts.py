"""Evaluate the step counts N_L, N_T a paper artifact's `noise` block declares.

The block (printed by compiler/lib/prog_to_qppm/noise_count.ml, read by QParamSpecPPM/NoiseSurface.lean) is

    noise   measure, prepare |Y+>      : Phi~ = N.Phi, ||(N - id)(rho)||_1 <= 2 pL tr(rho)
            prepare |T>, prepare |CCZ> : Phi~ = N.Phi, ||(N - id)(rho)||_1 <= 2 pT tr(rho)
            idle                       : ||(N - id)(rho)||_1 <= 2 pI tr(rho)
            frame                      : Phi~ = Phi
            N_L = <expr>
            N_T = <expr>
            N_I = V
            NL_g(params) = <expr>        (one per gadget and count)

and the program row bounds an outcome probability's logical error by L = pL N_L + pT N_T + pI N_I
(the located sum, Descent/Passes/LocatedNoise.lean); the trace norm by 2 L.  N_I, the number of idle
locations, is not a count of the file: pass it with --NI.  The rows are read by name, so a block
in the older product form (no `idle`, no `N_I`) is read too.

The count functions are recursive and are called ~10^6 times at paper scale, so this evaluator
memoises every call on the arguments the count actually depends on (a fixpoint relevance analysis),
and multiplies a loop body that does not depend on its binder by the trip count.

Two count functions read lookup-table bits (a leaf of the unary QROM, the masked phase flips): a set
bit costs 9 steps charged pL.  `--tables ones` takes every bit set (the worst case over all tables),
`--tables half` averages over uniformly random tables (the expected count for a random modulus).

A synthesis request of depth d is charged synthBits[d] and tSynth[d]; the theorem binds them to at
least the Clifford+T policy's steps ctDepthL d and magic states ctDepthT d
(Descent/Passes/CliffordTNoise.lean), and this script uses exactly those tables.

Usage: noise_counts.py ARTIFACT.qppm POINT.json [--tables ones|half] [--pL x] [--pT y] [--pI z --NI v]
"""
import json
import math
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from program_sources import read_program  # noqa: E402  (a program stage may be a folder)
from functools import lru_cache

sys.setrecursionlimit(100000)

# ---- ctDepthL / ctDepthT (CliffordTNoise.lean, evaluated) ------------------------------------
DEPTH_L = [0, 0, 3, 8, 1156, 1190, 1169, 1162, 1166, 1242, 1212, 1203, 1157, 1131, 1196, 1162,
           1178, 1159, 1153, 1174, 1162, 1128, 1240, 1268, 1154, 1302, 1325, 1343, 1393, 1440,
           1408, 1465, 1465]
DEPTH_T = [0, 0, 0, 1, 92, 94, 94, 92, 94, 96, 96, 96, 94, 90, 94, 92, 94, 92, 92, 92, 92, 90,
           98, 100, 94, 102, 106, 106, 110, 114, 110, 116, 116]


def ct_l(d):
    return DEPTH_L[d] if d < len(DEPTH_L) else 0


def ct_t(d):
    return DEPTH_T[d] if d < len(DEPTH_T) else 0


# ---- the specification-expression subset the counts use ---------------------------------------
TOKEN = re.compile(r'\s*(Σ|≠|≤|≥|//|\d+|[A-Za-z_][A-Za-z_0-9]*|[()\[\],.+\-*%^<>=])')


def tokenize(s):
    out, i = [], 0
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m:
            if s[i:].strip() == '':
                break
            raise ValueError(f'cannot tokenize at {s[i:i+30]!r}')
        out.append(m.group(1))
        i = m.end()
    return out


class P:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, x=None):
        tok = self.peek()
        if x is not None and tok != x:
            raise ValueError(f'expected {x!r}, got {tok!r} at {self.t[self.i:self.i+8]}')
        self.i += 1
        return tok

    def expr(self):
        if self.peek() == 'Σ':
            self.eat()
            v = self.eat()
            self.eat('<')
            bd = self.add()
            self.eat('.')
            return ('sum', v, bd, self.expr())
        if self.peek() == 'if':
            self.eat()
            l = self.add()
            op = self.eat()
            r = self.add()
            self.eat('then')
            a = self.expr_nobin()
            self.eat('else')
            b = self.expr_nobin()
            return ('ite', op, l, r, a, b)
        return self.add()

    def expr_nobin(self):
        return self.add()

    def add(self):
        e = self.mul()
        while self.peek() in ('+', '-'):
            op = self.eat()
            e = (op, e, self.mul())
        return e

    def mul(self):
        e = self.pow()
        while self.peek() in ('*', '//', '%'):
            op = self.eat()
            e = (op, e, self.pow())
        return e

    def pow(self):
        b = self.atom()
        if self.peek() == '^':
            self.eat()
            return ('^', b, self.pow())
        return b

    def atom(self):
        tok = self.eat()
        if tok == '(':
            e = self.expr()
            self.eat(')')
            return e
        if tok.isdigit():
            return ('lit', int(tok))
        if self.peek() == '(':
            self.eat('(')
            args = []
            if self.peek() != ')':
                args.append(self.expr())
                while self.peek() == ',':
                    self.eat()
                    args.append(self.expr())
            self.eat(')')
            if tok == 'max':
                return ('max', args[0], args[1])
            return ('app', tok, tuple(args))
        if self.peek() == '[':
            self.eat('[')
            i = self.expr()
            self.eat(']')
            return ('idx', tok, i)
        return ('var', tok)


def parse(s):
    p = P(tokenize(s))
    e = p.expr()
    if p.peek() is not None:
        raise ValueError(f'trailing tokens {p.t[p.i:p.i+8]}')
    return e


def read_block(path):
    lines = read_program(path).splitlines()
    i = next(k for k, l in enumerate(lines) if l.startswith('noise'))
    block = [lines[i][5:].strip()]
    for l in lines[i + 1:]:
        if l.startswith(' ') and l.strip():
            block.append(l.strip())
        else:
            break
    # rate lines carry a `:`; the counts are named lines `N_L = …`, `N_T = …`, `N_I = …`
    named = {}
    defs = {}
    for l in block:
        if ':' in l and not re.match(r'^\w+\(', l) and not l.startswith('N_'):
            continue
        if l.startswith(('N_L = ', 'N_T = ', 'N_I = ')):
            named[l[:3]] = l.split('=', 1)[1]
            continue
        head, body = l.split(' = ', 1)
        name, ps = head.split('(', 1)
        params = [x.strip() for x in ps.rstrip(')').split(',') if x.strip()]
        defs[name] = (params, parse(body))
    return parse(named['N_L']), parse(named['N_T']), defs


# ---- relevance: which parameters a count depends on ------------------------------------------
TABLES = ('T', 'Tbar', 'Tanf')   # Tanf: Gidney2025's lookup table (its unary QROM leaves)


def reads(e, defs, rel, table_mode):
    """Names whose value can change the count `e`."""
    k = e[0]
    if k == 'lit':
        return set()
    if k == 'var':
        return {e[1]}
    if k in ('+', '-', '*', '//', '%', '^', 'max'):
        return reads(e[1], defs, rel, table_mode) | reads(e[2], defs, rel, table_mode)
    if k == 'idx':
        if e[1] in TABLES and table_mode != 'exact':
            return set()          # a table bit is abstracted
        return reads(e[2], defs, rel, table_mode)
    if k == 'sum':
        return (reads(e[2], defs, rel, table_mode) |
                (reads(e[3], defs, rel, table_mode) - {e[1]}))
    if k == 'ite':
        return set().union(*(reads(x, defs, rel, table_mode) for x in e[2:]))
    if k == 'app':
        ps, _ = defs[e[1]]
        out = set()
        for p, a in zip(ps, e[2]):
            if p in rel[e[1]]:
                out |= reads(a, defs, rel, table_mode)
        return out
    raise ValueError(k)


def relevance(defs, table_mode):
    rel = {n: set() for n in defs}
    changed = True
    while changed:
        changed = False
        for n, (ps, body) in defs.items():
            r = reads(body, defs, rel, table_mode) & set(ps)
            if r != rel[n]:
                rel[n] = r
                changed = True
    return rel


def uses(e, v, defs, rel, table_mode):
    return v in reads(e, defs, rel, table_mode)


# ---- evaluation -------------------------------------------------------------------------------
class Ev:
    def __init__(self, defs, kind, table_mode, point):
        self.defs, self.kind, self.mode, self.point = defs, kind, table_mode, point
        self.rel = relevance(defs, table_mode)
        self.cache = {}

    def tabbit(self, e):
        """Is `e` a test of one table bit?"""
        return e[0] in ('%',) and e[1][0] == '//' and e[1][1][0] == 'idx' and e[1][1][1] in TABLES

    def ev(self, e, env):
        k = e[0]
        if k == 'lit':
            return e[1]
        if k == 'var':
            if e[1] in env:
                return env[e[1]]
            if e[1] in self.point:
                return self.point[e[1]]
            raise KeyError(f'no value for {e[1]}')
        if k == '+':
            return self.ev(e[1], env) + self.ev(e[2], env)
        if k == '-':
            return self.ev(e[1], env) - self.ev(e[2], env)
        if k == '*':
            return self.ev(e[1], env) * self.ev(e[2], env)
        if k == '//':
            b = self.ev(e[2], env)
            return 0 if b == 0 else self.ev(e[1], env) // b
        if k == '%':
            b = self.ev(e[2], env)
            return 0 if b == 0 else self.ev(e[1], env) % b
        if k == '^':
            return self.ev(e[1], env) ** self.ev(e[2], env)
        if k == 'max':
            return max(self.ev(e[1], env), self.ev(e[2], env))
        if k == 'idx':
            i = self.ev(e[2], env)
            if e[1] == 'synthBits':
                return ct_l(i)
            if e[1] == 'tSynth':
                return ct_t(i)
            if isinstance(self.point.get(e[1]), list):    # a table the point supplies (a prime list)
                return self.point[e[1]][i]
            raise KeyError(f'array {e[1]}')
        if k == 'ite':
            op, l, r, a, b = e[1:]
            if self.tabbit(l) or self.tabbit(r):
                if self.mode == 'ones':
                    return self.ev(a, env)
                return 0.5 * self.ev(a, env) + 0.5 * self.ev(b, env)
            x, y = self.ev(l, env), self.ev(r, env)
            c = {'=': x == y, '≠': x != y, '<': x < y, '>': x > y, '≤': x <= y, '≥': x >= y}[op]
            return self.ev(a if c else b, env)
        if k == 'sum':
            v, bd, body = e[1:]
            n = self.ev(bd, env)
            if n <= 0:
                return 0
            if not uses(body, v, self.defs, self.rel, self.mode):
                return n * self.ev(body, dict(env, **{v: 0}))
            return sum(self.ev(body, dict(env, **{v: j})) for j in range(n))
        if k == 'app':
            name, args = e[1], e[2]
            ps, body = self.defs[name]
            rel = self.rel[name]
            vals = {p: self.ev(a, env) for p, a in zip(ps, args) if p in rel}
            key = (name, tuple(sorted(vals.items())))
            if key not in self.cache:
                self.cache[key] = self.ev(body, {**{p: 0 for p in ps}, **vals})
            return self.cache[key]
        raise ValueError(k)


def main():
    path, point_path = sys.argv[1], sys.argv[2]
    args = sys.argv[3:]
    mode = args[args.index('--tables') + 1] if '--tables' in args else 'ones'
    pL = float(args[args.index('--pL') + 1]) if '--pL' in args else None
    pT = float(args[args.index('--pT') + 1]) if '--pT' in args else None
    pI = float(args[args.index('--pI') + 1]) if '--pI' in args else 0.0
    NI = float(args[args.index('--NI') + 1]) if '--NI' in args else 0.0
    point = json.load(open(point_path))
    nl, nt, defs = read_block(path)
    NL = Ev(defs, 'L', mode, point).ev(nl, {})
    NT = Ev(defs, 'T', mode, point).ev(nt, {})
    print(f'N_L = {NL:.6g}   N_T = {NT:.6g}   (tables: {mode})')
    if pL is not None and pT is not None:
        L = pL * NL + pT * NT + pI * NI
        print(f'L = pL N_L + pT N_T + pI N_I = {L:.4g}   (pL = {pL:g}, pT = {pT:g}, pI = {pI:g},'
              f' N_I = {NI:g}; outcome bound -L, trace-norm bound +2L)')


if __name__ == '__main__':
    main()
