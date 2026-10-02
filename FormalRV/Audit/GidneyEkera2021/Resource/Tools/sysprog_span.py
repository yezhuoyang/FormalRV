"""Evaluate a .sysprog's top-level schedule at an inputs point.

usage: python sysprog_span.py LISTING INPUTS [param=value ...]

Prints every program-level operation's start and, for calls, its callee's declared span
at the call's arguments; the program's end is the largest start + span.  Arithmetic is
the listing's: naturals, truncated `-`, floor `/`, `%`, `^`, `tablemax(t, n)` = max of
t[0..n), `Σ v < n . body`.
"""
import re, sys
import pathlib as _pathlib, sys as _sys
_sys.path.insert(0, str(next(q for q in _pathlib.Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())))
from scripts.program_sources import read_program

sys.setrecursionlimit(100000)

def tokenize(s):
    toks = []
    i = 0
    while i < len(s):
        c = s[i]
        if c.isspace(): i += 1; continue
        if c.isdigit():
            j = i
            while j < len(s) and s[j].isdigit(): j += 1
            toks.append(('num', int(s[i:j]))); i = j; continue
        if s.startswith('Σ', i): toks.append(('sum', 'Σ')); i += len('Σ'); continue
        if c.isalpha() or c == '_':
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] in "_'"): j += 1
            toks.append(('id', s[i:j])); i = j; continue
        if s.startswith('Σ', i): toks.append(('sum', 'Σ')); i += len('Σ'); continue
        toks.append(('op', c)); i += 1
    return toks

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
            return ('sum', v, n, body)
        return self.add()
    def add(self):
        e = self.mul()
        while self.peek()[1] in ('+', '-'):
            o = self.eat()[1]; e = (o, e, self.mul())
        return e
    def mul(self):
        e = self.pw()
        while self.peek()[1] in ('*', '/', '%'):
            o = self.eat()[1]; e = (o, e, self.pw())
        return e
    def pw(self):
        b = self.atom()
        if self.peek()[1] == '^':
            self.eat(); return ('^', b, self.pw())
        return b
    def atom(self):
        k = self.peek()
        if k[0] == 'num': self.eat(); return ('lit', k[1])
        if k[1] == '(':
            self.eat(); e = self.expr(); self.eat(')'); return e
        if k[0] == 'sum': return self.expr()
        if k[0] == 'id':
            self.eat(); name = k[1]
            if name == 'tablemax' and self.peek()[1] == '(':
                self.eat('('); t = self.eat()[1]; self.eat(','); n = self.expr(); self.eat(')')
                return ('tmax', t, n)
            if self.peek()[1] == '[':
                self.eat('['); i = self.expr(); self.eat(']'); return ('arr', name, i)
            return ('var', name)
        raise SyntaxError(f'unexpected {k}')

_parsed = {}
def parse(s):
    # memoized: parse trees live for the whole run, so id()-keyed memos stay valid
    if s in _parsed: return _parsed[s]
    p = Parser(tokenize(s)); e = p.expr()
    if p.peek()[0] != 'eof': raise SyntaxError(f'trailing {p.peek()} in {s[:80]}')
    _parsed[s] = e
    return e

_fv = {}
def freevars(e):
    r = _fv.get(id(e))
    if r is not None: return r
    k = e[0]
    if k == 'lit': r = frozenset()
    elif k == 'var': r = frozenset([e[1]])
    elif k == 'arr': r = freevars(e[2])
    elif k == 'tmax': r = freevars(e[2])
    elif k == 'sum': r = freevars(e[2]) | (freevars(e[3]) - {e[1]})
    else: r = freevars(e[1]) | freevars(e[2])
    _fv[id(e)] = r
    return r

_atoms = {}
def key_atoms(e):
    # the maximal subexpressions of a sum that do not mention its binder (literals aside):
    # the sum's value is a function of their values
    r = _atoms.get(id(e))
    if r is not None: return r
    out = []
    def walk(x, bound):
        if x[0] == 'lit': return
        if not (freevars(x) & bound): out.append(x); return
        if x[0] == 'var': return
        if x[0] in ('arr', 'tmax'): walk(x[2], bound); return
        if x[0] == 'sum': walk(x[2], bound); walk(x[3], bound | {x[1]}); return
        walk(x[1], bound); walk(x[2], bound)
    walk(e[2], frozenset()); walk(e[3], frozenset([e[1]]))
    _atoms[id(e)] = out
    return out

_size = {}
def size(e):
    r = _size.get(id(e))
    if r is not None: return r
    k = e[0]
    if k in ('lit', 'var'): r = 1
    elif k in ('arr', 'tmax'): r = 1 + size(e[2])
    elif k == 'sum': r = 1 + size(e[2]) + size(e[3])
    else: r = 1 + size(e[1]) + size(e[2])
    _size[id(e)] = r
    return r

_memo = {}
_pmemo = {}
def ev(e, env, tables):
    k = e[0]
    if k != 'sum' and k not in ('lit', 'var') and size(e) > 24:
        # a large expression: memoized on the values of its free variables
        key = (id(e), tuple(env.get(v) for v in sorted(freevars(e))))
        r = _pmemo.get(key)
        if r is None:
            r = ev_plain(e, env, tables); _pmemo[key] = r
        return r
    if k == 'sum':
        key = (id(e), tuple(ev(a, env, tables) for a in key_atoms(e)))
        r = _memo.get(key)
        if r is None:
            r = ev_sum(e, env, tables); _memo[key] = r
        return r
    return ev_plain(e, env, tables)

def ev_sum(e, env, tables):
    n = ev(e[2], env, tables); tot = 0
    v = e[1]; had = v in env; old = env.get(v)
    for w in range(n):
        env[v] = w; tot += ev(e[3], env, tables)
    if had: env[v] = old
    else: env.pop(v, None)
    return tot

def ev_plain(e, env, tables):
    k = e[0]
    if k == 'lit': return e[1]
    if k == 'var':
        if e[1] not in env: raise KeyError(e[1])
        return env[e[1]]
    if k == 'arr':
        i = ev(e[2], env, tables); return tables[e[1]][i]
    if k == 'tmax':
        n = ev(e[2], env, tables); t = tables[e[1]]
        return max(t[:n]) if n > 0 else 0
    if k == 'sum':
        n = ev(e[2], env, tables); tot = 0
        v = e[1]; had = v in env; old = env.get(v)
        for w in range(n):
            env[v] = w; tot += ev(e[3], env, tables)
        if had: env[v] = old
        else: env.pop(v, None)
        return tot
    a = ev(e[1], env, tables); b = ev(e[2], env, tables)
    if k == '+': return a + b
    if k == '-': return max(0, a - b)
    if k == '*': return a * b
    if k == '/': return a // b if b else 0
    if k == '%': return a % b if b else 0
    if k == '^': return a ** b
    raise ValueError(k)

def split_args(s):
    out, depth, cur = [], 0, ''
    for c in s:
        if c in '([': depth += 1
        if c in ')]': depth -= 1
        if c == ',' and depth == 0: out.append(cur.strip()); cur = ''
        else: cur += c
    if cur.strip(): out.append(cur.strip())
    return out


def terms_of(e):
    if e[0] == '+': return terms_of(e[1]) + terms_of(e[2])
    return [e]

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

def expand_terms(t, depth=0):
    """Additive terms of `t`, with sums and (small) products expanded over the terms inside them."""
    if depth > 10: return [t]
    if t[0] == '+': return [y for x in terms_of(t) for y in expand_terms(x, depth + 1)]
    if t[0] == 'sum': return [('sum', t[1], t[2], b) for b in expand_terms(t[3], depth + 1)]
    if t[0] == '*':
        la = expand_terms(t[1], depth + 1); lb = expand_terms(t[2], depth + 1)
        if len(la) * len(lb) <= 4096: return [('*', a, b) for a in la for b in lb]
    return [t]

def main():
    listing, inputs = sys.argv[1], sys.argv[2]
    env, tables = read_inputs(inputs, sys.argv[3:])
    gadgets, prog = read_listing(listing, tables)
    end = 0
    for line in prog:
        m = re.match(r'\s*@(.*?) ns\s+(.*)$', line)
        start = ev(parse(m.group(1)), env, tables)
        rest = m.group(2)
        span = 0
        cm = re.match(r'call (\w+)\((.*)\)\s*$', rest)
        if cm and cm.group(1) in gadgets:
            formals, sp = gadgets[cm.group(1)]
            args = [ev(parse(a), env, tables) for a in split_args(cm.group(2))]
            if len(args) == len(formals):
                span = ev(parse(sp), dict(zip(formals, args)), tables)
            else:
                span = None
            label = 'call ' + cm.group(1)
        else:
            label = rest.split()[0]
        print(f'{start:>26,} ns  +{span if span is not None else "?":>26,} ns  {label}' if span is not None
              else f'{start:>26,} ns  +{"?":>26}  {label}')
        if span is not None: end = max(end, start + span)
    print(f'program end: {end:,} ns = {end/3.6e12:.3f} h = {end/8.64e13:.3f} d')


if __name__ == '__main__':
    main()
