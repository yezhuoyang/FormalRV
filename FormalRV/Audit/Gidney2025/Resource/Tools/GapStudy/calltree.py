"""Browse a .sysprog listing's schedule as a tree of timed items, evaluated at an inputs point.

Written for the Gidney2025 gap study (`../../Reports/GAP_ATTRIBUTION.md`); it reads any staged listing.

usage: python calltree.py LISTING INPUTS GADGET [--depth D] [--bind v=value ...] [--min-ns N]

GADGET is entered at the arguments of its first call found on the path from the program (searched
breadth-first through call sites, loop variables at 0 unless --bind gives them). Each item prints
[start, end) relative to its enclosing trip's origin, and its duration:
  call   the callee's declared span at the call's arguments;
  for    trips x pitch ('every') or the sum of the per-trip 'step' pitches;
  op     the statement's own start only (duration 0 here; primitive latencies are the VM's).
Loops are entered at their first trip (variable 0) unless --bind sets the variable.
Arithmetic is fast_span's (exact naturals).
"""
import re
import sys
import pathlib

ROOT = next(q for q in pathlib.Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study'))
import fast_span as F  # noqa: E402  (its parser and exact evaluator; this tool adds the body walk)

sys.setrecursionlimit(100000)


class Node:
    def __init__(self, kind, text, indent):
        self.kind, self.text, self.indent, self.kids = kind, text, indent, []


def read_gadgets(path, tables):
    gadgets, prog_lines, cur, in_prog = {}, [], None, False
    for line in F.read_program(path).splitlines():
        if line.startswith('table '):
            m = re.match(r'table (\w+) = \[(.*)\]', line.strip())
            tables[m.group(1)] = [int(x) for x in m.group(2).split(',') if x.strip()]
            cur = None
        elif line.startswith('gadget '):
            name = line[7:line.index('[')]
            m = re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$', line)
            formals = [f.strip() for f in m.group(1).split(',')] if m else []
            cur = gadgets[name] = {'formals': formals, 'span': m.group(2) if m else None, 'lines': []}
        elif line.startswith('program['):
            in_prog, cur = True, None
        elif line.startswith('spec ') or line.startswith('resource') or (line and not line.startswith(' ')):
            if not line.startswith(' '):
                cur = None if not in_prog else cur
        elif cur is not None:
            cur['lines'].append(line)
        elif in_prog:
            prog_lines.append(line)
    return gadgets, prog_lines


def tree(lines):
    root = Node('root', '', -1)
    stack = [root]
    for line in lines:
        if not line.strip():
            continue
        ind = len(line) - len(line.lstrip(' '))
        s = line.strip()
        if s.startswith('resource ') or s.startswith('resource{'):
            continue
        if s.startswith('for '):
            kind = 'for'
        elif s.startswith('when '):
            kind = 'when'
        elif s.startswith('case '):
            kind = 'case'
        elif re.match(r'^(\d+|skip|_):', s):
            kind = 'arm'
        elif re.search(r'\bcall \w+\(', s):
            kind = 'call'
        else:
            kind = 'op'
        n = Node(kind, s, ind)
        while stack[-1].indent >= ind:
            stack.pop()
        stack[-1].kids.append(n)
        if kind in ('for', 'when', 'case', 'arm'):
            stack.append(n)
    return root


FOR = re.compile(r'for (.+?) <= (\w+) < (.*) (step|every) (.*) ns:$')
AT = re.compile(r'^@(.*?) ns\s+(.*)$')
CALL = re.compile(r'call (\w+)\((.*)\)\s*$')


class Browser:
    def __init__(self, listing, inputs, binds):
        self.env, self.tables = F.read_inputs(inputs)
        self.gadgets, self.prog = read_gadgets(listing, self.tables)
        self.E = F.Evaluator(self.tables)
        self.binds = binds
        self.trees = {}
        self.cache = {}

    def ev(self, s, env):
        return self.E.ev(F.parse(s), env)

    def span(self, g, args):
        key = (g, tuple(args))
        if key not in self.cache:
            d = self.gadgets[g]
            self.cache[key] = self.ev(d['span'], {**self.env, **dict(zip(d['formals'], args))})
        return self.cache[key]

    def gtree(self, g):
        if g not in self.trees:
            self.trees[g] = tree(self.gadgets[g]['lines'])
        return self.trees[g]

    def find(self, target):
        """Breadth-first from the program to the first call of `target`; returns its argument values."""
        frontier = [(tree(self.prog), dict(self.env))]
        seen = set()
        while frontier:
            nxt = []
            for node, env in frontier:
                for kid in self._walk(node, env):
                    k, e = kid
                    m = CALL.search(k.text)
                    if not m or m.group(1) not in self.gadgets:
                        continue
                    g = m.group(1)
                    args = [self.ev(a, e) for a in F.split_args(m.group(2))]
                    if g == target:
                        return args
                    if g in seen:
                        continue
                    seen.add(g)
                    genv = {**self.env, **dict(zip(self.gadgets[g]['formals'], args))}
                    nxt.append((self.gtree(g), genv))
            frontier = nxt
        raise SystemExit(f'no call of {target} reachable')

    def _walk(self, node, env):
        for k in node.kids:
            if k.kind == 'for':
                m = FOR.match(k.text)
                var = m.group(2)
                e2 = dict(env)
                e2[var] = self.binds.get(var, self.ev(m.group(1), env))
                yield from self._walk(k, e2)
            elif k.kind in ('when', 'case', 'arm'):
                yield from self._walk(k, env)
            else:
                yield k, env

    def items(self, g, args):
        """The top-level items of one instance of `g`: (kind, name, start, duration, guarded), where
        `guarded` marks an item under a `when`. A loop's duration is its trips x pitch (or the sum
        of its steps); a loop's name is its variable and trip count."""
        d = self.gadgets[g]
        env = {**self.env, **dict(zip(d['formals'], args))}
        out = []

        def walk(node, guarded):
            for k in node.kids:
                if k.kind == 'for':
                    lo, var, hi, how, pitch = FOR.match(k.text).groups()
                    lo_v, hi_v = self.ev(lo, env), self.ev(hi, env)
                    n = max(hi_v - lo_v, 0)
                    if how == 'every':
                        tot = n * self.ev(pitch, {**env, var: lo_v})
                    else:
                        tot = sum(self.ev(pitch, {**env, var: v}) for v in range(lo_v, hi_v))
                    out.append(('for', f'{var}<{n}', None, tot, guarded))
                elif k.kind in ('when', 'case', 'arm'):
                    walk(k, guarded or k.kind == 'when')
                elif k.kind == 'call':
                    m = AT.match(k.text)
                    cm = CALL.search(k.text)
                    if cm.group(1) not in self.gadgets:
                        continue
                    a = [self.ev(x, env) for x in F.split_args(cm.group(2))]
                    out.append(('call', cm.group(1), self.ev(m.group(1), env) if m else 0,
                                self.span(cm.group(1), a), guarded))
        walk(self.gtree(g), False)
        return out

    def show(self, g, args, depth, min_ns, indent=0, label=None):
        d = self.gadgets[g]
        env = {**self.env, **dict(zip(d['formals'], args))}
        total = self.span(g, args)
        pad = '  ' * indent
        print(f'{pad}{label or g}: span {total:,} ns ({total / 1e6:,.3f} ms)  args '
              + ', '.join(f'{f}={a}' for f, a in zip(d['formals'], args) if not f.startswith('rv_')))
        self.block(self.gtree(g), env, depth, min_ns, indent + 1, total)

    def block(self, node, env, depth, min_ns, indent, parent):
        pad = '  ' * indent
        for k in node.kids:
            if k.kind == 'for':
                m = FOR.match(k.text)
                lo, var, hi, how, pitch = m.groups()
                lo_v, hi_v = self.ev(lo, env), self.ev(hi, env)
                n = max(hi_v - lo_v, 0)
                if how == 'every':
                    p0 = self.ev(pitch, {**env, var: lo_v})
                    tot = n * p0
                    desc = f'{n} x every {p0:,}'
                else:
                    tot = sum(self.ev(pitch, {**env, var: v}) for v in range(lo_v, hi_v)) if n <= 100000 else None
                    p0 = self.ev(pitch, {**env, var: lo_v}) if n else 0
                    desc = f'{n} trips, step(first) {p0:,}'
                if tot is not None and tot < min_ns:
                    continue
                share = f'{100 * tot / parent:6.2f}%' if tot is not None and parent else ''
                print(f'{pad}for {var}: {desc} = {tot if tot is None else f"{tot:,}"} ns {share}')
                if depth > 0:
                    e2 = {**env, var: self.binds.get(var, lo_v)}
                    self.block(k, e2, depth - 1, min_ns, indent + 1, p0)
            elif k.kind in ('when', 'case', 'arm'):
                print(f'{pad}{k.text[:100]}')
                self.block(k, env, depth, min_ns, indent + 1, parent)
            elif k.kind == 'call':
                m = AT.match(k.text)
                start = self.ev(m.group(1), env) if m else 0
                cm = CALL.search(k.text)
                g = cm.group(1)
                if g not in self.gadgets:
                    continue
                args = [self.ev(a, env) for a in F.split_args(cm.group(2))]
                sp = self.span(g, args)
                if sp < min_ns:
                    continue
                share = f'{100 * sp / parent:6.2f}%' if parent else ''
                if depth > 0:
                    print(f'{pad}@{start:,} -> {start + sp:,} {share}')
                    self.show(g, args, depth - 1, min_ns, indent, label=f'call {g}')
                else:
                    print(f'{pad}@{start:,} -> {start + sp:,} {share} call {g} span {sp:,}')


def main():
    argv = sys.argv[1:]
    depth, min_ns, binds, pos = 1, 0, {}, []
    i = 0
    while i < len(argv):
        if argv[i] == '--depth':
            depth = int(argv[i + 1]); i += 2
        elif argv[i] == '--min-ns':
            min_ns = int(argv[i + 1]); i += 2
        elif argv[i] == '--bind':
            k, v = argv[i + 1].split('='); binds[k] = int(v); i += 2
        else:
            pos.append(argv[i]); i += 1
    listing, inputs, target = pos
    b = Browser(listing, inputs, binds)
    args = b.find(target)
    b.show(target, args, depth, min_ns)


if __name__ == '__main__':
    main()
