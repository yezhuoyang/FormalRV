"""Static admission of a machine point: idle feasibility, classical-memory static terms, runtime floors.

usage: python admission.py MACHINE LISTING INPUTS [options]

  MACHINE   a machine file (`machine { ... }` and the `spec factory*` contracts)
  LISTING   a .sysprog stage (folder or single file; read through scripts/program_sources.py)
  INPUTS    the execution inputs (`name=value`, literal tables, `name=bound[extent,lo,hi]`)

  --qec STAGE            the .qec stage the listing was compiled from: its `codes:` block gives the
                         code distance d (the default decoder window)
  --distance D           the code distance, when no --qec is given
  --table NAME=stored    charge a declared table as stored (default: generated, not charged)
  --retained EXPR        records retained to the end, an expression over the inputs (default 0:
                         a .sysprog has no way to declare a program output)
  --magic KIND=N         use N requests of |KIND> instead of walking the listing (say where N is from
                         with --magic-source TEXT)
  --paper-script PATH    add the paper-side section from this copy of estimate_costs.py
  --compiled-ns N        the compiled run time, for the ratio against the floors
  --json                 print the result as JSON instead of Markdown

Nothing is compiled and no VM runs.  Everything printed is a closed form in the machine line, the
listing's contracts (`spec maintenance`, the round helper's contract), the program header's data
extent and the listing's loop structure, all evaluated at INPUTS.

Two kinds of idle row, kept apart:
  necessary at the listing's round cadence
              the physical or time-average load of the maintained blocks when every block runs one
              round per compiled round length R0.  Capacity below it means no schedule at that cadence
              keeps the data alive (rounds may be staggered down to the average, not below).  It does
              NOT mean that no schedule exists: a longer cadence lowers every rate load.
  contract    the model's whole-run reservation: every block charged its round's peak for the whole
              run (`spec maintenance`, the VM's rule).  Capacity below it means the VM refuses.

The floor (section 3) is the split-cadence floor: the factories run at their declared latency and the
maintained data at any cadence s x R0 with s >= s_min, the smallest cadence at which every service keeps
up with the maintained blocks.  It is a lower bound on every schedule of the model.  The common-cadence
figure (every round of the machine, factories included, stretched to one cadence s x R0) is printed
beside it under its premise: it bounds only the schedules that keep one common cadence.  Only a
failure no cadence can repair (qubits, a zero capacity) is reported as "no run".
"""
import argparse, json, math, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import span_expr as X                      # a copy of limits/fast_span.py: parser and exact evaluator
from span_expr import read_program

sys.setrecursionlimit(100000)

US, H, DAY = 1e-6, 3600.0, 86400.0
BITS_PER_GB = 8e9                           # 1 GB = 8e9 bits; 1 GB/s = 8,000 bits/us
ONE_QUBIT = {'H', 'S', 'X', 'Y', 'Z', 'Sdg', 'T', 'Tdg'}
TWO_QUBIT = {'CNOT', 'CX', 'CZ', 'SWAP'}
# the contracts a request of each state kind may use, in order (the compiler's `factory_for`);
# a kind not listed uses `spec factory`.  An AutoCCZ request has no fallback: the compiler refuses.
FACTORY_OF = {'CCZ': ('factory_ccz', 'factory'), 'AutoCCZ': ('factory_autoccz',)}
NEC = "necessary at the listing's round cadence"


class AdmissionError(Exception):
    pass


class SymbolicField(AdmissionError):
    pass


# ------------------------------------------------------------------------------------- reading

def parse_resource(line):
    """`resource { a: 1 total, b: 2 bits/us }` or `machine { ... }` -> ({a: 1, b: 2}, {a: 'total', ...}).
    A field whose value is not an integer literal (`qubits: n total`) raises SymbolicField."""
    body = line[line.index('{') + 1:line.rindex('}')]
    vals, units = {}, {}
    for e in split_args(body):
        if ':' not in e:
            continue
        k, v = e.split(':', 1)
        parts = v.split()
        try:
            vals[k.strip()] = int(parts[0])
        except (ValueError, IndexError):
            raise SymbolicField(f'field `{k.strip()}` is not an integer literal: `{v.strip()}`')
        if len(parts) > 2:
            raise SymbolicField(f'field `{k.strip()}` is not an integer literal: `{v.strip()}`')
        units[k.strip()] = parts[1] if len(parts) > 1 else ''
    return vals, units


def read_machine(path):
    """(machine fields, their units, {spec name: resource fields}) of a machine file."""
    m, units, specs, name = None, {}, {}, None
    for i, line in enumerate(pathlib.Path(path).read_text(encoding='utf-8').splitlines()):
        s = line.strip()
        try:
            if s.startswith('machine {'):
                m, units = parse_resource(s)
            elif s.startswith('spec '):
                name = s[5:].rstrip(':').strip()
            elif s.startswith('resource {') and name:
                specs[name] = parse_resource(s)[0]
                name = None
        except SymbolicField as e:
            raise AdmissionError(f'{path}:{i + 1}: {e}')
    if m is None:
        raise AdmissionError(f'{path}: no `machine {{ ... }}` line')
    return m, units, specs


BOUND = re.compile(r'(\w+)=bound\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\s*$')


def read_inputs(path):
    """(scalars, literal tables, {name: (extent, lo, hi)} of the bound[...] declarations)."""
    env, tables = X.read_inputs(path)
    bounds = {}
    for line in open(path, encoding='utf-8'):
        m = BOUND.match(line.strip())
        if m:
            bounds[m.group(1)] = (int(m.group(2)), int(m.group(3)), int(m.group(4)))
    return env, tables, bounds


def read_distance(qec_path, block_qubits):
    """d of the `Name [[n,k,d]]` code declaration whose n is the maintained block's size."""
    found = []
    for line in read_program(qec_path).splitlines():
        m = re.match(r'\s*(\w+)\s*\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]', line)
        if m:
            found.append((m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))))
    for name, n, k, d in found:
        if n == block_qubits:
            return d, f'code declaration `{name} [[{n},{k},{d}]]`'
    return None, None


# ------------------------------------------------------------------------------------- the listing

class Magic:
    __slots__ = ('kind',)

    def __init__(self, kind): self.kind = kind


class Call:
    __slots__ = ('name', 'args', 'line', 'rel', 'ctrl')

    def __init__(self, name, args, line): self.name, self.args, self.line, self.rel, self.ctrl = name, args, line, (), frozenset()


class For:
    __slots__ = ('var', 'lo', 'hi', 'body', 'ctrl', 'body_ctrl', 'live')

    def __init__(self, var, lo, hi):
        self.var, self.lo, self.hi, self.body = var, lo, hi, []
        self.ctrl, self.body_ctrl, self.live = frozenset(), frozenset(), False


class Case:
    __slots__ = ('sel', 'arms', 'ctrl', 'live')

    def __init__(self, sel): self.sel, self.arms, self.ctrl, self.live = sel, [], frozenset(), False


class Guard:                                 # `when`, `else:` or an unrecognised block
    __slots__ = ('what', 'body', 'ctrl', 'live')

    def __init__(self, what): self.what, self.body, self.ctrl, self.live = what, [], frozenset(), False


# a loop header; the pitch (`every 5 ns`, `step 1 µs`) is optional and not read
FOR = re.compile(r'for (.*?) <= ([^\W\d][\w\']*) < (.*?)(?:\s+(?:every|step)\s+\S.*?)?:\s*$')
CALL_HEAD = re.compile(r'@\S.*?\s+call ([^\W\d][\w\']*)\(')
MAGIC = re.compile(r'request_magic\s+state=\|(\w+)>')


def parse_call(s):
    """(name, argument text, trailing text) of a timed `call NAME(args) [annotation]` line, or None.
    The argument list is closed by its matching parenthesis, so `call g(a, f(b)) under F` reads."""
    m = CALL_HEAD.search(s)
    if not m:
        return None
    depth, i = 1, m.end()
    while i < len(s) and depth:
        c = s[i]
        if c in '([':
            depth += 1
        elif c in ')]':
            depth -= 1
        i += 1
    if depth:
        return None
    return m.group(1), s[m.end():i - 1], s[i:].strip()
GADGET = re.compile(r'gadget\s+([^\s\[(:]+)')
FORMALS = re.compile(r'\]\(([^()]*)\)(?: spans |:\s*$)')
DELIM = re.compile(r'[()\[\],]')


def split_args(s):
    """Top-level comma split (parentheses and brackets nest); scans delimiters only."""
    out, depth, start = [], 0, 0
    for m in DELIM.finditer(s):
        c = m.group()
        if c in '([':
            depth += 1
        elif c in ')]':
            depth -= 1
        elif depth == 0:
            out.append(s[start:m.start()].strip()); start = m.end()
    last = s[start:].strip()
    if last:
        out.append(last)
    return out


class Listing:
    """What the calculator reads of a .sysprog: machine line, contracts, tables, the program header's
    extents, and the control skeleton (loops, cases, guards, calls, magic requests) of every unit."""

    def __init__(self, path, contracts_only=False):
        self.path = str(path)
        self.contracts_only = contracts_only
        self.machine = None
        self.specs = {}
        self.tables = {}
        self.formals = {}
        self.bodies = {}
        self.span_lines = {}
        self.extents = {}
        self.data_extent = {}
        self.unknown_blocks = []
        self.symbolic_specs = {}          # spec name -> the reason its resource line was not read
        self.annotated_calls = []         # line numbers of calls with text after the argument list
        self.unread_calls = []            # line numbers of `call` lines that could not be read
        self.unread_magic = []            # line numbers of `request_magic` lines without `state=|K>`
        self.lines = read_program(path).split('\n')
        self._scan()

    def scan_notes(self):
        """Notes on lines the skeleton skipped or read only in part (never silent)."""
        out = []
        for what, lines in (('call line(s) with text after the argument list (read as plain calls; the text is ignored)',
                             self.annotated_calls),
                            ('`call` line(s) that could not be read (counted as no magic: the floors stay lower '
                             'bounds but may be weaker)', self.unread_calls),
                            ('`request_magic` line(s) without `state=|KIND>` (not counted: the floors stay lower '
                             'bounds but may be weaker)', self.unread_magic)):
            if lines:
                out.append(f'{len(lines)} {what}; first at line {lines[0]}')
        if self.symbolic_specs:
            names = sorted(self.symbolic_specs)
            out.append(f'{len(names)} spec(s) with a symbolic resource field not read: ' + ', '.join(names[:5])
                       + (' ...' if len(names) > 5 else ''))
        return out

    def _scan(self):
        lines = self.lines
        spec, unit, stack, start = None, None, None, None
        for i, line in enumerate(lines):
            c0 = line[:1]
            if c0 not in (' ', '\t', ''):
                if unit is not None:
                    self.span_lines[unit] = (start, i)
                unit, stack = None, None
                if line.startswith('spec '):
                    spec = line[5:].strip().rstrip(':').strip()
                elif line.startswith('machine {'):
                    try:
                        self.machine = parse_resource(line)[0]
                    except SymbolicField as e:
                        raise AdmissionError(f'{self.path}:{i + 1}: machine line: {e}')
                elif line.startswith('table '):
                    m = re.match(r'table (\w+) = \[(.*)\]', line.strip())
                    self.tables[m.group(1)] = [int(x) for x in m.group(2).split(',') if x.strip()]
                elif line.startswith('gadget ') and self.contracts_only:
                    break
                elif line.startswith('gadget '):
                    unit = GADGET.match(line).group(1)
                    m = FORMALS.search(line)
                    self.formals[unit] = [f.strip() for f in m.group(1).split(',') if f.strip()] if m else []
                    m = re.search(r'\[data: ([^,\]]*)[,\]]', line)
                    self.data_extent[unit] = m.group(1).strip() if m else None
                    self.bodies[unit] = []
                    stack, start = [(0, self.bodies[unit])], i + 1
                elif line.startswith('program['):
                    unit = '<program>'
                    depth, j = 1, len('program[')
                    while j < len(line) and depth:          # the bracket that closes `program[`
                        depth += {'[': 1, ']': -1}.get(line[j], 0)
                        j += 1
                    for part in split_args(line[len('program['):j - 1]):
                        if ':' not in part:
                            raise AdmissionError(f'{self.path}:{i + 1}: unreadable program header field `{part}`')
                        k, v = part.split(':', 1)
                        self.extents[k.strip()] = v.strip()
                    self.formals[unit] = []
                    self.bodies[unit] = []
                    stack, start = [(0, self.bodies[unit])], i + 1
                continue
            if stack is None:
                if spec is not None and 'resource {' in line:
                    try:
                        self.specs[spec] = parse_resource(line)[0]
                    except SymbolicField as e:
                        self.symbolic_specs[spec] = str(e)
                    spec = None
                continue
            s = line.lstrip()
            if not s:
                continue
            node = None
            if s[0] == '@':
                if 'request_magic' in s:
                    m = MAGIC.search(s)
                    if m:
                        node = Magic(m.group(1))
                    else:
                        self.unread_magic.append(i + 1)
                elif ' call ' in s:
                    c = parse_call(s)
                    if c:
                        node = Call(c[0], c[1], i + 1)
                        if c[2]:
                            self.annotated_calls.append(i + 1)
                    else:
                        self.unread_calls.append(i + 1)
                if node is None:
                    continue
            elif s.startswith('for '):
                m = FOR.match(s)
                if not m:
                    raise AdmissionError(f'{self.path}:{i + 1}: unreadable loop header')
                node = For(m.group(2), m.group(1), m.group(3))
            elif s.startswith('case '):
                node = Case(s[5:].rstrip().rstrip(':'))
            elif s.startswith('when '):
                node = Guard('when')
            elif s.startswith('else'):
                node = Guard('else')
            elif re.match(r'\d+:\s*$', s):
                node = ('arm', int(s.split(':')[0]), [])
            elif s.rstrip().endswith(':'):
                node = Guard('unknown')
                self.unknown_blocks.append(i + 1)
            else:
                continue
            ind = len(line) - len(s)
            while len(stack) > 1 and stack[-1][0] >= ind:
                stack.pop()
            parent = stack[-1][1]
            if isinstance(node, tuple):
                if not isinstance(parent, Case):
                    raise AdmissionError(f'{self.path}:{i + 1}: a case arm outside a case')
                parent.arms.append((node[1], node[2]))
                stack.append((ind, node[2]))
                continue
            if isinstance(parent, Case):
                raise AdmissionError(f'{self.path}:{i + 1}: a statement directly under a case')
            parent.append(node)
            if isinstance(node, (For, Guard)):
                stack.append((ind, node.body))
            elif isinstance(node, Case):
                stack.append((ind, node))
        if unit is not None:
            self.span_lines[unit] = (start, len(lines))

    def opcodes(self, gadget):
        """Opcode counts of a flat gadget body (None when the body has a loop, a case or a guard)."""
        if gadget not in self.span_lines:
            return None
        a, b = self.span_lines[gadget]
        ops = {}
        for line in self.lines[a:b]:
            s = line.lstrip()
            if not s:
                continue
            if s[0] != '@':
                return None
            m = re.match(r'@\S.* ns\s+(\w+)', s)
            if m:
                ops[m.group(1)] = ops.get(m.group(1), 0) + 1
        return ops


# ------------------------------------------------------------------------------------- counting magic

class Cnt:
    """Requests per kind: `lo` holds for every run (guarded bodies and table-dependent trips not
    taken), `hi` has every guard taken; `unk` = the upper count is not known."""
    __slots__ = ('lo', 'hi', 'unk')

    def __init__(self, lo=None, hi=None, unk=False):
        self.lo, self.hi, self.unk = lo or {}, hi or {}, unk

    def add(self, o, n=1, nhi=None):
        if nhi is None:
            nhi = n
        for k, v in o.lo.items():
            if v and n:
                self.lo[k] = self.lo.get(k, 0) + v * n
        for k, v in o.hi.items():
            if v and nhi:
                self.hi[k] = self.hi.get(k, 0) + v * nhi
        self.unk = self.unk or o.unk
        return self

    def minus(self, o):
        r = Cnt(unk=self.unk)
        for k, v in self.lo.items():
            if v - o.lo.get(k, 0):
                r.lo[k] = v - o.lo.get(k, 0)
        for k, v in self.hi.items():
            if v - o.hi.get(k, 0):
                r.hi[k] = v - o.hi.get(k, 0)
        return r

    def as_dict(self):
        kinds = sorted(set(self.lo) | set(self.hi))
        return {k: {'min': self.lo.get(k, 0), 'max': None if self.unk else self.hi.get(k, 0)} for k in kinds}


class NotAffine(Exception):
    pass


class MagicWalk:
    """Counts `request_magic` executions of a listing at an inputs point, exactly, from the loop
    structure.  A gadget is evaluated once per distinct value of the formals its control flow reads."""

    def __init__(self, listing, env, tables):
        self.L = listing
        self.genv = dict(env)
        self.E = X.Evaluator({**tables, **listing.tables})
        self.memo = {}
        self.prefix = {}
        self.undefined = set()
        self._analyse()

    # -- static analysis: which units reach a magic request, and which formals steer the count
    def _has(self, body, has):
        for nd in body:
            if isinstance(nd, Magic):
                return True
            if isinstance(nd, Call):
                if has.get(nd.name):
                    return True
            elif isinstance(nd, Case):
                if any(self._has(b, has) for _, b in nd.arms):
                    return True
            elif self._has(nd.body, has):
                return True
        return False

    def _fv(self, text):
        return X.freevars(X.parse(text))

    def _ctrl(self, body, rel):
        out = set()
        for nd in body:
            if isinstance(nd, Magic):
                continue
            if isinstance(nd, Call):
                c = set()
                if self.has.get(nd.name):
                    if isinstance(nd.args, str):
                        nd.args = split_args(nd.args)
                    if len(nd.args) != len(self.L.formals[nd.name]):
                        raise AdmissionError(f'{self.L.path}:{nd.line}: call of {nd.name} with {len(nd.args)} '
                                             f'arguments, {len(self.L.formals[nd.name])} formals')
                    nd.rel = rel[nd.name]
                    for p in nd.rel:
                        c |= self._fv(nd.args[p])
                nd.ctrl = frozenset(c)
            elif isinstance(nd, For):
                nd.live = self._has(nd.body, self.has)
                if nd.live:
                    nd.body_ctrl = frozenset(self._ctrl(nd.body, rel))
                    nd.ctrl = frozenset(self._fv(nd.lo) | self._fv(nd.hi) | (nd.body_ctrl - {nd.var}))
                else:
                    nd.ctrl = frozenset()
            elif isinstance(nd, Case):
                nd.live = any(self._has(b, self.has) for _, b in nd.arms)
                if nd.live:
                    c = set(self._fv(nd.sel))
                    for _, b in nd.arms:
                        c |= self._ctrl(b, rel)
                    nd.ctrl = frozenset(c)
                else:
                    nd.ctrl = frozenset()
            else:
                nd.live = self._has(nd.body, self.has)
                nd.ctrl = frozenset(self._ctrl(nd.body, rel)) if nd.live else frozenset()
            out |= nd.ctrl
        return out

    def _analyse(self):
        L = self.L
        has = {g: False for g in L.bodies}
        changed = True
        while changed:
            changed = False
            for g, body in L.bodies.items():
                if not has[g] and self._has(body, has):
                    has[g] = changed = True
        self.has = has
        rel = {g: () for g in L.bodies}
        changed = True
        while changed:
            changed = False
            for g, body in L.bodies.items():
                if not has[g]:
                    continue
                c = self._ctrl(body, rel)
                r = tuple(i for i, f in enumerate(L.formals[g]) if f in c)
                if r != rel[g]:
                    rel[g] = r; changed = True
        self.rel = rel
        for g, body in L.bodies.items():
            if has[g]:
                self._ctrl(body, rel)

    # -- evaluation
    def ev(self, text, env):
        try:
            return self.E.ev(X.parse(text), env)
        except (KeyError, IndexError, TypeError):
            return None

    def gadget(self, name, vals):
        key = (name, vals)
        r = self.memo.get(key)
        if r is None:
            env = dict(self.genv)
            formals = self.L.formals[name]
            for p, v in zip(self.rel[name], vals):
                env[formals[p]] = v
            r = self.block(self.L.bodies[name], env)
            self.memo[key] = r
        return r

    def call(self, nd, env):
        return self.gadget(nd.name, tuple(self.ev(nd.args[p], env) for p in nd.rel))

    def block(self, body, env):
        tot = Cnt()
        i = 0
        while i < len(body):
            nd = body[i]; i += 1
            if isinstance(nd, Magic):
                tot.lo[nd.kind] = tot.lo.get(nd.kind, 0) + 1
                tot.hi[nd.kind] = tot.hi.get(nd.kind, 0) + 1
            elif isinstance(nd, Call):
                if self.has.get(nd.name):
                    tot.add(self.call(nd, env))
                elif nd.name not in self.L.bodies:
                    self.undefined.add(nd.name)
            elif isinstance(nd, For):
                if nd.live:
                    tot.add(self.loop(nd, env))
            elif isinstance(nd, Case):
                if not nd.live:
                    continue
                sel = self.ev(nd.sel, env)
                if sel is None:
                    tot.add(self.either([self.block(b, env) for _, b in nd.arms] + [Cnt()]))
                else:
                    for v, b in nd.arms:
                        if v == sel:
                            tot.add(self.block(b, env))
            else:
                paired = nd.what == 'when' and i < len(body) and isinstance(body[i], Guard) and body[i].what == 'else'
                c = self.block(nd.body, env) if nd.live else Cnt()
                if paired:
                    other = self.block(body[i].body, env) if body[i].live else Cnt()
                    tot.add(self.either([c, other])); i += 1
                elif nd.live:
                    tot.add(Cnt(hi=dict(c.hi), unk=c.unk or nd.what == 'unknown'))
        return tot

    @staticmethod
    def either(cs):
        """One of several bodies runs: least and greatest count per kind."""
        r = Cnt(unk=any(c.unk for c in cs))
        for k in set().union(*[set(c.lo) | set(c.hi) for c in cs]):
            lo = min(c.lo.get(k, 0) for c in cs)
            hi = max(c.hi.get(k, 0) for c in cs)
            if lo:
                r.lo[k] = lo
            if hi:
                r.hi[k] = hi
        return r

    def affine(self, e, v, env):
        """(value, slope in v) of e under untruncated integer arithmetic at env."""
        if v not in X.freevars(e):
            return self.E.ev(e, env), 0
        k = e[0]
        if k == 'var':
            return env[v], 1
        if k == '+':
            a, b = self.affine(e[1], v, env), self.affine(e[2], v, env)
            return a[0] + b[0], a[1] + b[1]
        if k == '-':
            a, b = self.affine(e[1], v, env), self.affine(e[2], v, env)
            if a[0] - b[0] < 0:
                raise NotAffine
            return a[0] - b[0], a[1] - b[1]
        if k == '*':
            for c, x in ((e[1], e[2]), (e[2], e[1])):
                if v not in X.freevars(c):
                    cv = self.E.ev(c, env)
                    a = self.affine(x, v, env)
                    return cv * a[0], cv * a[1]
        raise NotAffine

    def range_sum(self, nd, pos, vals, a_lo, a_hi):
        """Sum over a in [a_lo, a_hi] of the callee's count with its argument `pos` = a."""
        key = (nd.name, pos, vals)
        P = self.prefix.get(key)
        if P is None:
            P = self.prefix[key] = [Cnt()]
        while len(P) <= a_hi + 1:
            a = len(P) - 1
            args = vals[:pos] + (a,) + vals[pos + 1:]
            P.append(Cnt(dict(P[-1].lo), dict(P[-1].hi), P[-1].unk).add(self.gadget(nd.name, args)))
        return P[a_hi + 1].minus(P[a_lo])

    def loop(self, nd, env):
        lo, hi = self.ev(nd.lo, env), self.ev(nd.hi, env)
        v = nd.var
        had, old = v in env, env.get(v)
        try:
            if lo is None or hi is None:
                # the trip count reads a value the inputs do not give (a table entry, a record)
                env[v] = None
                c = self.block(nd.body, env)
                e = X.parse(nd.hi)
                if lo == 0 and e[0] == '%' and e[2][0] == 'lit':
                    return Cnt().add(c, 0, e[2][1] - 1)
                return Cnt(unk=True)
            n = hi - lo
            if n <= 0:
                return Cnt()
            if v not in nd.body_ctrl:
                return Cnt().add(self.block(nd.body, env), n)
            tot = Cnt()
            rest = []
            for b in nd.body:
                if isinstance(b, Magic) or v not in b.ctrl:
                    rest.append(b)
            if rest:
                env[v] = lo
                tot.add(self.block(rest, env), n)
            for b in nd.body:
                if isinstance(b, Magic) or v not in b.ctrl:
                    continue
                if isinstance(b, Call) and self.fast_call(b, v, lo, hi, env, tot):
                    continue
                memo = {}
                names = sorted(b.ctrl)
                for w in range(lo, hi):
                    env[v] = w
                    key = tuple(env.get(x, self.genv.get(x)) for x in names)
                    c = memo.get(key)
                    if c is None:
                        c = memo[key] = self.block([b], env)
                    tot.add(c)
            return tot
        finally:
            if had:
                env[v] = old
            else:
                env.pop(v, None)

    def fast_call(self, b, v, lo, hi, env, tot):
        """A call whose only v-dependent steering argument is affine in v with slope +-1 or 0 and is
        never truncated on the range: its sum over the trips is a difference of prefix sums."""
        dep = [p for p in b.rel if v in self._fv(b.args[p])]
        if len(dep) != 1:
            return False
        e = X.parse(b.args[dep[0]])
        try:
            env[v] = lo
            a0, s0 = self.affine(e, v, env)
            vals = tuple(None if p == dep[0] else self.ev(b.args[p], env) for p in b.rel)
            env[v] = hi - 1
            a1, s1 = self.affine(e, v, env)
        except (NotAffine, KeyError, IndexError, TypeError):
            return False
        if s0 != s1 or s0 not in (-1, 0, 1) or a1 != a0 + s0 * (hi - 1 - lo) or min(a0, a1) < 0:
            return False
        pos = b.rel.index(dep[0])
        if s0 == 0:
            tot.add(self.gadget(b.name, vals[:pos] + (a0,) + vals[pos + 1:]), hi - lo)
        else:
            tot.add(self.range_sum(b, pos, vals, min(a0, a1), max(a0, a1)))
        return True

    def program(self):
        """(total, [(label, count)] for each top-level statement that reaches a magic request)."""
        env = dict(self.genv)
        tot, parts = Cnt(), []
        for nd in self.L.bodies.get('<program>', []):
            c = self.block([nd], env)
            if c.lo or c.hi or c.unk:
                label = f'call {nd.name}' if isinstance(nd, Call) else type(nd).__name__.lower()
                parts.append((label, c))
            tot.add(c)
        return tot, parts


# ------------------------------------------------------------------------------------- the calculation

def rate(count, duration_ns):
    """ceil(1000 * count / duration): units per microsecond (the compiler's `rate`)."""
    return -(-1000 * count // duration_ns)


def _keep_up(R0, services, fixed):
    """Per service, the smallest cadence at which the maintained blocks alone fit (inf: none does)."""
    keep = {}
    for k, (I, cap, V) in services.items():
        keep[k] = R0 if I <= cap else (math.inf if cap <= 0 else R0 * I / cap)
    for k, (I, cap, V) in fixed.items():
        keep[k] = R0 if I <= cap else math.inf
    return keep


def _starved(services, fixed):
    """Services that leave no capacity at all for a positive factory volume: no schedule completes
    inside the factory contract, at any cadence (also guards the division by a zero capacity)."""
    return ([k for k, (I, cap, V) in services.items() if V > 0 and cap <= 0]
            + [k for k, (I, cap, V) in fixed.items() if V > 0 and cap - I <= 0])


def split_cadence(R0, services, flat, fixed=None, hard=None):
    """THE floor: the split-cadence rule.  The factories run at their declared latency; the maintained
    data runs at any cadence R = s x R0 with s >= s_min (rounds of the data only are stretched).

    services  {name: (idle, capacity, volume_s)}: a rate service.  `idle` is the maintained blocks'
              load at R0 and falls as idle / s; `volume_s` is the factories' volume (unit x s) at their
              declared latency, which the data's cadence does not change.
    flat      {name: floor_s}: floors that do not depend on the data's cadence (the factory floor, the
              qubit floor of the factories' workspace).
    fixed     {name: (idle, capacity, volume_s)}: services with no cadence dependence.
    hard      {name: True}: a check no cadence repairs (qubits); any True gives "no run".

    The floor at s is  F(s) = max(A, max_k V_k / (cap_k - I_k / s))  with A the flat and fixed floors.
    Every rate term falls in s, so the least F over s >= s_min, s_min = max(1, max_k I_k / cap_k), is
    the limit  max(A, max_k V_k / cap_k).  It is a lower bound on every schedule: any schedule runs its
    data at some average cadence s >= s_min and takes at least F(s).  The value is attained from the
    smallest s at which every rate term is at most it; when a rate term with I_k > 0 equals the limit,
    it is approached as the data's cadence grows, not attained.
    Returns per-service keep-up cadences, s_min, the floor, the binding term and the data cadence."""
    fixed, hard = fixed or {}, hard or {}
    inf = math.inf
    keep = _keep_up(R0, services, fixed)
    blocked = sorted(set([k for k, v in hard.items() if v] + [k for k, r in keep.items() if r == inf]
                         + _starved(services, fixed)))
    out = {'rule': 'split', 'R0_ns': R0, 'keep_up_cadence_ns': keep, 'hard': dict(hard), 'blocked_by': blocked}
    at1 = dict(flat)
    for k, (I, cap, V) in list(services.items()) + list(fixed.items()):
        at1[k] = 0.0 if not V else (inf if cap - I <= 0 else V / (cap - I))
    k1 = max(at1, key=lambda x: (at1[x], x in flat)) if at1 else None
    out.update({'floor_s_at_listing_cadence': at1[k1] if k1 else 0.0, 'binding_at_listing_cadence': k1})
    if blocked:
        out.update({'s_min': None, 'cadence_min_ns': None, 'floor_s': inf, 'terms': {},
                    'binding': ', '.join(blocked) + ' (no cadence helps)', 'attained': False,
                    's_attained': None, 'data_cadence_ns': None})
        return out
    s_min = max([1.0] + [I / cap for (I, cap, V) in services.values() if I > cap])
    terms = dict(flat)
    terms.update({k: (V / (cap - I) if V else 0.0) for k, (I, cap, V) in fixed.items()})
    terms.update({k: (V / cap if V else 0.0) for k, (I, cap, V) in services.items()})
    F = max(terms.values(), default=0.0)
    s_att, attained = s_min, True
    for k, (I, cap, V) in services.items():
        if not V or not I:
            continue
        free_needed = cap - V / F                  # F >= V / cap > 0 here
        if free_needed <= 1e-9 * cap:              # this term is the limit itself (up to rounding)
            attained = False
        else:
            s_att = max(s_att, I / free_needed)
    k = max(terms, key=lambda x: (terms[x], x not in services)) if terms else None
    out.update({'s_min': s_min, 'cadence_min_ns': R0 * s_min, 'floor_s': F, 'terms': terms,
                'binding': k or 'nothing', 'attained': attained, 's_attained': s_att if attained else None,
                'data_cadence_ns': R0 * s_att if attained else None})
    return out


COMMON_PREMISE = ('premise: every round of the machine, factories included, runs at one common cadence s x R0; '
                  'it bounds only the schedules that keep that premise, not every schedule')


def common_cadence(R0, services, scaled, fixed=None, hard=None):
    """A labelled figure, not THE floor: every round of the machine runs at one cadence R = s x R0, s >= 1.

    services  {name: (idle, capacity, volume_s)}: a rate service.  `idle` is the maintained blocks'
              load at R0 and falls as idle / s; `volume_s` is the magic-state volume (unit x s), which
              a stretch leaves unchanged (the same work over a longer time).  A service whose idle load
              does not scale with the cadence is given in `fixed` instead.
    scaled    {name: floor_s at s = 1}: floors that grow as s (a distillation is a fixed number of
              rounds: the factory floor, and the qubit floor through the factory's latency).
    fixed     {name: (idle, capacity, volume_s)}: services with no cadence dependence.
    hard      {name: True}: a check no cadence repairs (qubits); any True gives "no run".

    The floor at s is  F(s) = max(a s, c, max_k V_k / (cap_k - I_k / s))  with a = max(scaled) and c
    the fixed floors.  The rate terms fall in s and a s rises, so the least F over s >= s_min, with
    s_min = max(1, max_k I_k / cap_k), is at  s* = max(s_min, max_k (V_k + a I_k) / (a cap_k)),
    where a s meets the binding rate term: F(s*) = (V_k + a I_k) / cap_k when s* > s_min.
    The premise fixes a distillation at a number of rounds, which the machine does not declare (it
    declares a latency in ns), and forbids running the data slower than the factories; so the figure is
    not monotone in the machine and is not a lower bound on every schedule (split_cadence is).
    Returns per-service keep-up cadences, s_min, s*, the floor at s = 1 and the least figure."""
    fixed, hard = fixed or {}, hard or {}
    inf = math.inf
    keep = _keep_up(R0, services, fixed)
    blocked = sorted(set([k for k, v in hard.items() if v] + [k for k, r in keep.items() if r == inf]
                         + _starved(services, fixed)))
    a = max(scaled.values(), default=0.0)

    def rate_floor(I, cap, V, s):
        if not V:
            return 0.0
        free = cap - I / s
        return inf if free <= 0 else V / free

    def floor_at(s):
        terms = {k: f * s for k, f in scaled.items()}
        terms.update({k: rate_floor(I, cap, V, s) for k, (I, cap, V) in services.items()})
        terms.update({k: rate_floor(I, cap, V, 1.0) for k, (I, cap, V) in fixed.items()})
        k = max(terms, key=lambda x: terms[x]) if terms else None
        return (terms[k] if k else 0.0), k, terms

    at1, bind1, _ = floor_at(1.0)
    out = {'rule': 'common', 'premise': COMMON_PREMISE, 'R0_ns': R0, 'keep_up_cadence_ns': keep, 'hard': dict(hard), 'floor_s_at_listing_cadence': at1,
           'binding_at_listing_cadence': bind1, 'blocked_by': blocked}
    if blocked:
        out.update({'s_min': None, 'cadence_min_ns': None, 's_star': None, 'cadence_ns': None,
                    'floor_s': inf, 'binding': ', '.join(blocked) + ' (no cadence helps)'})
        return out
    s_min = max([1.0] + [I / cap for (I, cap, V) in services.values() if I > cap])
    s_star, cross = s_min, None
    if a == inf:
        s_star = s_min
    elif a > 0:
        for k, (I, cap, V) in services.items():
            if V and (V + a * I) / (a * cap) > s_star:
                s_star, cross = (V + a * I) / (a * cap), k
    else:
        # no term grows with s: the least floor is the limit s -> infinity, not attained
        lim = max([0.0] + [V / cap for (I, cap, V) in services.values() if V]
                  + [rate_floor(I, cap, V, 1.0) for (I, cap, V) in fixed.values()])
        out.update({'s_min': s_min, 'cadence_min_ns': R0 * s_min, 's_star': None, 'cadence_ns': None,
                    'floor_s': lim, 'binding': 'limit of a long cadence'})
        return out
    f, k, terms = floor_at(s_star)
    if cross is not None:
        grow = max(scaled, key=lambda x: scaled[x])
        k = f'{grow} = {cross}'               # the rising and the falling term meet at s*
        f = max(f, a * s_star)
    out.update({'s_min': s_min, 'cadence_min_ns': R0 * s_min, 's_star': s_star, 'cadence_ns': R0 * s_star,
                'floor_s': f, 'binding': k})
    return out


def row(service, kind, demand, capacity, unit, rule, charged=True):
    ratio = None if not demand else capacity / demand
    return {'service': service, 'kind': kind, 'demand': demand, 'capacity': capacity, 'unit': unit,
            'ratio': ratio, 'verdict': 'OK' if capacity >= demand else 'NO', 'charged_by_model': charged,
            'rule': rule}


def formula_contract(m, base_maint, base_round):
    """The maintenance and round contracts on a machine for which no listing exists, from another
    listing's contracts: counts carried over, rates and the round rebuilt from the machine's times.
    INFERRED (checked against every listing that does exist by tests/test_admission.py)."""
    mq = base_maint['measure_qubits']
    rq = base_round['qubits']
    rnd = m['reset_ns'] + m['route_latency_ns'] + m['gate1q_ns'] + 5 * m['gate2q_ns'] + m['measure_ns']
    maint = dict(base_maint)
    maint.update({'classical_data_bandwidth': mq * rate(1, m['measure_ns']),
                  'ancilla_bandwidth': rate(mq, m['reset_ns']), 'round': rnd})
    rnd_spec = dict(base_round)
    rnd_spec.update({'runtime': rnd, 'classical_data_bandwidth': maint['classical_data_bandwidth'],
                     'ancilla_bandwidth': maint['ancilla_bandwidth'],
                     'qubit_routing_bandwidth': rate(rq, m['route_latency_ns'])})
    return maint, rnd_spec


TIME_FIELDS = ('gate1q_ns', 'gate2q_ns', 'measure_ns', 'reset_ns', 'route_latency_ns')
# idle row service -> the machine field the common-cadence rule stretches
ROW_FIELD = {'parallel gates': 'max_parallel_gates', 'decoders': 'decoders',
             'classical bandwidth': 'classical_data_bandwidth', 'ancilla bandwidth': 'ancilla_bandwidth',
             'qubits': 'qubits'}


def find_round_spec(L, maint):
    """The round helper's contract: the spec with the maintenance round's span on block + measure qubits."""
    want = (maint['block_qubits'] + maint['measure_qubits'], maint['round'])
    names = [n for n, s in L.specs.items() if (s.get('qubits'), s.get('runtime')) == want and n in L.bodies]
    on_data = [n for n in names if L.data_extent.get(n) not in (None, '0')]
    return (on_data or names or [None])[0]


def factory_spec(kind, fspecs):
    for name in FACTORY_OF.get(kind, ('factory',)):
        if name in fspecs:
            return name
    return None


def admit(machine_path, listing, inputs_path, qec=None, distance=None, stored=(), retained=None,
          magic=None, magic_source=None, compiled_ns=None, walk=None):
    """The whole calculation as one JSON-ready dict.  `listing` is a path or a Listing; `walk` may
    carry the magic counts of a listing compiled from the same .qec (the counts do not read the machine)."""
    m, units, fspecs = read_machine(machine_path)
    L = listing if isinstance(listing, Listing) else Listing(listing)
    env, tables, bounds = read_inputs(inputs_path)
    notes = L.scan_notes()
    res = {'machine_file': str(machine_path), 'listing': L.path, 'inputs': str(inputs_path), 'notes': notes}

    # ---- the per-block contract
    if 'maintenance' in L.symbolic_specs:
        raise AdmissionError(f"{L.path}: `spec maintenance`: {L.symbolic_specs['maintenance']}")
    if 'maintenance' not in L.specs:
        raise AdmissionError(f'{L.path}: no `spec maintenance`: the listing declares no maintained blocks')
    maint = L.specs['maintenance']
    round_name = find_round_spec(L, maint)
    if round_name is None:
        raise AdmissionError(f'{L.path}: no round helper contract matches `spec maintenance`'
                             + (f' ({len(L.symbolic_specs)} spec(s) with symbolic fields were not read)'
                                if L.symbolic_specs else ''))
    rspec = L.specs[round_name]
    source = 'listing'
    if L.machine is not None:
        diff = sorted(k for k in set(m) | set(L.machine) if m.get(k) != L.machine.get(k))
        if any(k in TIME_FIELDS for k in diff):
            maint, rspec = formula_contract(m, maint, rspec)
            source = ('formula (INFERRED): the listing was compiled for other primitive times ('
                      + ', '.join(k for k in diff if k in TIME_FIELDS) + ')')
        elif diff:
            source = 'listing compiled for a machine with the same primitive times (differs in ' + ', '.join(diff) + ')'
    bq, mq, rnd = maint['block_qubits'], maint['measure_qubits'], maint['round']

    # ---- the block count
    E = X.Evaluator({**tables, **L.tables})
    if 'data' not in L.extents:
        raise AdmissionError(f'{L.path}: no program header with a data extent')
    data_qubits = E.ev(X.parse(L.extents['data']), dict(env))
    blocks = data_qubits // bq
    if data_qubits % bq:
        notes.append(f'the data extent {data_qubits} is not a multiple of block_qubits {bq}; blocks rounded down')

    # ---- magic requests
    if magic:
        counts = {k: {'min': v, 'max': v} for k, v in magic.items()}
        magic_src = magic_source or 'supplied with --magic'
        parts = []
    else:
        if walk is None:
            w = MagicWalk(L, env, tables)
            tot, pp = w.program()
            walk = {'counts': tot.as_dict(), 'parts': [{'statement': a, 'counts': c.as_dict()} for a, c in pp],
                    'undefined': sorted(w.undefined), 'unknown_blocks': list(L.unknown_blocks)}
        counts, parts = walk['counts'], walk['parts']
        magic_src = "the listing's loop structure evaluated at the inputs (every request_magic counted once per execution)"
        if walk['undefined']:
            notes.append('calls of units the listing does not define (counted as no magic): ' + ', '.join(walk['undefined']))
        if walk['unknown_blocks']:
            notes.append(f"{len(walk['unknown_blocks'])} unrecognised block(s) counted as not taken (first at line {walk['unknown_blocks'][0]})")
    res['_walk'] = walk

    # ---- 1. idle feasibility
    stream = blocks * mq * 1000 / rnd                              # bits/us and resets/us, physical
    rows = []
    rows.append(row('parallel gates', 'contract', blocks * maint['gates'], m['max_parallel_gates'], 'gates in flight',
                    'blocks x maintenance.gates (the round\'s peak, held for the whole run)'))
    ops = L.opcodes(round_name)
    gate_ns = None
    if ops is not None:
        known = {o: c for o, c in ops.items() if o in ONE_QUBIT or o in TWO_QUBIT}
        gate_ns = sum(c * (m['gate1q_ns'] if o in ONE_QUBIT else m['gate2q_ns']) for o, c in known.items())
        rows.append(row('parallel gates', NEC, blocks * gate_ns / rnd, m['max_parallel_gates'], 'gates in flight',
                        'blocks x (round gate-time ' + ' + '.join(f'{c} {o}' for o, c in sorted(known.items()))
                        + ') / round: the time average'))
    rows.append(row('decoders (count)', 'contract', blocks * maint['decoders'], m['decoders'], 'decoders',
                    'blocks x maintenance.decoders (one decoder per block, whatever its bandwidth)'))
    if 'decoder_bandwidth' in m:
        rows.append(row('decoder throughput', NEC, stream, m['decoders'] * m['decoder_bandwidth'], 'bits/us',
                        'blocks x measure_qubits x 1000 / round_ns against decoders x decoder_bandwidth'))
    rows.append(row('classical bandwidth (physical rate)', NEC, stream, m['classical_data_bandwidth'], 'bits/us',
                    'blocks x measure_qubits x 1000 / round_ns'))
    rows.append(row('classical bandwidth (contract rate)', 'contract', blocks * maint['classical_data_bandwidth'],
                    m['classical_data_bandwidth'], 'bits/us', 'blocks x maintenance.classical_data_bandwidth'))
    rows.append(row('ancilla bandwidth (physical rate)', NEC, stream, m['ancilla_bandwidth'], 'qubits/us',
                    'blocks x measure_qubits resets per round'))
    rows.append(row('ancilla bandwidth (contract rate)', 'contract', blocks * maint['ancilla_bandwidth'],
                    m['ancilla_bandwidth'], 'qubits/us', 'blocks x maintenance.ancilla_bandwidth'))
    rows.append(row('routing, if rounds were routed (average)', 'not charged', blocks * rspec['qubits'] * 1000 / rnd,
                    m['qubit_routing_bandwidth'], 'qubits/us',
                    'blocks x round qubits x 1000 / round_ns; not charged by the model', charged=False))
    rows.append(row('routing, if rounds were routed (contract peak)', 'not charged',
                    blocks * rspec['qubit_routing_bandwidth'], m['qubit_routing_bandwidth'], 'qubits/us',
                    f'blocks x {round_name}.qubit_routing_bandwidth; not charged by the model', charged=False))
    kinds = [k for k, c in counts.items() if c['min'] > 0]
    fac = {k: factory_spec(k, fspecs) for k in counts}
    missing = [k for k in kinds if fac[k] is None]
    if missing:
        notes.append('no factory contract in the machine file for: ' + ', '.join(
            f'|{k}> (wants ' + ' or '.join(f'`spec {n}`' for n in FACTORY_OF.get(k, ('factory',))) + ')' for k in missing)
            + '; the compiler refuses this machine, and these requests are left out of every per-service floor')
    work = max([fspecs[fac[k]]['workspace_qubits'] for k in kinds if fac[k]], default=0)
    # one factory of one kind at a time: its workspace and its output together (check U2)
    one_fac = max([fspecs[fac[k]]['workspace_qubits'] + fspecs[fac[k]].get('output_qubits', 0)
                   for k in kinds if fac[k]], default=0)
    held = blocks * (bq + mq)
    rows.append(row('qubits (one factory)', NEC, held + one_fac, m['qubits'], 'qubits',
                    'blocks x (block_qubits + measure_qubits) + max over requested kinds of (workspace + output)'))
    rows.append(row('qubits (factories declared)', 'declared', held + m.get('factories', 0) * work, m['qubits'], 'qubits',
                    'blocks x (block_qubits + measure_qubits) + factories x the largest requested factory\'s workspace'))
    by = {}
    for r in rows:
        if r['charged_by_model']:
            name = r['service'].split(' (')[0]
            name = {'decoder throughput': 'decoders', 'decoders': 'decoders'}.get(name, name)
            by.setdefault(name, {})[r['kind']] = by.get(name, {}).get(r['kind'], True) and r['verdict'] == 'OK'
    fails_nec = sorted(s for s, d in by.items() if d.get(NEC) is False)
    fails_con = sorted(s for s, d in by.items() if d.get('contract') is False and d.get(NEC) is not False)
    fits = None if not work else max(0, (m['qubits'] - held) // work)
    res['idle'] = {
        'blocks': blocks, 'data_qubits': data_qubits, 'contract_source': source, 'round_helper': round_name,
        'per_block': {'block_qubits': bq, 'measure_qubits': mq, 'round_ns': rnd, 'gates': maint['gates'],
                      'decoders': maint['decoders'], 'classical_contract_bits_per_us': maint['classical_data_bandwidth'],
                      'ancilla_contract_qubits_per_us': maint['ancilla_bandwidth'],
                      'stream_bits_per_us': mq * 1000 / rnd, 'gate_ns_per_round': gate_ns,
                      'round_opcodes': ops},
        'stream_bits_per_us': stream, 'rows': rows,
        'fails_necessary': fails_nec, 'fails_contract_only': fails_con,
        'declared_factories_fit': by.get('qubits', {}).get('declared', True), 'factories_that_fit_beside_the_data': fits,
        'verdict': 'NO' if fails_nec else ('NO (contract)' if fails_con else 'OK')}

    # ---- 2. classical memory, static terms
    if 'decoder_window_rounds' in m:
        window, wsrc = m['decoder_window_rounds'], 'machine field decoder_window_rounds'
    else:
        d, dsrc = (distance, '--distance') if distance is not None else (None, None)
        if d is None and qec is not None:
            d, dsrc = read_distance(qec, bq)
        if d is None:
            raise AdmissionError('the decoder window needs the code distance: the machine has no '
                                 'decoder_window_rounds; give --qec STAGE or --distance D')
        window, wsrc = d, f'default: d = {d} rounds ({dsrc})'
    buf = blocks * mq * window
    tabs = []
    for name, (extent, lo, hi) in sorted(bounds.items()):
        width = max(1, hi.bit_length())
        how = 'stored' if name in stored else 'generated'
        tabs.append({'table': name, 'extent': extent, 'word_bits': width, 'bits': extent * width,
                     'storage': how, 'charged_bits': extent * width if how == 'stored' else 0})
    unknown_tables = sorted(set(stored) - set(bounds))
    if unknown_tables:
        raise AdmissionError('--table names no bound[...] declaration of the inputs: ' + ', '.join(unknown_tables))
    kept = 0
    if retained:
        kept = E.ev(X.parse(retained), dict(env))
    frame_lo, frame_hi = 2 * held, 2 * m['qubits']
    stored_bits = sum(t['charged_bits'] for t in tabs)
    static_lo = buf + frame_lo + kept + stored_bits
    static_hi = buf + frame_hi + kept + stored_bits
    cap = m.get('classical_memory')
    mem = {'window_rounds': window, 'window_source': wsrc, 'syndrome_buffer_bits': buf,
           'pauli_frame_bits_min': frame_lo, 'pauli_frame_bits_cap': frame_hi,
           'retained_record_bits': kept, 'retained_source': retained or 'none declared',
           'tables': tabs, 'stored_table_bits': stored_bits, 'declared_table_bits': sum(t['bits'] for t in tabs),
           'static_bits_min': static_lo, 'static_bits_with_frame_cap': static_hi,
           'capacity_bits': cap, 'not_included': 'peaks of the active schedule (live records, undecoded syndrome of merges, '
                                                 'factory buffers): they need a VM walk'}
    if cap is None:
        mem['verdict'] = 'no classical_memory declared: nothing to compare'
    elif static_lo > cap:
        mem['verdict'] = 'NO'
    else:
        mem['verdict'] = 'static terms fit (not an admission: active peaks are not included)'
    drain = min(m['classical_data_bandwidth'], m['decoders'] * m['decoder_bandwidth']) if 'decoder_bandwidth' in m \
        else m['classical_data_bandwidth']
    mem['idle_stream_bits_per_us'] = stream
    mem['idle_drain_bits_per_us'] = drain
    if drain < stream:
        mem['backlog_premises'] = ('INFERRED: at the listing\'s round cadence; one buffer pool holds all undrained '
                                   'syndrome; it drains first-in first-out at the drain rate; the static terms are '
                                   'resident from the start. A cadence of at least '
                                   f'{rnd * stream / drain:,.1f} ns brings the stream down to the drain')
        mem['backlog'] = ('the idle stream exceeds the drain: at this cadence no finite memory completes a feed-forward run'
                          + ('' if cap is None or cap <= static_lo else
                             f'; the buffer overflows no later than {(cap - static_lo) / (stream - drain) * US:.3g} s after start'))
        if cap is not None and cap > static_lo:
            mem['overflow_no_later_than_s'] = (cap - static_lo) / (stream - drain) * US
    res['memory'] = mem

    # ---- 3. runtime floors
    Lm = m['magic_state_latency_ns']
    F = m.get('factories', 0)
    fl = {'magic_counts': counts, 'magic_source': magic_src, 'by_statement': parts, 'factories': F,
          'magic_state_latency_ns': Lm, 'factory_spec': fac}
    n_total = sum(counts[k]['min'] for k in kinds)
    fl['requests_min'] = n_total
    fl['factory_floor_s'] = None if not F else n_total * Lm * 1e-9 / F
    if not F and n_total:
        fl['factory_floor_s'] = math.inf
    svc = []
    # without decoder_bandwidth the data's decoder load is not determined: blocks x maintenance.decoders
    # is a contract count, never a necessary load (check R2); it is counted as 0, a lower bound
    idle_nec = {'max_parallel_gates': None if gate_ns is None else blocks * gate_ns / rnd,
                'decoders': stream / m['decoder_bandwidth'] if 'decoder_bandwidth' in m else 0.0,
                'classical_data_bandwidth': stream, 'ancilla_bandwidth': stream, 'qubit_routing_bandwidth': 0,
                'qubits': held}
    idle_con = {'max_parallel_gates': blocks * maint['gates'], 'decoders': blocks * maint['decoders'],
                'classical_data_bandwidth': blocks * maint['classical_data_bandwidth'],
                'ancilla_bandwidth': blocks * maint['ancilla_bandwidth'], 'qubit_routing_bandwidth': 0,
                'qubits': held}
    for s, field in (('max_parallel_gates', 'gates'), ('decoders', 'decoders'),
                     ('classical_data_bandwidth', 'classical_data_bandwidth'),
                     ('ancilla_bandwidth', None), ('qubit_routing_bandwidth', 'qubit_routing_bandwidth'),
                     ('qubits', 'workspace_qubits')):
        vol = 0
        for k in kinds:
            if not fac[k]:
                continue
            f = fspecs[fac[k]]
            dem = rate(f['workspace_qubits'], Lm) if field is None else f.get(field, 0)
            vol += counts[k]['min'] * Lm * dem
        ent = {'service': s, 'capacity': m[s], 'volume_unit_ns': vol}
        if s == 'decoders' and 'decoder_bandwidth' not in m:
            ent['idle_necessary_note'] = ('not determined (the machine has no decoder_bandwidth): counted as 0, '
                                          'so the floor stays a lower bound; the decoder count is a contract row only')
        for tag, idle in (('necessary', idle_nec[s]), ('contract', idle_con[s])):
            if idle is None:
                ent[f'floor_s_idle_{tag}'] = None
                continue
            free = m[s] - idle
            ent[f'free_{tag}'] = free
            ent[f'floor_s_idle_{tag}'] = 0.0 if not vol else (math.inf if free <= 0 else vol * 1e-9 / free)
        svc.append(ent)
    fl['services'] = svc
    finite = [fl['factory_floor_s'] or 0.0] + [e['floor_s_idle_necessary'] or 0.0 for e in svc]
    fl['floor_s_listing_cadence'] = max(finite)
    fl['floor_binding_listing_cadence'] = 'factories' if fl['floor_s_listing_cadence'] == (fl['factory_floor_s'] or 0.0) else \
        next(e['service'] for e in svc if (e['floor_s_idle_necessary'] or 0.0) == fl['floor_s_listing_cadence'])
    fl['floor_s_vm_rule'] = max([fl['factory_floor_s'] or 0.0] + [e['floor_s_idle_contract'] or 0.0 for e in svc])

    # ---- the floor: the split-cadence rule (factories at their declared latency, the data at any
    # cadence it keeps up at); the same rule the comparison section applies to another design.  The
    # common-cadence figure is kept beside it under its premise.
    by_s = {e['service']: e for e in svc}
    rate_svc, fixed_svc = {}, {}
    for s in ('max_parallel_gates', 'decoders', 'classical_data_bandwidth', 'ancilla_bandwidth'):
        I = idle_nec[s] or 0.0
        triple = (I, m[s], by_s[s]['volume_unit_ns'] * 1e-9)
        if s == 'decoders' and 'decoder_bandwidth' not in m:
            fixed_svc[s] = triple                  # load not determined (0): no cadence dependence (check R2)
        else:
            rate_svc[s] = triple
    fixed_svc['qubit_routing_bandwidth'] = (0.0, m['qubit_routing_bandwidth'],
                                            by_s['qubit_routing_bandwidth']['volume_unit_ns'] * 1e-9)
    flat = {'factories': fl['factory_floor_s'] or 0.0}
    qf = by_s['qubits']['floor_s_idle_necessary']
    if qf is not None:
        flat['qubits'] = qf
    hard = {'qubits': by.get('qubits', {}).get(NEC) is False}
    cad = split_cadence(rnd, rate_svc, flat, fixed_svc, hard)
    com = common_cadence(rnd, rate_svc, flat, fixed_svc, hard)
    fl['cadence'] = cad
    fl['floor_s'] = cad['floor_s']
    fl['floor_binding'] = cad['binding']
    fl['common_cadence'] = com
    fl['common_cadence_figure_s'] = com['floor_s']
    if compiled_ns:
        fl['compiled_s'] = compiled_ns * 1e-9
        # a schedule built at a cadence the machine cannot sustain is not a run time: no ratio
        fl['compiled_is_run_time'] = not res['idle']['fails_necessary']
        fl['compiled_over_floor'] = (None if not fl['compiled_is_run_time'] or not fl['floor_s'] or fl['floor_s'] == math.inf
                                     else compiled_ns * 1e-9 / fl['floor_s'])
    res['floors'] = fl

    # ---- the idle verdict, with the cadence at which each failing service keeps up
    idle = res['idle']
    keep = {}
    for s in idle['fails_necessary']:
        f = ROW_FIELD.get(s)
        keep[s] = cad['keep_up_cadence_ns'].get(f, math.inf) if f else math.inf
    idle['keep_up_cadence_ns'] = keep
    data_blocked = sorted(s for s, r in keep.items() if r == math.inf)
    if not idle['fails_necessary']:
        idle['verdict'] = 'NO (contract)' if idle['fails_contract_only'] else 'OK'
    elif data_blocked:
        idle['verdict'] = 'NO (no cadence helps: ' + ', '.join(data_blocked) + ')'
    else:
        need = max([rnd] + [r for r in cad['keep_up_cadence_ns'].values() if r != math.inf])
        idle['verdict'] = f"NO at the listing's round cadence; the data keeps up at >= {need:,.1f} ns"
    return res


# ------------------------------------------------------------------------------------- printing

def num(x):
    if x is None:
        return ''
    if isinstance(x, float) and x == math.inf:
        return 'inf'
    if isinstance(x, int) or abs(x) >= 1000:
        return f'{x:,.0f}'
    return f'{x:,.4g}'


def dur(sec):
    if sec is None:
        return ''
    if sec == math.inf:
        return 'no run'
    if sec < 1e-3:
        return f'{sec * 1e6:.1f} us'
    if sec < 1:
        return f'{sec * 1e3:.1f} ms'
    if sec < 2 * H:
        return f'{sec:,.0f} s'
    if sec < 3 * DAY:
        return f'{sec / H:.2f} h'
    if sec < 3 * 365 * DAY:
        return f'{sec / DAY:.1f} d'
    return f'{sec / DAY / 365:.1f} y'


def size(bits):
    if bits < 8e6:
        return f'{bits:,.0f} bits'
    for unit, b in (('MB', 8e6), ('GB', 8e9), ('TB', 8e12), ('PB', 8e15)):
        if bits < 1000 * b or unit == 'PB':
            return f'{bits:,.0f} bits = {bits / b:,.1f} {unit}'


def table(head, rows):
    out = ['| ' + ' | '.join(head) + ' |', '|' + '|'.join('---' for _ in head) + '|']
    out += ['| ' + ' | '.join(str(x) for x in r) + ' |' for r in rows]
    return '\n'.join(out) + '\n'


SPLIT_RULE = (
    "Floor (split-cadence rule; the comparison section applies the same rule to the other design): the factories "
    "run at their declared latency, and the maintained data runs at any cadence s x R0 with s >= s_min, the "
    "smallest cadence at which every service keeps up with the maintained blocks. Idle rate loads fall as 1/s; the "
    "factories' volumes and the factory and qubit floors do not change. The least floor over every data cadence is "
    "max(factory floor, qubit floor, routing, max over services of factory volume / capacity), a lower bound on "
    "every schedule of the model. Premise, shared by both designs: the error per round does not grow with a longer "
    "cadence.")
COMMON_RULE = (
    "Common-cadence figure (" + COMMON_PREMISE + "): every round, maintained blocks and factories alike, at s x R0 "
    "with s >= 1; a distillation is then a fixed number of rounds, so the factory and qubit floors grow as s. "
    "It is printed for comparison only and is never smaller than the floor.")


def lc_dur(sec):
    return 'not sustained at this cadence' if sec == math.inf else dur(sec)


def vm_dur(sec):
    return 'VM refuses' if sec == math.inf else dur(sec)


def keep_txt(ns):
    return 'none (no cadence helps)' if ns == math.inf else f'{ns:,.1f} ns'


def keep_phrase(ns):
    return 'no cadence helps' if ns == math.inf else f'keeps up at >= {ns:,.1f} ns'


def split_txt(cad):
    """One line for THE floor (split-cadence rule)."""
    if cad['blocked_by']:
        return f"no run ({cad['binding']})"
    where = (f"attained from a data cadence of {cad['data_cadence_ns']:,.1f} ns" if cad['attained']
             else 'approached as the data cadence grows')
    return f"{dur(cad['floor_s'])} (binding: {cad['binding']}; {where})"


def common_txt(com, premise=True):
    """One line for the common-cadence figure, with its premise unless the text around it gives it."""
    tail = f'; {COMMON_PREMISE}' if premise else ''
    if com['blocked_by']:
        return f"no run ({com['binding']}{tail})"
    at = f" at {com['cadence_ns']:,.1f} ns (s* = {com['s_star']:.4f})" if com.get('cadence_ns') is not None else ''
    return f"{dur(com['floor_s'])}{at} (binding: {com['binding']}{tail})"


def markdown(res, paper=None):
    o = []
    idle, mem, fl = res['idle'], res['memory'], res['floors']
    pb = idle['per_block']
    o.append('# Static admission\n')
    o.append(f"- machine: `{res['machine_file']}`\n- listing: `{res['listing']}`\n- inputs: `{res['inputs']}`\n")
    for n_ in res['notes']:
        o.append(f'- note: {n_}')
    o.append('\n## 1. Idle feasibility of the maintained data blocks\n')
    o.append(f"Blocks: {idle['blocks']:,} = program header data extent {idle['data_qubits']:,} / block_qubits {pb['block_qubits']}. "
             f"Per block, from `spec maintenance` and the round helper `{idle['round_helper']}` ({idle['contract_source']}): "
             f"{pb['measure_qubits']} measure qubits, round {pb['round_ns']:,} ns, {pb['gates']} gates at peak, "
             f"{pb['decoders']} decoder(s), contract classical {pb['classical_contract_bits_per_us']:,} bits/us, "
             f"contract ancilla {pb['ancilla_contract_qubits_per_us']:,} qubits/us.\n")
    o.append(f"Physical stream of one block: measure_qubits x 1000 / round_ns = {pb['stream_bits_per_us']:.1f} bits/us "
             f"(the contract's {pb['classical_contract_bits_per_us']:,} bits/us is {pb['classical_contract_bits_per_us'] / pb['stream_bits_per_us']:.2f}x that: "
             "it charges every outcome ceil(1000 / measure_ns) bits/us and holds the round's peak for the whole run). "
             f"All blocks: {idle['stream_bits_per_us']:,.0f} bits/us = {idle['stream_bits_per_us'] * 1e6 / BITS_PER_GB:,.0f} GB/s.\n")
    o.append("`necessary at the listing's round cadence`: capacity below the demand means no schedule keeps the data "
             'alive while every block runs one round per compiled round length; a longer cadence lowers every rate row '
             '(section 3 gives the cadence at which each service keeps up). `contract`: the '
             "model's whole-run peak reservation (the VM's rule); below it the VM refuses, although staggered rounds "
             'could fit. `declared`: all declared factories running at once beside the data; failing it is not a refusal, '
             'it caps how many factories can run. `not charged`: shown for information, no verdict is drawn from it.\n')
    o.append(table(['service', 'kind', 'demand', 'capacity', 'unit', 'capacity / demand', 'verdict'],
                   [[r['service'], r['kind'], num(r['demand']), num(r['capacity']), r['unit'],
                     '' if r['ratio'] is None else f"{r['ratio']:.3f}",
                     r['verdict'] if r['charged_by_model'] else f"{r['verdict']} (not charged by the model)"] for r in idle['rows']]))
    o.append(f"Idle verdict: **{idle['verdict']}**. Fails at the listing's round cadence: "
             + (', '.join(f"{s} ({keep_phrase(idle['keep_up_cadence_ns'][s])})" for s in idle['fails_necessary']) or 'none')
             + '. ' +
             f"Fails the contract reservation only: {', '.join(idle['fails_contract_only']) or 'none'}. "
             + ('' if idle['declared_factories_fit'] else
                f"The declared factories do not all fit beside the data: {idle['factories_that_fit_beside_the_data']} can run "
                'at once (`declared` row; not a refusal, the floors below use the qubit volume).') + '\n')
    o.append('Not counted: logical-ancilla blocks are maintained while they are live as well, so every demand above '
             'is a lower bound.\n')

    o.append('## 2. Classical memory: static terms\n')
    rows = [['maintained-block syndrome buffer', f"{idle['blocks']:,} blocks x {pb['measure_qubits']} bits x {mem['window_rounds']} rounds",
             size(mem['syndrome_buffer_bits']), mem['window_source']],
            ['Pauli frame, maintained qubits only', f"2 bits x {idle['blocks']:,} x ({pb['block_qubits']} + {pb['measure_qubits']})",
             size(mem['pauli_frame_bits_min']), 'lower bound; 2 bits per live qubit'],
            ['Pauli frame, cap', '2 bits x machine qubits', size(mem['pauli_frame_bits_cap']), 'upper bound for any admitted schedule'],
            ['records retained to the end', mem['retained_source'], size(mem['retained_record_bits']), 'given with --retained']]
    for t in mem['tables']:
        rows.append([f"table `{t['table']}`: {t['storage']}", f"{t['extent']:,} entries x {t['word_bits']} bits",
                     size(t['bits']), 'charged for the whole run' if t['storage'] == 'stored' else 'not charged'])
    rows.append(['**static total (lower bound)**', 'buffer + frame (maintained) + retained + stored tables', size(mem['static_bits_min']), ''])
    rows.append(['static total with the frame cap', '', size(mem['static_bits_with_frame_cap']), ''])
    o.append(table(['term', 'formula', 'bits', 'remark'], rows))
    o.append(f"`classical_memory`: {'not declared' if mem['capacity_bits'] is None else size(mem['capacity_bits'])}. Verdict: **{mem['verdict']}**.\n")
    o.append(f"NOT included: {mem['not_included']}. A stored table is charged its whole declared extent; an extent is "
             'an address range and may be sparsely used. Literal `table` lines are schedule data and are not charged.\n')
    if 'backlog' in mem:
        o.append(f"Backlog: idle stream {mem['idle_stream_bits_per_us']:,.0f} bits/us against a drain of "
                 f"{mem['idle_drain_bits_per_us']:,.0f} bits/us (the smaller of the classical link and decoders x "
                 f"decoder_bandwidth): {mem['backlog']}. {mem['backlog_premises']}.\n")

    o.append("## 3. Runtime floors (lower bounds inside the model's factory contract)\n")
    o.append(f"Magic requests, from {fl['magic_source']}. `min` counts a guarded body and a trip count that reads a "
             'table or a record as not taken, so it holds for every run and every table; floors use `min`.\n')
    o.append(table(['state', 'min', 'max (every guard taken)', 'factory contract'],
                   [[f'|{k}>', num(c['min']), 'unknown' if c['max'] is None else num(c['max']), fl['factory_spec'].get(k) or 'none']
                    for k, c in sorted(fl['magic_counts'].items())]))
    if fl['by_statement']:
        o.append(table(['program statement', 'requests (min)'],
                       [[p['statement'], ', '.join(f"|{k}> {num(c['min'])}" for k, c in sorted(p['counts'].items()))]
                        for p in fl['by_statement']]))
    o.append(f"Factory floor: T >= requests x magic_state_latency / factories = {fl['requests_min']:,} x "
             f"{fl['magic_state_latency_ns']:,} ns / {fl['factories']} = **{dur(fl['factory_floor_s'])}**.\n")
    o.append('Per service: T >= (requests x latency x the factory contract\'s demand) / (capacity - idle load). '
             'These hold inside the model\'s factory contract. Routing has no idle deduction (maintenance is not routed); '
             'the qubits row is factory workspace x latency against the qubits left beside the maintained blocks.\n')
    o.append(table(['service', 'capacity', 'magic volume (unit x s)', "floor at the listing's round cadence (idle at the physical rate)",
                    'floor, idle at the contract peak (VM rule)'],
                   [[e['service'], num(e['capacity']), f"{e['volume_unit_ns'] * 1e-9:.3e}", lc_dur(e['floor_s_idle_necessary']),
                     vm_dur(e['floor_s_idle_contract'])] for e in fl['services']]))
    for e in fl['services']:
        if e.get('idle_necessary_note'):
            o.append(f"- {e['service']}: idle load {e['idle_necessary_note']}.")
    cad, com = fl['cadence'], fl['common_cadence']
    o.append(f"Largest floor at the listing's round cadence ({cad['R0_ns']:,} ns): {lc_dur(fl['floor_s_listing_cadence'])} "
             f"({fl['floor_binding_listing_cadence']}); under the VM's reservation {vm_dur(fl['floor_s_vm_rule'])}.\n")
    o.append(SPLIT_RULE + '\n')
    o.append(table(['service', 'smallest cadence at which it keeps up with the maintained blocks'],
                   [[k, keep_txt(v)] for k, v in cad['keep_up_cadence_ns'].items()]
                   + [[k, 'no cadence helps (not a rate)' if v else 'fits (not a rate)'] for k, v in cad['hard'].items()]))
    if cad['blocked_by']:
        o.append(f"No cadence helps: {', '.join(cad['blocked_by'])}. **Floor: no run.**\n")
    else:
        o.append(f"Smallest data cadence that keeps every service up with the maintained blocks: {cad['cadence_min_ns']:,.1f} ns "
                 f"(s_min = {cad['s_min']:.4f}). Floor over every data cadence >= that, factories at their declared latency: "
                 f"**{split_txt(cad)}**."
                 + (f" Compiled run {dur(fl['compiled_s'])}: compiled / floor = {fl['compiled_over_floor']:.0f}." if fl.get('compiled_over_floor')
                    else f" Compiled figure {dur(fl['compiled_s'])}: not a run time (the machine cannot sustain the listing's cadence)."
                    if fl.get('compiled_s') and not fl.get('compiled_is_run_time') else '') + '\n')
    o.append(COMMON_RULE + f' Here: {common_txt(com, premise=False)}.\n')
    o.append('A floor says nothing about which capacity binds in a schedule; it only bounds the run from below.\n')
    if paper is not None:
        o.append(paper)
    return '\n'.join(o)


def clean(x):
    """JSON-ready: infinities as strings, private keys dropped."""
    if isinstance(x, dict):
        return {k: clean(v) for k, v in x.items() if not k.startswith('_')}
    if isinstance(x, (list, tuple)):
        return [clean(v) for v in x]
    if isinstance(x, float) and x == math.inf:
        return 'inf'
    return x


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('machine'); ap.add_argument('listing'); ap.add_argument('inputs')
    ap.add_argument('--qec'); ap.add_argument('--distance', type=int)
    ap.add_argument('--table', action='append', default=[])
    ap.add_argument('--retained')
    ap.add_argument('--magic', action='append', default=[])
    ap.add_argument('--magic-source')
    ap.add_argument('--paper-script')
    ap.add_argument('--compiled-ns', type=int)
    ap.add_argument('--json', action='store_true')
    a = ap.parse_args(argv)
    stored = set()
    for t in a.table:
        name, _, how = t.partition('=')
        if how not in ('stored', 'generated'):
            ap.error(f'--table {t}: expected NAME=stored or NAME=generated')
        if how == 'stored':
            stored.add(name)
    magic = {k: int(v) for k, v in (x.split('=') for x in a.magic)} or None
    try:
        res = admit(a.machine, a.listing, a.inputs, qec=a.qec, distance=a.distance, stored=stored,
                    retained=a.retained, magic=magic, magic_source=a.magic_source, compiled_ns=a.compiled_ns)
    except AdmissionError as e:
        sys.stderr.write(f'admission: {e}\n')
        return 2
    except OSError as e:                           # a missing or unreadable input file (check J5)
        sys.stderr.write(f'admission: cannot read {e.filename or "an input"}: {e.strerror or e}\n')
        return 2
    paper_md = None
    if a.paper_script:
        try:
            import paper_design                    # an optional comparison module beside this file
        except ImportError:
            sys.stderr.write('admission: --paper-script needs the comparison module paper_design.py beside admission.py\n')
            return 2
        pm = paper_design.model(a.paper_script)
        pb = res['idle']['per_block']
        ops = pb['round_opcodes'] or {}
        res['paper'] = paper_design.section(pm, read_machine(a.machine)[0],
                                            sum(c for o, c in ops.items() if o in TWO_QUBIT) or None,
                                            pb['gate_ns_per_round'], pb['round_ns'])
        paper_md = paper_design.markdown(res['paper'])
    if a.json:
        sys.stdout.write(json.dumps(clean(res), indent=1) + '\n')
    else:
        sys.stdout.write(markdown(res, paper_md) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
