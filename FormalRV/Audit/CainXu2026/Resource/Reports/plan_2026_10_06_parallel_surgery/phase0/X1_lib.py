"""Phase 0, item X1: shared code of X1_windows.py and X1_systems.py.

Three parts.
  1. A small evaluator of the installed CainXu2026 .qec at the RSA-2048 paper point.  It reads the stage
     through scripts/program_sources.py, parses the gadget bodies (for / when / call / merge) and executes
     the carry-lookahead adder with natural-number arithmetic (truncated subtraction).  It records every
     merge with its factors.  Nothing is transcribed by hand: the index formulas are the text's.
  2. The LP24 rows as Python integers (bit masks), read from the header of the same .qec.
  3. GF(2) helpers on bit masks and the support-hypergraph generator of the design, section 2.3, with the
     A-S4 computations of section 3.4.

No dense matrix is built.  The largest objects are a few thousand integers of a few thousand bits.
"""
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[7]
sys.path.insert(0, str(REPO))
from scripts.program_sources import read_program  # noqa: E402

QEC = 'FormalRV/Audit/CainXu2026/CainXu2026.qec'
LP24_STAGE = 'FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec'
LP24_LISTING = 'FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.sysprog'
INPUTS = 'FormalRV/Audit/CainXu2026/Resource/System/Full/CainXu2026.paper_point.inputs'
N, K, NCHK = 5278, 1480, 1911


# --------------------------------------------------------------------------- natural numbers
class Nat(int):
    """Natural number: subtraction is truncated at 0, division by 0 is 0 (the .qec index arithmetic)."""
    __slots__ = ()

    def __add__(s, o): return Nat(int(s) + int(o))
    __radd__ = __add__

    def __mul__(s, o): return Nat(int(s) * int(o))
    __rmul__ = __mul__

    def __sub__(s, o):
        d = int(s) - int(o)
        return Nat(d if d > 0 else 0)

    def __rsub__(s, o):
        d = int(o) - int(s)
        return Nat(d if d > 0 else 0)

    def __floordiv__(s, o): return Nat(int(s) // int(o) if int(o) else 0)
    def __rfloordiv__(s, o): return Nat(int(o) // int(s) if int(s) else 0)
    def __mod__(s, o): return Nat(int(s) % int(o) if int(o) else int(s))
    def __rmod__(s, o): return Nat(int(o) % int(s) if int(s) else int(o))
    def __pow__(s, o): return Nat(int(s) ** int(o))
    def __rpow__(s, o): return Nat(int(o) ** int(s))


_CODE = {}


def ev(expr, env):
    code = _CODE.get(expr)
    if code is None:
        py = re.sub(r'\b(\d+)\b', r'_n(\1)', expr.replace('^', '**').replace('/', '//'))
        code = _CODE[expr] = compile(py, '<qec>', 'eval')
    return eval(code, {'_n': Nat, '__builtins__': {}}, env)


# --------------------------------------------------------------------------- .qec reader
FACTOR = re.compile(r'([XYZ])\[(\w+)\[([^\[\]]+)\]\[([^\[\]]+)\]\]')
FOR = re.compile(r'for (.+?) <= (\w+) < (.+):$')
MERGE = re.compile(r'merged(\d) LogicDataMerged(\d+) = merge (.+?) with ancilla\[')
CALL = re.compile(r'(\w+)\((.*)\)$')


def split_args(s):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([':
            depth += 1
        elif ch in ')]':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


class Program:
    """Gadget bodies of the joined .qec text, parsed into nested statements."""

    def __init__(self):
        self.text = read_program(REPO / QEC)
        lines = self.text.split('\n')
        self.gadgets = {}
        self.first_line = {}
        i = 0
        while i < len(lines):
            ln = lines[i]
            if ln.startswith('gadget '):
                name = ln[7:ln.index('[')]
                depth = 0
                j = ln.index('[')
                while True:
                    depth += ln[j] == '['
                    depth -= ln[j] == ']'
                    j += 1
                    if depth == 0:
                        break
                assert ln[j] == '(' and ln.endswith('):'), name
                formals = split_args(ln[j + 1:-2])
                body = []
                k = i + 1
                while k < len(lines) and not lines[k].startswith(('gadget ', 'program')):
                    if lines[k].strip():
                        body.append((k + 1, lines[k]))
                    k += 1
                self.gadgets[name] = (formals, body)
                self.first_line[name] = i + 1
                i = k
            else:
                i += 1
        self._tree = {}

    def tree(self, name):
        if name in self._tree:
            return self._tree[name]
        formals, body = self.gadgets[name]
        root = []
        stack = [(0, root)]
        for lineno, raw in body:
            ind = len(raw) - len(raw.lstrip(' '))
            s = raw.strip()
            while stack[-1][0] >= ind:
                stack.pop()
            cur = stack[-1][1]
            m = FOR.match(s)
            if m:
                node = ('for', m.group(1), m.group(2), m.group(3), [])
                cur.append(node)
                stack.append((ind, node[4]))
                continue
            if s.startswith('when ') and s.endswith(':'):
                node = ('when', s[5:-1], [])
                cur.append(node)
                stack.append((ind, node[2]))
                continue
            if s.startswith('else') and s.endswith(':'):
                node = ('when', 'else', [])
                cur.append(node)
                stack.append((ind, node[2]))
                continue
            m = MERGE.match(s)
            if m:
                cur.append(('merge', int(m.group(2)), FACTOR.findall(m.group(3)), lineno))
                continue
            if s.startswith('1 magic |CCZ>'):
                cur.append(('ccz',))
                continue
            m = CALL.match(s)
            if m and m.group(1) in self.gadgets:
                cur.append(('call', m.group(1), split_args(m.group(2))))
        self._tree[name] = root
        return root

    def has_merge(self, name):
        def walk(nodes):
            return any(n[0] == 'merge' or (n[0] in ('for', 'when') and walk(n[-1])) for n in nodes)
        return walk(self.tree(name))

    def run(self, name, args, sink, la_base=0):
        """Execute gadget `name`.  `args` are the positional index arguments (family formals excluded).
        Every `when` arm is executed (worst case: every fix-up fires).  A gadget whose own body holds a
        merge is a layer: sink.layer(name, env) is called once, then sink.merge(...) per merge."""
        formals, _ = self.gadgets[name]
        idx = [f for f in formals if not f.startswith('LP24[')]
        env = {f: Nat(a) for f, a in zip(idx, args)}
        assert len(env) == len(idx), (name, len(idx), len(args))
        la = la_base + int(env.get('rv_logicalancillabase', 0))
        leaf = self.has_merge(name)
        if leaf:
            sink.layer(name, env)
        self._exec(self.tree(name), env, sink, la, leaf, (), 0)

    def _exec(self, nodes, env, sink, la, leaf, trip, depth):
        for n in nodes:
            kind = n[0]
            if kind == 'for':
                lo, hi = int(ev(n[1], env)), int(ev(n[3], env))
                for v in range(lo, hi):
                    env[n[2]] = Nat(v)
                    self._exec(n[4], env, sink, la, leaf, trip + (v,) if leaf else trip, depth)
                env.pop(n[2], None)
            elif kind == 'when':
                self._exec(n[2], env, sink, la, leaf, trip, depth + 1)
            elif kind == 'merge':
                fs = []
                for letter, fam, b, l in n[2]:
                    bi, li = int(ev(b, env)), int(ev(l, env))
                    if fam == 'LogicalAncilla':
                        assert li == 0
                        fs.append((letter, 'p', la + bi))
                    else:
                        fs.append((letter, 'd', bi * K + li))
                sink.merge(trip, n[1], depth, fs, n[3])
            elif kind == 'ccz':
                sink.ccz()
            elif kind == 'call':
                callee = n[1]
                vals = [ev(a, env) for a in n[2] if a not in ('LogicData', 'LogicalAncilla')]
                self.run(callee, vals, sink, la)


def paper_point():
    out = {}
    for ln in (REPO / INPUTS).read_text().split('\n'):
        if '=' in ln:
            k, v = ln.split('=', 1)
            if re.fullmatch(r'\d+', v.strip()):
                out[k.strip()] = int(v)
    return out


class AdderSink:
    """Collects the layers of one addition.  A layer is one call of a gadget that holds merges."""

    def __init__(self):
        self.layers = []
        self.nccz = 0

    def layer(self, name, env):
        self.layers.append({'gadget': name, 's': int(env['s']) if 's' in env else None, 'n': int(env['n']),
                            'trips': {}})

    def merge(self, trip, num, depth, factors, lineno):
        self.layers[-1]['trips'].setdefault(trip, []).append((num, depth, factors, lineno))

    def ccz(self):
        self.nccz += 1


def adder_layers(prog, pp, run_base):
    """Layers of qclaRunwayAddC(bits, gSep, pieceLen, lg, runBase, ancBase, rv_database = 0, bases 0)."""
    sink = AdderSink()
    prog.run('qclaRunwayAddC', [pp['bits'], pp['gSep'], pp['pieceLen'], pp['lgPiece'], run_base, pp['ancZone'],
                                0, 0, 0, 0, 0], sink)
    return sink


TOFFOLI_SHAPE = ['Zd Zp', 'Zd Zp', 'Xd Zp', 'Xp', 'Xp', 'Xp',
                 'Zd Zp', 'Xp Xd', 'Zp', 'Zd Zp', 'Xp Xd', 'Zp', 'Zd Zp', 'Xp Zd', 'Zp']
CX_SHAPE = ['Zd Zp', 'Xp Xd', 'Zp']


def shape(fs):
    return ' '.join(l + k for l, k, _ in fs)


def normalise(layer):
    """Turn a layer into gates.  A Toffoli gate is (a, b, t, [port ids LA0..LA5]); a CX gate is (c, x, port).
    The shapes of the 15 (resp. 3) merges of a trip are asserted against the installed text."""
    gates = []
    kind = None
    for trip in sorted(layer['trips']):
        ms = layer['trips'][trip]
        shapes = [shape(m[2]) for m in ms]
        if len(ms) == 15:
            assert shapes == TOFFOLI_SHAPE, shapes
            kind = 'T'
            d = lambda i: [f[2] for f in ms[i][2] if f[1] == 'd'][0]
            p = lambda i: [f[2] for f in ms[i][2] if f[1] == 'p'][0]
            a, b, t = d(0), d(1), d(2)
            assert (d(6), d(7)) == (b, t) and (d(9), d(10)) == (a, t) and (d(12), d(13)) == (a, b)
            assert (p(3), p(4), p(5)) == (p(0), p(1), p(2))
            assert p(6) == p(7) == p(8) and p(9) == p(10) == p(11) and p(12) == p(13) == p(14)
            assert [m[1] for m in ms] == [0] * 6 + [1] * 9
            gates.append((a, b, t, (p(0), p(1), p(2), p(12), p(9), p(6))))
        else:
            assert shapes == CX_SHAPE, shapes
            kind = 'C'
            d = lambda i: [f[2] for f in ms[i][2] if f[1] == 'd'][0]
            p = [f[2] for f in ms[0][2] if f[1] == 'p'][0]
            gates.append((d(0), d(1), p))
    return kind, gates


def layer_name(layer):
    g = layer['gadget'].replace('qcla', '')
    return g if layer['s'] is None else '%s s=%d' % (g, layer['s'])


def steps_of(kind, gates):
    """PPM steps of a layer.  Each step is a list of products (data logical, data letter, port id, port letter).
    Port ids: a Toffoli has ports 0..5 = LA0, LA1, LA2 (CCZ outputs) and LA3, LA4, LA5 (fix-up |+>).
      tele      our teleport:           Z[a]Z[LA0], Z[b]Z[LA1], X[t]Z[LA2]            (.qec merges 0, 1, 2)
      teleZZ    the paper's teleport (CX:763, "a single layer of parallel ZZ PPMs"): the target factor in Z
      fixW1/2   fix-ups as written:     {Z[b]Z[LA5], Z[a]Z[LA4], Z[a]Z[LA3]}, {X[LA5]X[t], X[LA4]X[t], X[LA3]Z[b]}
      fixP1/2   fix-ups in the logically disjoint two-layer form (R4 section 2.2; needs a reordering pass):
                {Z[a]Z[LA3], Z[b]Z[LA5], X[LA4]X[t]}, {Z[a]Z[LA4], X[LA3]Z[b], X[LA5]X[t]}
      cxZ, cxX  a CX layer:             Z[c]Z[LA], then X[LA]X[x]
    """
    out = {}
    if kind == 'T':
        out['tele'] = [x for a, b, t, p in gates for x in ((a, 'Z', p[0], 'Z'), (b, 'Z', p[1], 'Z'), (t, 'X', p[2], 'Z'))]
        out['teleZZ'] = [x for a, b, t, p in gates for x in ((a, 'Z', p[0], 'Z'), (b, 'Z', p[1], 'Z'), (t, 'Z', p[2], 'Z'))]
        out['fixW1'] = [x for a, b, t, p in gates for x in ((b, 'Z', p[5], 'Z'), (a, 'Z', p[4], 'Z'), (a, 'Z', p[3], 'Z'))]
        out['fixW2'] = [x for a, b, t, p in gates for x in ((t, 'X', p[5], 'X'), (t, 'X', p[4], 'X'), (b, 'Z', p[3], 'X'))]
        out['fixP1'] = [x for a, b, t, p in gates for x in ((a, 'Z', p[3], 'Z'), (b, 'Z', p[5], 'Z'), (t, 'X', p[4], 'X'))]
        out['fixP2'] = [x for a, b, t, p in gates for x in ((a, 'Z', p[4], 'Z'), (b, 'Z', p[3], 'X'), (t, 'X', p[5], 'X'))]
    else:
        out['cxZ'] = [(c, 'Z', p, 'Z') for c, x, p in gates]
        out['cxX'] = [(x, 'X', p, 'X') for c, x, p in gates]
    return out


# --------------------------------------------------------------------------- LP24 rows
PAULI = re.compile(r'([XYZ])\[(\d+)\]')


def load_lp24(text):
    """Rows of the LP24 block of a joined .qec text: checks and declared logical rows as bit masks."""
    stab = {'X': [], 'Z': []}
    log = {'X': {}, 'Z': {}}
    for line in text.split('\n'):
        s = line.strip()
        if s.startswith('stab '):
            f = PAULI.findall(s)
            kinds = {a for a, _ in f}
            assert len(kinds) == 1
            stab[kinds.pop()].append(sum(1 << int(b) for _, b in f))
        elif s.startswith('log'):
            m = re.match(r'log([XZ])\[(\d+)\]\s+(.*)', s)
            if m:
                f = PAULI.findall(m.group(3))
                assert {a for a, _ in f} == {m.group(1)}
                log[m.group(1)][int(m.group(2))] = sum(1 << int(b) for _, b in f)
        elif s.startswith('gadget '):
            break
    return stab, {k: [v[i] for i in range(K)] for k, v in log.items()}


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


class Code:
    def __init__(self, text):
        self.stab, self.log = load_lp24(text)
        assert len(self.stab['X']) == NCHK and len(self.stab['Z']) == NCHK
        self.qchk = {}
        for t in 'XZ':
            inc = [0] * N
            for e, s in enumerate(self.stab[t]):
                for q in bits(s):
                    inc[q] |= 1 << e
            self.qchk[t] = inc


OPP = {'X': 'Z', 'Z': 'X'}


def eliminate(vectors):
    """Gaussian elimination of (value, tracker) pairs.  Returns (pivots {high bit: (value, tracker)},
    trackers of the vectors that reduced to zero)."""
    piv, null = {}, []
    for v, tr in vectors:
        while v:
            h = v.bit_length() - 1
            p = piv.get(h)
            if p is None:
                piv[h] = (v, tr)
                break
            v ^= p[0]
            tr ^= p[1]
        else:
            null.append(tr)
    return piv, null


def reduce(v, piv):
    tr = 0
    while v:
        p = piv.get(v.bit_length() - 1)
        if p is None:
            return v, tr
        v ^= p[0]
        tr ^= p[1]
    return 0, tr


def rank(vs):
    return len(eliminate([(v, 0) for v in vs])[0])


class Part:
    """Support-hypergraph ancilla system of one block for a set of same-letter declared rows
    (design section 2.3, steps 1-5 and 7, one layer).  `idxs` are block-relative logical indices."""

    def __init__(self, code, letter, idxs):
        self.code, self.letter, self.idxs = code, letter, list(idxs)
        opp = OPP[letter]
        self.rows = [code.log[letter][i] for i in self.idxs]
        Q = 0
        for r in self.rows:
            Q |= r
        self.Q = Q
        self.nQ = Q.bit_count()
        inc = code.qchk[opp]
        emask = 0
        for q in bits(Q):
            emask |= inc[q]
        self.E = list(bits(emask))
        self.eloc = {e: i for i, e in enumerate(self.E)}
        self.nE = len(self.E)

    # ---- A-S4, per part (design section 3.4): elimination on Q against the base checks that meet Q
    def as4(self):
        code, letter = self.code, self.letter
        opp = OPP[letter]
        inc = code.qchk[opp]
        piv, null = eliminate([(inc[q], 1 << q) for q in bits(self.Q)])
        self.rankE = len(piv)
        self.kernel = null                                   # basis of K: operators on Q commuting with E
        self.cokernel = self.nE - self.rankE
        conj = code.log[opp]
        cls = []
        for u in null:
            c = 0
            for i in range(K):
                if (u & conj[i]).bit_count() & 1:
                    c |= 1 << i
            cls.append((c, u))
        cpiv, cnull = eliminate(cls)
        self.stab_in_Q = cnull                               # stabilizers of the same letter supported in Q
        self.nclasses = len(cpiv)
        want = 0
        for i in self.idxs:
            want |= 1 << i
        for j, i in enumerate(self.idxs):                    # each declared row is in K with class e_i
            assert self.rows[j] & ~self.Q == 0
            assert all((self.rows[j] & code.stab[opp][e]).bit_count() & 1 == 0 for e in self.E)
        # unwanted classes: the classes of K outside span(S).  Representatives are cleared of S.
        rep = []
        for c, u in cpiv.values():
            for j, i in enumerate(self.idxs):
                if c >> i & 1:
                    u ^= self.rows[j]
            c &= ~want
            rep.append((c, u))
        upiv, _ = eliminate(rep)
        self.unwanted = list(upiv.values())                  # (class vector, operator)
        self.span_ok = self.nclasses == len(self.idxs) + len(self.unwanted)
        # logical checks for the unwanted classes (lemma, step 3): rho = conj[i] restricted to Q for the
        # pivot index i of each unwanted class ("naive" rows; their weight is reported, not minimised)
        self.logchk = []
        for h in upiv:
            self.logchk.append(conj[h] & self.Q)
        return self

    # ---- bridges: for row j a set A of data qubits with odd overlap with row j, even overlap with the
    # other rows and with the stabilizers in Q
    def bridges(self, exact_limit=1000):
        t = len(self.idxs)
        ns = len(self.stab_in_Q)
        cons = self.rows + self.stab_in_Q
        mv = {}
        for ci, r in enumerate(cons):
            for q in bits(r & self.Q):
                mv[q] = mv.get(q, 0) | (1 << ci)
        by_vec = {}
        for q, v in mv.items():
            by_vec.setdefault(v, []).append(q)
        D = list(by_vec)
        Dset = by_vec
        out = [None] * t
        method = [''] * t
        use = {}                                             # how many bridges already sit on a qubit

        def pick(v):
            q = min(by_vec[v], key=lambda x: use.get(x, 0))
            use[q] = use.get(q, 0) + 1
            return q

        P2 = None
        if t <= 10 and ns == 0:
            # exact minimum by breadth-first search in GF(2)^t
            dist = {0: ()}
            frontier = [0]
            targets = {1 << j for j in range(t)}
            found = {}
            while frontier and len(found) < t:
                nxt = []
                for x in frontier:
                    for v in D:
                        y = x ^ v
                        if y not in dist:
                            dist[y] = dist[x] + (v,)
                            nxt.append(y)
                            if y in targets:
                                found[y] = dist[y]
                frontier = nxt
            for j in range(t):
                if (1 << j) in found:
                    out[j] = [pick(v) for v in found[1 << j]]
                    method[j] = 'exact'
        else:
            if len(D) <= exact_limit:
                P2 = {}
                for a in range(len(D)):
                    va = D[a]
                    for b in range(a + 1, len(D)):
                        P2.setdefault(va ^ D[b], (va, D[b]))
            for j in range(t):
                e = 1 << j
                if e in Dset:
                    out[j], method[j] = [pick(e)], 'w1'
                    continue
                hit = next((v for v in D if (v ^ e) in Dset), None)
                if hit is not None:
                    out[j], method[j] = [pick(hit), pick(hit ^ e)], 'w2'
                    continue
                if P2 is None:
                    continue
                hit = next((v for v in D if (v ^ e) in P2), None)
                if hit is not None:
                    x, y = P2[hit ^ e]
                    out[j], method[j] = [pick(hit), pick(x), pick(y)], 'w3'
                    continue
                hit = next((x for x in P2 if (x ^ e) in P2), None)
                if hit is not None:
                    a, b = P2[hit]
                    c, d = P2[hit ^ e]
                    out[j], method[j] = [pick(a), pick(b), pick(c), pick(d)], 'w4'
        if any(o is None for o in out):
            # Gauss-Jordan on the constraint rows with trackers: reduced row k has a private pivot qubit
            rows = [(r & self.Q, 1 << ci) for ci, r in enumerate(cons)]
            piv = {}
            for v, tr in rows:
                while v:
                    h = v.bit_length() - 1
                    p = piv.get(h)
                    if p is None:
                        piv[h] = [v, tr]
                        break
                    v ^= p[0]
                    tr ^= p[1]
                else:
                    raise AssertionError('dependent constraint rows')
            hs = sorted(piv)
            for h in hs:
                v, tr = piv[h]
                for h2 in hs:
                    if h2 > h and (piv[h2][0] >> h) & 1:
                        piv[h2][0] ^= v
                        piv[h2][1] ^= tr
            for j in range(t):
                if out[j] is None:
                    out[j] = [h for h, (v, tr) in piv.items() if (tr >> j) & 1]
                    for q in out[j]:
                        use[q] = use.get(q, 0) + 1
                    method[j] = 'elim'
        for j in range(t):                                   # verification of every bridge row
            A = sum(1 << q for q in out[j])
            assert len(set(out[j])) == len(out[j])
            for ci, r in enumerate(cons):
                assert (A & r).bit_count() & 1 == (1 if ci == j else 0)
        self.bridge = out
        self.bridge_method = method
        self.bridge_use = use
        return self

    # ---- free bridge basis (an alternative to one bridge per product).  The rows that the lemma, step 3,
    # asks for are any basis of the functionals on K / (stabilizers in Q).  Here each row is ONE data qubit
    # that lies in no stabilizer supported in Q; it serves as bridge and as logical check at once.  Its port
    # sites are the measured rows that contain the qubit.  Greedy by the number of port sites: for a
    # linear matroid this gives the least total and the least maximum.
    def free_bridges(self):
        t = len(self.idxs)
        su = 0
        for s in self.stab_in_Q:
            su |= s
        elig = self.Q & ~su
        vec = {}
        for j, r in enumerate(self.rows):
            for q in bits(r & elig):
                vec[q] = vec.get(q, 0) | (1 << j)
        for h, (c, u) in enumerate(self.unwanted):
            for q in bits(u & elig):
                vec[q] = vec.get(q, 0) | (1 << (t + h))
        smask = (1 << t) - 1
        need = t + len(self.unwanted)
        piv, chosen = {}, []
        for q in sorted(vec, key=lambda x: ((vec[x] & smask).bit_count(), x)):
            v = vec[q]
            while v:
                h = v.bit_length() - 1
                p = piv.get(h)
                if p is None:
                    piv[h] = v
                    chosen.append(q)
                    break
                v ^= p
            if len(chosen) == need:
                break
        self.free = chosen
        self.free_need = need
        self.free_sites = [(vec[q] & smask).bit_count() for q in chosen]
        load = [0] * t
        for q in chosen:
            for j in bits(vec[q] & smask):
                load[j] += 1
        self.free_port_load = load
        self.eligible = elig.bit_count()
        return self

    # ---- frame rows (lemma step 4): solve z . d(q) = f_R(q) over the ancilla qubits of E (and the
    # logical-check qubits of the part).  Returns the elimination basis.
    def frame_basis(self):
        opp = OPP[self.letter]
        vecs = [(self.code.stab[opp][e] & self.Q, 1 << i) for i, e in enumerate(self.E)]
        vecs += [(rho, 1 << (self.nE + i)) for i, rho in enumerate(self.logchk)]
        self.fpiv, self.fnull = eliminate(vecs)
        return self

    def solve_frame(self, f, improve=True):
        res, z = reduce(f, self.fpiv)
        if res:
            return None
        if improve:
            w = z.bit_count()
            changed = True
            while changed:
                changed = False
                for nv in self.fnull:
                    w2 = (z ^ nv).bit_count()
                    if w2 < w:
                        z ^= nv
                        w = w2
                        changed = True
        return z

    def by_rows(self, improve=True):
        """One row per declared row of the opposite letter outside the set whose restriction to Q is not
        empty.  Returns (index, z) pairs; z is a mask over the part's ancilla qubits."""
        conj = self.code.log[OPP[self.letter]]
        inside = set(self.idxs)
        out = []
        self.by_unsolved = 0
        for i in range(K):
            if i in inside:
                continue
            f = conj[i] & self.Q
            if not f:
                continue
            z = self.solve_frame(f, improve)
            if z is None:
                self.by_unsolved += 1
            else:
                out.append((i, z))
        return out

    def fix_rows(self, improve=True):
        """Data side of the `fix bridge` rows: for measured row j, z with z . d = (conj_j on Q) + bridge_j."""
        conj = self.code.log[OPP[self.letter]]
        out = []
        for j, i in enumerate(self.idxs):
            f = (conj[i] & self.Q) ^ sum(1 << q for q in self.bridge[j])
            z = self.solve_frame(f, improve)
            assert z is not None
            out.append(z)
        return out

    # ---- sizes and text
    def new_weights(self):
        inc = self.code.qchk[OPP[self.letter]]
        lc = {}
        for rho in self.logchk:
            for q in bits(rho):
                lc[q] = lc.get(q, 0) + 1
        return {q: 1 + inc[q].bit_count() + lc.get(q, 0) for q in bits(self.Q)}

    def text(self, name, by):
        """The `part` block in the grammar of design section 3.1 (rows explicit).  Returns a list of lines."""
        letter, opp = self.letter, OPP[self.letter]
        inc = self.code.qchk[opp]
        base_off = 0 if opp == 'X' else NCHK                 # check numbering: X rows then Z rows
        anc = self.nE + len(self.logchk)
        qs = list(bits(self.Q))
        newid = {q: i for i, q in enumerate(qs)}
        lcq = {}
        for i, rho in enumerate(self.logchk):
            for q in bits(rho):
                lcq.setdefault(q, []).append(self.nE + i)
        L = ['  part %s on LP24 sites=%d ancilla=%d layers=1 cokernel=%d:' % (name, self.nQ, anc, self.cokernel),
             '    init |0> a[0,%d)' % anc]
        for q in qs:
            a = [self.eloc[e] for e in bits(inc[q])] + lcq.get(q, [])
            L.append('    new %s[%d]' % (letter, q) + ''.join(' X[a.%d]' % k for k in a))
        for i, e in enumerate(self.E):
            L.append('    deform %d Z[a.%d]' % (base_off + e, i))
        for g, (i, r) in enumerate(zip(self.idxs, self.rows)):
            L.append('    gives[%d] %s[%d] =' % (g, letter, i) + ''.join(' new[%d]' % newid[q] for q in bits(r)))
        for i, z in by:
            L.append('    by %s[%d]' % (opp, i) + ''.join(' a[%d]' % k for k in bits(z)))
        L.append('    read Z a[0,%d)' % anc)
        return L


def nbytes(lines):
    return sum(len(x) + 1 for x in lines)


def peak_mb():
    import psutil
    return psutil.Process().memory_info().peak_wset / 2 ** 20
