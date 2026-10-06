"""Phase 0 item V1: shared library (stabilizer simulator, support-hypergraph generator, gate schedule, L1 relation).

Everything is a vector of Pauli bits held in Python ints; no dense operator is built.
Memory: a tableau on N qubits holds 2N rows of two N-bit ints (N = 2,500 gives about 3 MB).

Pauli convention: a Pauli is (x, z, p) and stands for i^p * X^x * Z^z (all X factors left of all Z factors).
A Hermitian tensor product of letters with sign (-1)^s has p = popcount(x & z) + 2 s (mod 4), because Y = i X Z.
"""
from __future__ import annotations

import itertools
import re
import sys
from pathlib import Path


def repo_root() -> Path:
    p = Path(__file__).resolve()
    for q in p.parents:
        if (q / 'scripts' / 'program_sources.py').is_file():
            return q
    raise RuntimeError('repository root not found')


REPO = repo_root()
sys.path.insert(0, str(REPO))
from scripts.program_sources import read_program  # noqa: E402


def pc(v: int) -> int:
    return bin(v).count('1')


# ---------------------------------------------------------------- Paulis

def pmul(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1], (a[2] + b[2] + 2 * pc(a[1] & b[0])) & 3)


def panti(a, b) -> int:
    return (pc(a[0] & b[1]) ^ pc(a[1] & b[0])) & 1


def pauli(sites: dict, sign: int = 0):
    """sites: qubit index -> 'X' | 'Y' | 'Z'."""
    x = z = 0
    for q, l in sites.items():
        if l in 'XY':
            x |= 1 << q
        if l in 'ZY':
            z |= 1 << q
    return (x, z, (pc(x & z) + 2 * sign) & 3)


def psign(a) -> int:
    d = (a[2] - pc(a[0] & a[1])) & 3
    if d & 1:
        raise ValueError('not Hermitian')
    return d >> 1


def letters(a) -> dict:
    out = {}
    v = a[0] | a[1]
    while v:
        q = (v & -v).bit_length() - 1
        v &= v - 1
        out[q] = 'XZY'[((a[0] >> q) & 1) * 1 + ((a[1] >> q) & 1) * 2 - 1]
    return out


# ---------------------------------------------------------------- GF(2) elimination

class Elim:
    """Incremental elimination of int vectors, each carrying a tag vector (combination of inputs)."""

    def __init__(self):
        self.piv = {}

    def reduce(self, v: int, tag: int = 0):
        while v:
            h = v.bit_length() - 1
            if h not in self.piv:
                return v, tag
            pv, pt = self.piv[h]
            v ^= pv
            tag ^= pt
        return 0, tag

    def add(self, v: int, tag: int = 0):
        """Returns (independent?, combination that vanishes when dependent)."""
        v, tag = self.reduce(v, tag)
        if v:
            self.piv[v.bit_length() - 1] = (v, tag)
            return True, 0
        return False, tag


def kernel(cols):
    """cols[i] = int vector; returns masks m over the indices with XOR of cols[i], i in m, equal to 0."""
    e = Elim()
    out = []
    for i, c in enumerate(cols):
        ok, tag = e.add(c, 1 << i)
        if not ok:
            out.append(tag)
    return out


def solve(cols, target: int):
    """A mask m over the indices with XOR of cols[i], i in m, equal to target; None if there is none."""
    e = Elim()
    for i, c in enumerate(cols):
        e.add(c, 1 << i)
    v, tag = e.reduce(target, 0)
    return None if v else tag


# ---------------------------------------------------------------- stabilizer tableau

class Tableau:
    """Aaronson-Gottesman tableau with destabilizers. State |0...0> on n qubits at start."""

    def __init__(self, n: int, chooser):
        self.n = n
        self.dx = [1 << i for i in range(n)]
        self.dz = [0] * n
        self.sx = [0] * n
        self.sz = [1 << i for i in range(n)]
        self.sp = [0] * n
        self.chooser = chooser

    def h(self, q):
        b = 1 << q
        for X, Z, P in ((self.dx, self.dz, None), (self.sx, self.sz, self.sp)):
            for i in range(self.n):
                xa, za = X[i] & b, Z[i] & b
                if xa or za:
                    if xa and za:
                        if P is not None:
                            P[i] = (P[i] + 2) & 3
                    else:
                        X[i] ^= b
                        Z[i] ^= b

    def s(self, q):
        b = 1 << q
        for X, Z, P in ((self.dx, self.dz, None), (self.sx, self.sz, self.sp)):
            for i in range(self.n):
                if X[i] & b:
                    Z[i] ^= b
                    if P is not None:
                        P[i] = (P[i] + 1) & 3

    def sdg(self, q):
        self.s(q)
        self.s(q)
        self.s(q)

    def xgate(self, q):
        b = 1 << q
        for i in range(self.n):
            if self.sz[i] & b:
                self.sp[i] = (self.sp[i] + 2) & 3

    def cnot(self, c, t):
        bc, bt = 1 << c, 1 << t
        for X, Z in ((self.dx, self.dz), (self.sx, self.sz)):
            for i in range(self.n):
                if X[i] & bc:
                    X[i] ^= bt
                if Z[i] & bt:
                    Z[i] ^= bc

    def cz(self, a, b):
        ba, bb = 1 << a, 1 << b
        for X, Z, P in ((self.dx, self.dz, None), (self.sx, self.sz, self.sp)):
            for i in range(self.n):
                xa, xb = X[i] & ba, X[i] & bb
                if xa:
                    Z[i] ^= bb
                if xb:
                    Z[i] ^= ba
                if xa and xb and P is not None:
                    P[i] = (P[i] + 2) & 3

    def cy(self, c, t):
        self.sdg(t)
        self.cnot(c, t)
        self.s(t)

    def _det(self, m):
        acc = (0, 0, 0)
        for i in range(self.n):
            if (pc(self.dx[i] & m[1]) ^ pc(self.dz[i] & m[0])) & 1:
                acc = pmul(acc, (self.sx[i], self.sz[i], self.sp[i]))
        assert acc[0] == m[0] and acc[1] == m[1], 'tableau inconsistency'
        d = (acc[2] - m[2]) & 3
        assert d in (0, 2)
        return d >> 1

    def peek(self, m):
        """Outcome bit of measuring Hermitian Pauli m if it is determined, else None. Does not change the state."""
        for i in range(self.n):
            if (pc(self.sx[i] & m[1]) ^ pc(self.sz[i] & m[0])) & 1:
                return None
        return self._det(m)

    def measure(self, m, force=None):
        """Projective measurement of Hermitian Pauli m; outcome bit o means eigenvalue (-1)^o."""
        p = None
        for i in range(self.n):
            if (pc(self.sx[i] & m[1]) ^ pc(self.sz[i] & m[0])) & 1:
                p = i
                break
        if p is None:
            o = self._det(m)
            if force is not None and o != force:
                raise ValueError('forced outcome impossible')
            return o
        row = (self.sx[p], self.sz[p], self.sp[p])
        for i in range(self.n):
            if i != p and (pc(self.sx[i] & m[1]) ^ pc(self.sz[i] & m[0])) & 1:
                r = pmul((self.sx[i], self.sz[i], self.sp[i]), row)
                self.sx[i], self.sz[i], self.sp[i] = r
            if (pc(self.dx[i] & m[1]) ^ pc(self.dz[i] & m[0])) & 1:
                self.dx[i] ^= row[0]
                self.dz[i] ^= row[1]
        self.dx[p], self.dz[p] = row[0], row[1]
        o = force if force is not None else self.chooser()
        self.sx[p], self.sz[p], self.sp[p] = m[0], m[1], (m[2] + 2 * o) & 3
        return o


def all_branches(experiment):
    """experiment(chooser) -> result. Runs it once to count the random outcomes k, then on all 2^k branches."""
    count = [0]

    def zero():
        count[0] += 1
        return 0

    experiment(zero)
    k = count[0]
    results = []
    for bits in itertools.product((0, 1), repeat=k):
        it = iter(bits)
        used = [0]

        def ch():
            used[0] += 1
            return next(it)

        results.append(experiment(ch))
        assert used[0] == k, 'the number of random outcomes depends on the branch'
    return k, results


# ---------------------------------------------------------------- codes

class Code:
    def __init__(self, name, n, stabs, logx, logz):
        self.name, self.n, self.stabs, self.logx, self.logz = name, n, stabs, logx, logz
        self.k = len(logx)


_SITE = re.compile(r'([XYZ])\[(\d+)\]')


def parse_codes(text: str) -> dict:
    """The code blocks of the `codes:` section of a .qec text (rows `stab`, `logX[i]`, `logZ[i]`)."""
    codes = {}
    cur = None
    for line in text.splitlines():
        m = re.match(r'\s+(\w+) \[\[(\d+),(\d+),(\d+)\]\]:', line)
        if m:
            cur = Code(m.group(1), int(m.group(2)), [], [], [])
            codes[cur.name] = cur
            continue
        if cur is None:
            continue
        t = line.strip()
        if t.startswith('stab'):
            cur.stabs.append({int(q): l for l, q in _SITE.findall(t)})
        elif t.startswith('logX['):
            cur.logx.append({int(q): l for l, q in _SITE.findall(t.split(']', 1)[1])})
        elif t.startswith('logZ['):
            cur.logz.append({int(q): l for l, q in _SITE.findall(t.split(']', 1)[1])})
        elif t.startswith('program') or t == '':
            if t.startswith('program'):
                cur = None
    for c in codes.values():
        c.k = len(c.logx)
    return codes


TOY_QEC = 'FormalRV/Examples/CompiledMaintenance/rounds_0.qec'
BB18_QEC = 'FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/BB18/extraction.qec'


def load_code(rel: str, name: str) -> Code:
    return parse_codes(read_program(REPO / rel))[name]


def check_code(c: Code) -> None:
    """Rows commute; the declared logicals commute with the checks and pair as delta_ij."""
    S = [pauli(s) for s in c.stabs]
    X = [pauli(s) for s in c.logx]
    Z = [pauli(s) for s in c.logz]
    for a in S:
        for b in S:
            assert not panti(a, b)
        for b in X + Z:
            assert not panti(a, b)
    for i, a in enumerate(X):
        for j, b in enumerate(Z):
            assert panti(a, b) == (1 if i == j else 0), (i, j)
        for b in X:
            assert not panti(a, b)
    for a in Z:
        for b in Z:
            assert not panti(a, b)


# ---------------------------------------------------------------- the support-hypergraph window (design 2.2, 2.3)

class Window:
    """One surgery window in the normal form of design section 2.2.

    blocks: list of Code, one per slot.  products: list of products, each a list of (slot, 'X'|'Z', logical index).
    Data qubit (slot s, site i) has global index off[s] + i.  Ancilla qubits: E first, then the bridges.
    q_mode: 'product' (Q from the support of each product string, design F14) or 'union' (union of factor supports).
    rho: optional list of bridge rows, each a set of global data qubits (else the lightest found).
    """

    def __init__(self, blocks, products, q_mode='product', rho=None, name='W'):
        self.name = name
        self.blocks = blocks
        self.products = products
        self.off = []
        o = 0
        for b in blocks:
            self.off.append(o)
            o += b.n
        self.nd = o
        g = lambda s, sites: {self.off[s] + q: l for q, l in sites.items()}
        self.base = []
        for s, b in enumerate(blocks):
            for i, st in enumerate(b.stabs):
                self.base.append((s, i, pauli(g(s, st))))
        self.logx = [[pauli(g(s, r)) for r in b.logx] for s, b in enumerate(blocks)]
        self.logz = [[pauli(g(s, r)) for r in b.logz] for s, b in enumerate(blocks)]
        row = lambda s, l, i: (self.logx if l == 'X' else self.logz)[s][i]
        self.P = []
        cover = []
        for prod in products:
            acc = (0, 0, 0)
            un = 0
            for s, l, i in prod:
                acc = pmul(acc, row(s, l, i))
                un |= row(s, l, i)[0] | row(s, l, i)[1]
            self.P.append(acc)
            cover.append(un if q_mode == 'union' else (acc[0] | acc[1]))
        # letters; in 'union' mode the letter of a cancelled qubit is the letter of the factors there
        self.L = {}
        for prod, un in zip(products, cover):
            for s, l, i in prod:
                r = row(s, l, i)
                for q, lt in letters(r).items():
                    if (un >> q) & 1:
                        if self.L.setdefault(q, lt) != lt:
                            raise ValueError('not letter-consistent at data qubit %d' % q)
        for pj, un in zip(self.P, cover):
            for q, lt in letters(pj).items():
                if self.L.get(q) != lt:
                    raise ValueError('not letter-consistent at data qubit %d' % q)
        self.Q = sorted(self.L)
        self.qi = {q: i for i, q in enumerate(self.Q)}
        self.Lp = {q: pauli({q: self.L[q]}) for q in self.Q}
        # E and the E part of the boundary
        self.E = []
        self.ei = {}
        self.dE = {q: 0 for q in self.Q}
        for bi, (s, i, st) in enumerate(self.base):
            hit = [q for q in self.Q if panti(st, self.Lp[q])]
            if hit:
                self.ei[bi] = len(self.E)
                self.E.append(bi)
                for q in hit:
                    self.dE[q] |= 1 << self.ei[bi]
        # K, W, U
        kb = kernel([self.dE[q] for q in self.Q])
        self.K = kb
        span = Elim()
        N = self.nd
        sv = lambda a: a[0] | (a[1] << N)
        for _, _, st in self.base:
            span.add(sv(st))
        for pj in self.P:
            span.add(sv(pj))
        self.span = span
        # candidates for the complement U: the factor rows first (so that F_b is one declared logical when possible)
        cand = []
        for prod in products:
            for s, l, i in prod:
                m = self.qmask(row(s, l, i))
                if m is not None and self.in_K(m):
                    cand.append(m)
        cand += kb
        quo = Elim()
        self.U = []
        for m in cand:
            res, _ = span.reduce(sv(self.Lof(m)))
            ok, _ = quo.add(res)
            if ok:
                self.U.append(m)
        # W: the K vectors whose operator lies in (stabilizers) x span(S)
        quo2 = Elim()
        self.W = []
        for j, m in enumerate(kb):
            res, _ = span.reduce(sv(self.Lof(m)))
            ok, tag = quo2.add(res, 1 << j)
            if not ok:
                w = 0
                for jj in range(len(kb)):
                    if (tag >> jj) & 1:
                        w ^= kb[jj]
                self.W.append(w)
        assert len(self.W) + len(self.U) == len(kb)
        # bridges
        if rho is None:
            rho = [self.light_rho(b) for b in range(len(self.U))]
        else:
            rho = [sum(1 << self.qi[q] for q in r) for r in rho]
        self.rho = rho
        for b, r in enumerate(rho):
            for w in self.W:
                assert pc(r & w) % 2 == 0, 'bridge row does not vanish on W'
            for c, u in enumerate(self.U):
                assert pc(r & u) % 2 == (1 if b == c else 0), 'bridge row does not separate U'
        self.nE, self.nB = len(self.E), len(rho)
        self.na = self.nE + self.nB
        self.d = {q: self.dE[q] | sum(((rho[b] >> self.qi[q]) & 1) << (self.nE + b) for b in range(self.nB))
                  for q in self.Q}
        # gives rows
        self.u = []
        for pj in self.P:
            m = self.qmask(pj)
            assert m is not None and self.dfull(m) == 0, 'a product is not a kernel element of the boundary'
            self.u.append(m)
        # exactness (A-S4, small form): the kernel of the full boundary lies in (stabilizers) x span(S)
        for m in kernel([self.d[q] for q in self.Q]):
            res, _ = span.reduce(sv(self.Lof(m)))
            assert res == 0, 'the window measures an undeclared operator'

    # -- helpers on Q masks
    def qmask(self, a):
        m = 0
        for q in letters(a):
            if q not in self.qi or self.L[q] != letters(a)[q]:
                return None
            m |= 1 << self.qi[q]
        return m

    def Lof(self, m):
        acc = (0, 0, 0)
        for i, q in enumerate(self.Q):
            if (m >> i) & 1:
                acc = pmul(acc, self.Lp[q])
        return acc

    def in_K(self, m):
        v = 0
        for i, q in enumerate(self.Q):
            if (m >> i) & 1:
                v ^= self.dE[q]
        return v == 0

    def dfull(self, m):
        v = 0
        for i, q in enumerate(self.Q):
            if (m >> i) & 1:
                v ^= self.d[q]
        return v

    def light_rho(self, b):
        basis = self.W + self.U
        tgt = [0] * len(self.W) + [1 if c == b else 0 for c in range(len(self.U))]
        nq = len(self.Q)
        if nq <= 16:
            for w in range(1, nq + 1):
                for comb in itertools.combinations(range(nq), w):
                    r = sum(1 << i for i in comb)
                    if all(pc(r & v) % 2 == t for v, t in zip(basis, tgt)):
                        return r
        cols = [sum(((v >> i) & 1) << j for j, v in enumerate(basis)) for i in range(nq)]
        r = solve(cols, sum(t << j for j, t in enumerate(tgt)))
        assert r is not None
        return r

    # -- rows of the merged code, as site dicts: ('d', q) data, ('a', k) system ancilla
    def rows(self):
        """List of (kind, id, sites) with kind in kept | deform | new; base rows in declared order, then new."""
        out = []
        for bi, (s, i, st) in enumerate(self.base):
            sites = {('d', q): l for q, l in letters(st).items()}
            if bi in self.ei:
                sites[('a', self.ei[bi])] = 'Z'
                out.append(('deform', bi, sites))
            else:
                out.append(('kept', bi, sites))
        for q in self.Q:
            sites = {('d', q): self.L[q]}
            for k in range(self.na):
                if (self.d[q] >> k) & 1:
                    sites[('a', k)] = 'X'
            out.append(('new', q, sites))
        return out

    # -- frame: z with z . d(q) = f_R(q) for all q in Q (design 2.2 lemma step 4)
    def f(self, R):
        m = 0
        for i, q in enumerate(self.Q):
            if panti(R, self.Lp[q]):
                m |= 1 << i
        return m

    def zsolve(self, R, allowed=None):
        ks = [k for k in range(self.na) if allowed is None or (allowed >> k) & 1]
        cols = [sum(((self.d[q] >> k) & 1) << i for i, q in enumerate(self.Q)) for k in ks]
        m = solve(cols, self.f(R))
        if m is None:
            return None
        return sum(1 << ks[j] for j in range(len(ks)) if (m >> j) & 1)

    def slot_of_E(self, k):
        return self.base[self.E[k]][0]

    def slot_of_q(self, q):
        s = 0
        while s + 1 < len(self.off) and self.off[s + 1] <= q:
            s += 1
        return s


def to_tableau_pauli(sites: dict, dmap, amap, sign=0):
    return pauli({(dmap(q) if kind == 'd' else amap(q)): l for (kind, q), l in sites.items()}, sign)


# ---------------------------------------------------------------- gate schedule and the L1 relation

def pauli_class(letter: str) -> str:
    """The class L1 gives the input operand of a controlled-letter gate (sysc_listing.ml:214-218)."""
    return letter


def schedule(rows, rank, bridge_sites=frozenset(), split=False):
    """ASAP layering of the two-qubit gates of a round.

    rows: list of (kind, id, sites).  rank: order in which the checks are placed (indices into rows).
    Rule: a gate of class c on qubit q is placed after every gate already placed on q with another class
    (so every L1 edge goes from an earlier-ranked check to a later-ranked one), on a layer where q and the
    check qubit are free.  split=True puts every gate on a bridge site after all other gates (open, bridge, close).
    Returns the gate list [(layer, row index, site, letter)].
    """
    busy = {}
    lastcls = {}
    gates = []
    first, last = {}, {}

    def place(ci, site, letter, floor):
        t = max(floor, last.get(ci, 0),
                max([v for c, v in lastcls.get(site, {}).items() if c != letter], default=0)) + 1
        b = busy.setdefault(site, set())
        while t in b:
            t += 1
        b.add(t)
        d = lastcls.setdefault(site, {})
        d[letter] = max(d.get(letter, 0), t)
        gates.append((t, ci, site, letter))
        first.setdefault(ci, t)
        last[ci] = t

    def earliest(ci, site, letter, floor):
        t = max(floor, last.get(ci, 0),
                max([v for c, v in lastcls.get(site, {}).items() if c != letter], default=0)) + 1
        b = busy.get(site, ())
        while t in b:
            t += 1
        return t

    late = []
    for ci in rank:
        sites = dict(rows[ci][2])
        rem = [s for s in sites if not (split and s in bridge_sites)]
        late += [(ci, s) for s in sites if split and s in bridge_sites]
        while rem:
            s = min(rem, key=lambda s: (earliest(ci, s, sites[s], 0), str(s)))
            place(ci, s, sites[s], 0)
            rem.remove(s)
    floor = max([g[0] for g in gates], default=0)
    for ci, s in late:
        place(ci, s, rows[ci][2][s], floor)
    return sorted(gates, key=lambda g: (g[0], g[1], str(g[2]))), first, last, floor


def l1_relation(gates):
    """The relation of sysc_listing.ml:262-296: edge A -> B when an operation of A precedes an operation of B
    with another Pauli class on a shared input qubit.  Returns (edges, acyclic?)."""
    seen = {}
    before = set()
    ids = set()
    for _, ci, site, letter in gates:
        ids.add(ci)
        for c in 'XYZ':
            if c != letter:
                for earlier in seen.get((site, c), ()):
                    if earlier != ci:
                        before.add((earlier, ci))
        seen.setdefault((site, letter), set()).add(ci)
    indeg = {i: 0 for i in ids}
    succ = {}
    for a, b in before:
        indeg[b] += 1
        succ.setdefault(a, []).append(b)
    ready = [i for i in ids if indeg[i] == 0]
    done = 0
    while ready:
        i = ready.pop()
        done += 1
        for b in succ.get(i, ()):
            indeg[b] -= 1
            if indeg[b] == 0:
                ready.append(b)
    return before, done == len(ids)


def run_round_gates(tab: Tableau, rows, gates, qmap, pool):
    """Runs one timed round on the tableau: one check qubit per row, taken from `pool` (tableau indices in |0>).

    A row whose sites are all Z is measured with CNOT site -> check and a Z readout; any other row with the
    check qubit in |+>, one controlled-letter gate per site and an X readout.  Returns {row index: outcome}.
    """
    per = {}
    for g in gates:
        per.setdefault(g[1], []).append(g)
    left = {ci: len(gs) for ci, gs in per.items()}
    cq = {}
    free = list(pool)
    out = {}
    for _, ci, site, letter in gates:
        allz = all(l == 'Z' for l in rows[ci][2].values())
        if ci not in cq:
            cq[ci] = free.pop()
            if not allz:
                tab.h(cq[ci])
        c, t = cq[ci], qmap(site)
        if allz:
            tab.cnot(t, c)
        elif letter == 'X':
            tab.cnot(c, t)
        elif letter == 'Z':
            tab.cz(c, t)
        else:
            tab.cy(c, t)
        left[ci] -= 1
        if left[ci] == 0:
            if not allz:
                tab.h(c)
            o = tab.measure(pauli({c: 'Z'}))
            if o:
                tab.xgate(c)
            out[ci] = o
            free.append(c)
    return out
