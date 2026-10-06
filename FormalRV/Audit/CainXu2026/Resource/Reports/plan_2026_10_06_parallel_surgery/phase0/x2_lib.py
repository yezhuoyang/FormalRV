"""Phase 0, item X2/X5: shared GF(2) helpers for skeleton surgery systems on LP24.

Everything is a Python integer used as a bit mask.  No dense matrix is built.  The LP24 rows are read through
scripts/program_sources.py by the loader of notes/R3_lp24_stats.py.

Vocabulary (design section 2.2; L = Library/2607.28605/source/main_PRX.tex):
  vertex      one data qubit q of Q; carries the new check N_q                      (L: V)
  hyperedge   one ancilla qubit: a_s for a base check s meeting Q, or a bridge b     (L: E)
  d           the boundary, vertex -> set of hyperedges                              (L: partial_1)
  cokernel    sets z of hyperedges met an even number of times by every vertex       (kernel of d^T)
"""
import os
import sys
sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, *(['..'] * 7)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(HERE, '..', 'notes'))
os.chdir(ROOT)
from R3_lp24_stats import load, N, K  # noqa: E402

OPP = {'X': 'Z', 'Z': 'X'}


def pc(m):
    return bin(m).count('1')


def bits(m):
    s = bin(m)[:1:-1]
    i = s.find('1')
    while i >= 0:
        yield i
        i = s.find('1', i + 1)


def rank(rows):
    piv = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            p = piv.get(h)
            if p is None:
                piv[h] = v
                break
            v ^= p
    return len(piv)


def dependencies(vecs):
    """Return (rank, basis of the linear dependencies among vecs as index masks)."""
    t = len(vecs)
    low = (1 << t) - 1
    piv = {}
    deps = []
    for i, v in enumerate(vecs):
        x = (v << t) | (1 << i)
        while x >> t:
            h = x.bit_length() - 1
            p = piv.get(h)
            if p is None:
                piv[h] = x
                break
            x ^= p
        else:
            deps.append(x & low)
    return len(piv), deps


def solve(rows, rhs):
    """One solution z of  pc(rows[i] & z) = rhs[i] (mod 2) for all i, or None.  rows are masks over unknowns."""
    piv = {}
    for r, b in zip(rows, rhs):
        x = (r << 1) | b
        while x >> 1:
            h = x.bit_length() - 1
            p = piv.get(h)
            if p is None:
                piv[h] = x
                break
            x ^= p
        else:
            if x & 1:
                return None
    z = 0
    for h in sorted(piv):
        x = piv[h]
        r = x >> 1
        low = r ^ (1 << (h - 1))
        if (pc(low & z) & 1) != (x & 1):
            z |= 1 << (h - 1)
    return z


class Part:
    """The skeleton of one block: measured rows of one Pauli type, no bridge."""

    def __init__(self, stab, log, typ, idx):
        self.typ, self.idx = typ, list(idx)
        self.rows = [log[typ][i] for i in self.idx]
        q = 0
        for r in self.rows:
            q |= r
        self.qmask = q
        self.qlist = list(bits(q))
        self.qpos = {b: i for i, b in enumerate(self.qlist)}
        self.checks = stab[OPP[typ]]
        self.elist = [s for s, c in enumerate(self.checks) if c & q]
        self.epos = {s: i for i, s in enumerate(self.elist)}

    def compress(self, mask):
        out = 0
        for b in bits(mask & self.qmask):
            out |= 1 << self.qpos[b]
        return out

    def columns(self):
        """One mask per hyperedge, over the local vertex index."""
        return [self.compress(self.checks[s]) for s in self.elist]

    def boundary(self):
        """One mask per vertex, over the local hyperedge index."""
        out = [0] * len(self.qlist)
        for j, c in enumerate(self.columns()):
            for v in bits(c):
                out[v] |= 1 << j
        return out


def lam_from_cokernel(n_edges, coker, d_rows):
    """Exact min nonzero weight of d u, when it is at most 3, from a cokernel basis.

    e_s is in the image of d  iff  no cokernel vector contains s.
    e_s + e_s' is in the image  iff  s and s' lie in the same cokernel vectors.
    Returns (lambda, coordinates giving weight 1, number of coordinate pairs giving weight 2).
    """
    sig = [0] * n_edges
    for k, z in enumerate(coker):
        for c in bits(z):
            sig[c] |= 1 << k
    ones = [c for c in range(n_edges) if sig[c] == 0]
    seen = {}
    for c in range(n_edges):
        seen.setdefault(sig[c], []).append(c)
    pairs = sum(len(v) * (len(v) - 1) // 2 for k, v in seen.items() if k != 0)
    if ones:
        return 1, ones, pairs
    if pairs:
        return 2, ones, pairs
    w = min(pc(r) for r in d_rows if r)
    return (w if w <= 3 else None), ones, pairs


def check_relations(stab_rows):
    """Basis of the dependencies among the base checks of one type (index masks)."""
    return dependencies(stab_rows)[1]


def project(mask, epos):
    out = 0
    for s in bits(mask):
        j = epos.get(s)
        if j is not None:
            out |= 1 << j
    return out


__all__ = ['load', 'N', 'K', 'OPP', 'pc', 'bits', 'rank', 'dependencies', 'solve', 'Part',
           'lam_from_cokernel', 'check_relations', 'project', 'ROOT']
