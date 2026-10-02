"""Independent numerical test of a compiled artifact (version 2).

Simulates the gate-level circuit that the pass chain produces from a `.qppm` program (after
instantiation, synthesis by a policy, VM scoping and allocation), with the semantics of
`Circ.toBaseCom`:

  X/H/CX           the usual gates
  RZ q k           diag(1, exp(-i*pi/2^k))
  M q c            measure q; on outcome 1 flip wire c
  IF c ... END     run the body when wire c reads 1

Every wire is in exactly one of three places:
  bits    a definite classical value (default 0)
  local   an unentangled single-qubit pure state (2-vector)
  dense   an entangled register, a dense vector over `active`
After every measurement, each non-data active wire that has become a product with the rest is
factored out by an SVD; the discarded second singular values are summed in `lost`, which bounds
the state-vector error this truncation introduces (it stays at floating-point level).
Measurements are sampled with their Born probabilities; every trajectory's data state is compared
with the exact source circuit.  The proved bound concerns the average over trajectories, which is
within the bound whenever every trajectory is (convexity of the trace distance).
"""
import sys, math, cmath, random
import numpy as np

NDATA = 3
HM = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2)
XM = np.array([[0, 1], [1, 0]], dtype=complex)
E0 = np.array([1, 0], dtype=complex)
E1 = np.array([0, 1], dtype=complex)


def parse(path):
    root = []
    stack = [root]
    for ln, line in enumerate(open(path), 1):
        t = line.split()
        if not t:
            continue
        if t[0] == 'IF':
            node = ('IF', int(t[1]), [], ln)
            stack[-1].append(node)
            stack.append(node[2])
        elif t[0] == 'END':
            stack.pop()
        else:
            stack[-1].append((t[0],) + tuple(int(x) for x in t[1:]) + (ln,))
    assert len(stack) == 1
    return root


_idx = {}


def idx(n):
    a = _idx.get(n)
    if a is None:
        a = _idx[n] = np.arange(n)
    return a


class Sim:
    def __init__(self, data_vec, rng):
        self.active = list(range(NDATA))
        self.psi = np.array(data_vec, dtype=complex)
        self.bits = {}
        self.local = {}
        self.rng = rng
        self.maxactive = NDATA
        self.lost = 0.0
        self.factored = 0

    def pos(self, w):
        try:
            return self.active.index(w)
        except ValueError:
            return -1

    def classical(self, w):
        return self.pos(w) < 0 and w not in self.local

    def take_local(self, w):
        if w in self.local:
            return self.local.pop(w)
        return E1.copy() if self.bits.pop(w, 0) else E0.copy()

    def put_local(self, w, v):
        if v[1] == 0:
            self.bits[w] = 0
        elif v[0] == 0:
            self.bits[w] = 1
        else:
            self.local[w] = v

    def activate(self, w):
        p = self.pos(w)
        if p >= 0:
            return p
        self.psi = np.kron(self.take_local(w), self.psi)
        self.active.append(w)
        self.maxactive = max(self.maxactive, len(self.active))
        return len(self.active) - 1

    def one(self, w, U):
        p = self.pos(w)
        if p >= 0:
            I = idx(len(self.psi))
            bit = (I >> p) & 1
            partner = self.psi[I ^ (1 << p)]
            self.psi = np.where(bit == 0, U[0, 0] * self.psi + U[0, 1] * partner,
                                U[1, 0] * partner + U[1, 1] * self.psi)
        else:
            self.put_local(w, U @ self.take_local(w))

    def x(self, w):
        if self.classical(w):
            self.bits[w] = 1 - self.bits.get(w, 0)
        else:
            self.one(w, XM)

    def h(self, w):
        self.one(w, HM)

    def rz(self, w, k):
        self.one(w, np.array([[1, 0], [0, cmath.exp(-1j * math.pi / 2 ** k)]], dtype=complex))

    def cx(self, c, t):
        if self.classical(c):
            if self.bits.get(c, 0):
                self.x(t)
            return
        pc = self.activate(c)
        pt = self.activate(t)
        I = idx(len(self.psi))
        src = np.where((I >> pc) & 1, I ^ (1 << pt), I)
        self.psi = self.psi[src]

    def measure(self, q, c):
        if self.classical(q):
            o = self.bits.get(q, 0)
        elif q in self.local:
            v = self.local.pop(q)
            p1 = abs(v[1]) ** 2 / (abs(v[0]) ** 2 + abs(v[1]) ** 2)
            o = 1 if self.rng.random() < p1 else 0
            self.bits[q] = o
        else:
            p = self.pos(q)
            I = idx(len(self.psi))
            one = ((I >> p) & 1) == 1
            p1 = float(np.sum(np.abs(self.psi[one]) ** 2))
            o = 1 if self.rng.random() < p1 else 0
            sub = self.psi[one if o else ~one]
            self.psi = sub / np.linalg.norm(sub)
            self.active.pop(p)
            self.bits[q] = o
            self.factor()
        if o:
            self.x(c)
        return o

    def factor(self):
        p = len(self.active) - 1
        while p >= NDATA:
            n = len(self.active)
            T = np.moveaxis(self.psi.reshape((2,) * n), n - 1 - p, 0).reshape(2, -1)
            u, s, vh = np.linalg.svd(T, full_matrices=False)
            if s[1] < 1e-12:
                w = self.active.pop(p)
                self.lost += float(s[1])
                self.factored += 1
                rest = vh[0]
                self.psi = rest / np.linalg.norm(rest)
                self.put_local(w, u[:, 0].copy())
            p -= 1

    def definite(self, w):
        assert self.classical(w), "record wire is not classical"
        return self.bits.get(w, 0)


COVER = set()
MAXACTIVE = 20


class Leak(Exception):
    pass


def run(prog, sim, stats):
    for op in prog:
        k = op[0]
        COVER.add(op[-1])
        if len(sim.active) > MAXACTIVE:
            raise Leak(f'more than {MAXACTIVE} entangled wires at line {op[-1]}')
        if k == 'X':
            sim.x(op[1])
        elif k == 'H':
            sim.h(op[1])
        elif k == 'RZ':
            sim.rz(op[1], op[2])
        elif k == 'CX':
            sim.cx(op[1], op[2])
        elif k == 'M':
            sim.measure(op[1], op[2])
            stats['meas'] += 1
        elif k == 'IF':
            if sim.definite(op[1]):
                run(op[2], sim, stats)
        else:
            raise ValueError(op)


def reduced_data(sim):
    n = len(sim.active)
    assert sim.active[:NDATA] == list(range(NDATA)), sim.active[:NDATA]
    M = sim.psi.reshape(2 ** (n - NDATA), 2 ** NDATA)
    return M.T @ M.conj(), n - NDATA


def cphase(n, c, t, k):
    U = np.eye(2 ** n, dtype=complex)
    for i in range(2 ** n):
        if (i >> c) & 1 and (i >> t) & 1:
            U[i, i] = cmath.exp(-1j * math.pi / 2 ** k)
    return U


def h(n, q):
    U = np.zeros((2 ** n, 2 ** n), complex)
    for i in range(2 ** n):
        for j in range(2 ** n):
            if (i ^ j) & ~(1 << q) == 0:
                U[i, j] = HM[(i >> q) & 1, (j >> q) & 1]
    return U


def source_unitary():
    n = NDATA
    ops = [h(n, 0), cphase(n, 1, 0, 3), cphase(n, 2, 0, 4), h(n, 1), cphase(n, 2, 1, 3)]
    U = np.eye(2 ** n, dtype=complex)
    for O in ops:
        U = O @ U
    return U


def trace_distance(r1, r2):
    return 0.5 * np.sum(np.abs(np.linalg.eigvalsh(r1 - r2)))


def main(path, bound, runs=6, seed=1):
    prog = parse(path)
    U = source_unitary()
    rng = random.Random(seed)
    nrng = np.random.default_rng(seed)
    worst = 0.0
    for r in range(runs):
        v = nrng.normal(size=2 ** NDATA) + 1j * nrng.normal(size=2 ** NDATA)
        v /= np.linalg.norm(v)
        sim = Sim(v, rng)
        stats = {'meas': 0}
        run(prog, sim, stats)
        rho, junk = reduced_data(sim)
        ideal = U @ v
        td = trace_distance(rho, np.outer(ideal, ideal.conj()))
        worst = max(worst, td)
        print(f"  run {r}: measurements {stats['meas']}, max entangled {sim.maxactive}, "
              f"factored {sim.factored} (lost {sim.lost:.1e}), still entangled {junk}, "
              f"trace distance {td:.3e}", flush=True)
    print(f"{path.split('/')[-1]}: worst trace distance {worst:.3e}; proved bound (eps/2) "
          f"{bound / 2:.3e}; {'WITHIN' if worst <= bound / 2 else 'VIOLATED'}")
    return worst


if __name__ == '__main__':
    main(sys.argv[1], float(sys.argv[2]), runs=int(sys.argv[3]) if len(sys.argv) > 3 else 6)
