"""Phase 0, item X4: whose problem the mixed X/Z layers of the adder are (COUNTED on the .qec index formulas).

Uses the layer generator of notes/R4_program_demand_model.py (the index formulas of the installed
CainXu2026.qec at the RSA-2048 paper point; that module's own report is suppressed here) and counts, per
LP24 block and per layer, the Pauli letter of every data factor under several readings:

  ours        teleport Z[a] Z[b] X[t]            (.qec joined text l. 7193, 7201, 7209)
  ours fix 1  first merges of the three fix-ups: Z[b], Z[a], Z[a]          (l. 7247, 7277, and the third arm)
  ours fix 2  second merges: X[t], X[t], Z[b]                              (l. 7255, 7285, and the third arm)
  CCZ         every data factor Z (the paper's sentence, main.tex l. 763-764, read as a CCZ gate)

It then asks whether a fixed storage choice per logical qubit (normal, or with the roles of the code's X
and Z rows exchanged) can make every block of every layer one-letter (a parity union-find), how many logical
Hadamards the CCZ reading needs, and what splitting a layer by letter costs in windows at t factors per block.

Pure integer arithmetic on a few 10^4 tuples; a few MB; a few seconds.
Run from the repository root:  python <this file>
"""
import contextlib
import io
import sys
from collections import Counter, defaultdict
from math import ceil

sys.dont_write_bytecode = True
sys.path.insert(0, 'FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/notes')
with contextlib.redirect_stdout(io.StringIO()):
    import R4_program_demand_model as R4  # noqa: E402

K = R4.K
REGS = (('w', R4.wBase), ('p', R4.pBase))


def factors(layer, reading):
    """List of (logical qubit, letter) of the data factors of one layer under a reading."""
    _, kind, gates = layer
    out = []
    for g in gates:
        if kind == 'C':
            c, t = g
            out += [(c, 'Z'), (t, 'Z' if reading == 'CCZ' else 'X')]
            continue
        a, b, t = g
        if reading == 'ours':
            out += [(a, 'Z'), (b, 'Z'), (t, 'X')]
        elif reading == 'fix1':
            out += [(b, 'Z'), (a, 'Z')]
        elif reading == 'fix2':
            out += [(t, 'X'), (b, 'Z')]
        else:
            out += [(a, 'Z'), (b, 'Z'), (t, 'Z')]
    return out


def per_block(fs, dual=None):
    z, x = Counter(), Counter()
    for q, letter in fs:
        if dual and q in dual:
            letter = 'X' if letter == 'Z' else 'Z'
        (z if letter == 'Z' else x)[q // K] += 1
    return z, x


def mixed_layers(layers, reading, kinds, dual=None):
    n = tot = pairs = 0
    for l in layers:
        if l[1] not in kinds:
            continue
        tot += 1
        z, x = per_block(factors(l, reading), dual)
        m = sum(1 for b in z if x[b])
        n += m > 0
        pairs += m
    return n, tot, pairs


class Parity:
    def __init__(self):
        self.p = {}
        self.d = {}

    def find(self, a):
        if a not in self.p:
            self.p[a] = a
            self.d[a] = 0
            return a, 0
        path = []
        while self.p[a] != a:
            path.append(a)
            a = self.p[a]
        acc = 0
        for n in reversed(path):
            acc ^= self.d[n]
            self.d[n] = acc
            self.p[n] = a
        return a, (self.d[path[0]] if path else 0)

    def union(self, a, b, par):
        ra, da = self.find(a)
        rb, db = self.find(b)
        if ra == rb:
            return (da ^ db) == par
        self.p[ra] = rb
        self.d[ra] = da ^ db ^ par
        return True


def storage_choice(layers, kinds):
    """dual[q] xor c[block, layer] = [letter of q in the layer is X]; returns (violated constraints, total)."""
    uf = Parity()
    bad = tot = 0
    for li, l in enumerate(layers):
        if l[1] not in kinds:
            continue
        for q, letter in factors(l, 'ours'):
            tot += 1
            if not uf.union(('q', q), ('c', q // K, li), 1 if letter == 'X' else 0):
                bad += 1
    return bad, tot


def majority_dual(layers):
    role = defaultdict(lambda: [0, 0])
    for l in layers:
        for q, letter in factors(l, 'ours'):
            role[q][letter == 'X'] += 1
    return {q for q, (z, x) in role.items() if x > z}


def hadamards(layers, kinds):
    """CCZ reading: a target must be in the Hadamard frame, a control in the plain frame; H when it changes."""
    state = {}
    n = 0
    hl = 0
    for l in layers:
        if l[1] not in kinds:
            continue
        need = 0
        for q, letter in factors(l, 'ours'):
            want = letter == 'X'
            if state.get(q, False) != want:
                state[q] = want
                need += 1
        n += need
        hl += need > 0
    tail = sum(1 for v in state.values() if v)
    return n + tail, hl + (tail > 0)


def windows(layers, kinds, t, split):
    tot = 0
    for l in layers:
        if l[1] not in kinds:
            continue
        z, x = per_block(factors(l, 'ours'))
        if split:
            tot += max(ceil(z[b] / t) + ceil(x[b] / t) for b in set(z) | set(x))
        else:
            tot += max(ceil((z[b] + x[b]) / t) for b in set(z) | set(x))
    return tot


def main():
    for tag, base in REGS:
        layers = R4.qcla_layers(base, R4.ancZone)
        nt = sum(len(l[2]) for l in layers if l[1] == 'T')
        print('== adder on register %s: %d Toffoli layers (%d Toffolis), %d CX layers'
              % (tag, sum(l[1] == 'T' for l in layers), nt, sum(l[1] == 'C' for l in layers)))
        for reading, text in (('ours', 'our teleport Z[a] Z[b] X[t]'),
                              ('fix1', 'our fix-ups, first merges Z[b] Z[a] Z[a]'),
                              ('fix2', 'our fix-ups, second merges X[t] X[t] Z[b]'),
                              ('CCZ', 'all data factors Z (paper sentence read as CCZ)')):
            n, tot, pairs = mixed_layers(layers, reading, 'T')
            print('   Toffoli layers with a block that holds both letters, %-48s: %2d of %d  (%d block-layers)'
                  % (text, n, tot, pairs))
        n, tot, pairs = mixed_layers(layers, 'ours', 'C')
        print('   CX layers (control Z, target X) with a block that holds both letters: %d of %d' % (n, tot))
        for kinds, text in (('T', 'Toffoli layers only'), ('TC', 'Toffoli and CX layers')):
            bad, tot = storage_choice(layers, kinds)
            print('   fixed storage choice per logical qubit, %s: %s (%d of %d factor constraints close an odd cycle)'
                  % (text, 'exists' if bad == 0 else 'does not exist', bad, tot))
        dual = majority_dual(layers)
        n, tot, pairs = mixed_layers(layers, 'ours', 'T', dual)
        print('   heuristic storage choice (exchange X and Z rows on the %d qubits that are targets more often than '
              'controls): mixed Toffoli layers %d of %d' % (len(dual), n, tot))
        h, hl = hadamards(layers, 'T')
        print('   CCZ reading: logical Hadamards needed around the Toffoli layers, applied only when a qubit changes '
              'role: %d in %d layers (2 per Toffoli would be %d)' % (h, hl, 2 * nt))
        for t in (1, 3, 8, 64, 256, 1160, 1480):
            a = windows(layers, 'T', t, False)
            b = windows(layers, 'T', t, True)
            print('   t = %4d factors per block per window: Toffoli teleport windows, mixed letters allowed %6d; '
                  'split by letter %6d (x%.3f)' % (t, a, b, b / a))
    layers = R4.qcla_layers(R4.wBase, R4.ancZone)
    g1 = next(l for l in layers if l[0] == 'G s=1')[2]
    g2 = next(l for l in layers if l[0] == 'G s=2')[2]
    c1 = next(g for g in g1 if g[2] // K == g[0] // K)
    c2 = next(g for g in g2 if g[0] // K == g[2] // K and any(h[2] == g[0] for h in g1)
              and any(h[2] == g[2] and h[2] // K == g[2] // K for h in g1))
    print('witness of the odd cycle (register w): in G s=1 logical %d and logical %d are both targets in block %d; '
          'in G s=2 the Toffoli %s has %d as a control and %d as its target'
          % (c2[0], c2[2], c2[0] // K, c2, c2[0], c2[2]))
    del c1


if __name__ == '__main__':
    main()
