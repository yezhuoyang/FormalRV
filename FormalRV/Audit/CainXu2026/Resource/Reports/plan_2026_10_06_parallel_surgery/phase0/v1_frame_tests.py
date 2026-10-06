"""Phase 0 item V1 (b): the frame rule of design section 2.4 on the corpus [[4,2,2]] code, tests T2 and T3.

Exact stabilizer simulation on every outcome branch.  The data starts in the state that pairs every logical
qubit with a reference qubit (stabilizers: the checks, logX[i] x X_ref, logZ[i] x Z_ref), so one run covers
every input state.  Each window: system ancilla in |0>, r rounds of the merged rows, Z readout of the ancilla.

Checked on every branch:
  O  the record of product j (parity of its new checks) is the value of the product after the window;
  C  every base check has a definite value after the window (the data is in a syndrome space of the code);
  R  that value against the reference rule: as written (readout of a_s) and corrected (old value xor readout);
  F  every preserved logical operator (a basis of the logical operators that commute with all measured products)
     against three frame predictions:
       lemma    z_G . readout, z_G solved from z . d(q) = f_G(q) (design 2.2, lemma step 4);
       written  the Pauli frame built from the rows the design prescribes: `by` rows for declared logical rows
                that commute with the measured set, `fix bridge` rows with the selector solved exactly;
       bridge-only  as written, but every `fix bridge` selector is its bridge bit alone (the shape of example 3).

Run: python v1_frame_tests.py        (about 4 minutes, under 100 MB; prints every number of V1.md section 3)
"""
from __future__ import annotations

import sys
import time

import v1_lib as L
from v1_lib import pc, pmul, panti, pauli, Tableau, Window

TOY = L.load_code(L.TOY_QEC, 'FourTwoTwo')
L.check_code(TOY)


# ---------------------------------------------------------------- experiment

class Setup:
    def __init__(self, blocks, windows):
        self.blocks, self.windows = blocks, windows
        self.nd = sum(b.n for b in blocks)
        self.nr = sum(b.k for b in blocks)
        self.abase = []
        o = self.nd + self.nr
        for w in windows:
            self.abase.append(o)
            o += w.na
        self.pool0 = o
        self.npool = max(len(w.rows()) for w in windows)
        self.n = o + self.npool
        w0 = windows[0]
        self.base = w0.base
        # the generators of the initial state and the labelled logical generators
        self.gens = []
        r = self.nd
        for s, b in enumerate(blocks):
            for i in range(b.k):
                xr, zr = pauli({r: 'X'}), pauli({r: 'Z'})
                self.gens.append((s, 'X', i, w0.logx[s][i], pmul(w0.logx[s][i], xr)))
                self.gens.append((s, 'Z', i, w0.logz[s][i], pmul(w0.logz[s][i], zr)))
                r += 1
        self.pres_all = self.preserved(windows)

    def preserved(self, windows):
        """A basis of the logical operators (products of declared rows) that commute with every measured product."""
        tests = [pj for w in windows for pj in w.P]
        cols = [sum(panti(g[3], pj) << j for j, pj in enumerate(tests)) for g in self.gens]
        out = []
        for m in L.kernel(cols):
            gd = gc = (0, 0, 0)
            lab = []
            for i, g in enumerate(self.gens):
                if (m >> i) & 1:
                    gd, gc = pmul(gd, g[3]), pmul(gc, g[4])
                    lab.append('%s[%d.%d]' % (g[1], g[0], g[2]))
            out.append((''.join(lab), gd, gc))
        return out


def run(setup: Setup, rounds: int, chooser, mode='rows', rank_fn=None, split=False, gate_edit=None):
    t = Tableau(setup.n, chooser)
    for _, _, st in setup.base:
        t.measure(st, force=0)
    for g in setup.gens:
        t.measure(g[4], force=0)
    res = {'readout': [], 'record': [], 'P_after': [], 'deform_first': [], 'stable': True, 'ref_trace': []}
    for wi, w in enumerate(setup.windows):
        ab = setup.abase[wi]
        rows = w.rows()
        amap = lambda k, ab=ab: ab + k
        qmap = lambda site, ab=ab: site[1] if site[0] == 'd' else ab + site[1]
        prev = None
        for _ in range(rounds):
            if mode == 'rows':
                out = {ci: t.measure(L.to_tableau_pauli(sites, lambda q: q, amap)) for ci, (_, _, sites) in enumerate(rows)}
            else:
                rank = rank_fn(w, rows)
                bs = frozenset(('a', w.nE + b) for b in range(w.nB))
                gates, _, _, _ = L.schedule(rows, rank, bs, split)
                if gate_edit:
                    gates = gate_edit(w, rows, gates)
                out = L.run_round_gates(t, rows, gates, qmap, range(setup.pool0, setup.pool0 + setup.npool))
            if prev is None:
                res['deform_first'].append({rows[ci][1]: o for ci, o in out.items() if rows[ci][0] == 'deform'})
            elif prev != out:
                res['stable'] = False
            prev = out
        newo = {rows[ci][1]: o for ci, o in prev.items() if rows[ci][0] == 'new'}
        res['record'].append([sum(newo[q] for i, q in enumerate(w.Q) if (u >> i) & 1) % 2 for u in w.u])
        ro = 0
        for k in range(w.na):
            ro |= t.measure(pauli({ab + k: 'Z'})) << k
        res['readout'].append(ro)
        res['P_after'].append([t.peek(pj) for pj in w.P])
        res['ref_trace'].append([t.peek(st) for _, _, st in setup.base])
    res['stab'] = [t.peek(st) for _, _, st in setup.base]
    res['pres'] = [t.peek(g[2]) for g in setup.pres_all]
    return res


# ---------------------------------------------------------------- the frame rows

def conj_row(w: Window, s, l, i):
    return (w.logz if l == 'X' else w.logx)[s][i]


def slot_E_mask(w: Window, s):
    return sum(1 << k for k in range(w.nE) if w.slot_of_E(k) == s)


def written_rows(setup: Setup, w: Window, bridge_only=False):
    """The rows the design prescribes (2.4 item 4, 3.1 `by`, `fix bridge`), with their anomalies."""
    by = []
    notes = []
    for s, l, i, gd, _ in setup.gens:
        if any(panti(gd, pj) for pj in w.P) or w.f(gd) == 0:
            continue
        z = w.zsolve(gd, allowed=slot_E_mask(w, s))
        if z is None:
            notes.append('no part-level `by` row exists for %s[%d.%d]' % (l, s, i))
            continue
        by.append((s, l, i, z))
    pres = setup.preserved([w])
    fix = []
    for b in range(w.nB):
        Fb = w.Lof(w.U[b])
        if bridge_only:
            fix.append((b, Fb, 1 << (w.nE + b)))
            continue
        cols = [sum(panti(w.Lof(w.U[c]), g[1]) << c for c in range(w.nB)) for g in pres]
        m = L.solve(cols, 1 << b)
        if m is None:
            notes.append('no preserved operator is dual to bridge %d' % b)
            continue
        G = (0, 0, 0)
        for i, g in enumerate(pres):
            if (m >> i) & 1:
                G = pmul(G, g[1])
        sel = w.zsolve(G)
        for s, l, i, z in by:
            if panti(conj_row(w, s, l, i), G):
                sel ^= z
        fix.append((b, Fb, sel))
    return by, fix, notes


def written_frame(w: Window, by, fix, ro):
    F = (0, 0, 0)
    for s, l, i, z in by:
        if pc(z & ro) & 1:
            F = pmul(F, conj_row(w, s, l, i))
    for b, Fb, sel in fix:
        if pc(sel & ro) & 1:
            F = pmul(F, Fb)
    return F


def label_of(w: Window, F):
    out = []
    for s in range(len(w.blocks)):
        for i in range(w.blocks[s].k):
            if panti(F, w.logx[s][i]):
                out.append('Z[%d.%d]' % (s, i))
            if panti(F, w.logz[s][i]):
                out.append('X[%d.%d]' % (s, i))
    return ''.join(out) or 'I'


def anc_names(w: Window, z):
    out = []
    for k in range(w.na):
        if (z >> k) & 1:
            if k < w.nE:
                s = w.slot_of_E(k)
                loc = [kk for kk in range(w.nE) if w.slot_of_E(kk) == s].index(k)
                out.append('%d.a[%d]' % (s, loc))
            else:
                out.append('bridge[%d]' % (k - w.nE))
    return ' '.join(out)


def print_system(setup: Setup, w: Window):
    """The window in the row vocabulary of design 3.1 (slot-qualified indices), for the report."""
    print('    Q = %s  letters %s' % (w.Q, ''.join(w.L[q] for q in w.Q)))
    print('    E = %d  bridges = %d  dim K = %d  dim W = %d  dim U = %d' % (w.nE, w.nB, len(w.K), len(w.W), len(w.U)))
    for q in w.Q:
        s = w.slot_of_q(q)
        print('    new %s[%d.%d] X on {%s}' % (w.L[q], s, q - w.off[s], anc_names(w, w.d[q])))
    for k, bi in enumerate(w.E):
        s, i, _ = w.base[bi]
        print('    deform %d.%d Z[%s]' % (s, i, anc_names(w, 1 << k)))
    for j, u in enumerate(w.u):
        print('    product[%d] = new over data qubits %s' % (j, [w.Q[i] for i in range(len(w.Q)) if (u >> i) & 1]))
    by, fix, notes = written_rows(setup, w)
    for s, l, i, z in by:
        print('    by %s[%d.%d] %s' % (l, s, i, anc_names(w, z)))
    for b, Fb, sel in fix:
        print('    fix bridge[%d] %s on %s' % (b, label_of(w, Fb), anc_names(w, sel)))
    for n in notes:
        print('    NOTE %s' % n)
    print('    corrected frame rows (one per preserved operator with a non-zero row):')
    for lab, gd, _ in setup.preserved([w]):
        z = w.zsolve(gd)
        if z:
            print('      by %s %s' % (lab, anc_names(w, z)))


# ---------------------------------------------------------------- evaluation

def evaluate(name, blocks, windows, rounds=(1, 2), mode='rows', rank_fn=None, split=False, gate_edit=None, show=True):
    setup = Setup(blocks, windows)
    single = len(windows) == 1
    stats = {}
    first_fail = {}
    for r in rounds:
        k, results = L.all_branches(lambda ch: run(setup, r, ch, mode, rank_fn, split, gate_edit))
        c = dict(branches=len(results), O=0, C=0, stable=0, R_written=0, R_corrected=0, F_lemma=0, F_written=0,
                 F_bridge_only=0, deform_first=0)
        if single:
            w = windows[0]
            by, fix, _ = written_rows(setup, w)
            by2, fix2, _ = written_rows(setup, w, bridge_only=True)
        for res in results:
            ok = all(res['P_after'][wi][j] == res['record'][wi][j]
                     for wi, w_ in enumerate(windows) for j in range(len(w_.P)))
            c['O'] += ok
            if not ok:
                first_fail.setdefault('O', res)
            c['C'] += all(v is not None for v in res['stab'])
            c['stable'] += res['stable']
            # reference rule
            written, corrected = [], []
            okd = True
            for bi in range(len(setup.base)):
                last, acc = 0, 0
                for wi, w_ in enumerate(windows):
                    if bi in w_.ei:
                        bit = (res['readout'][wi] >> w_.ei[bi]) & 1
                        # the deformed check must return the value the base check had at entry
                        entry = acc
                        if res['deform_first'][wi].get(bi) != entry:
                            okd = False
                        last = bit
                        acc ^= bit
                written.append(last)
                corrected.append(acc)
            c['deform_first'] += okd
            okw = res['stab'] == written
            c['R_written'] += okw
            if not okw:
                first_fail.setdefault('R_written', (res, written))
            c['R_corrected'] += res['stab'] == corrected
            # frame
            lem = []
            for lab, gd, _ in setup.pres_all:
                bit = 0
                for wi, w_ in enumerate(windows):
                    z = w_.zsolve(gd)
                    assert z is not None, 'lemma step 4: no frame row exists'
                    bit ^= pc(z & res['readout'][wi]) & 1
                lem.append(bit)
            c['F_lemma'] += res['pres'] == lem
            if single:
                F = written_frame(w, by, fix, res['readout'][0])
                pw = [panti(F, gd) for _, gd, _ in setup.pres_all]
                okf = res['pres'] == pw
                c['F_written'] += okf
                if not okf:
                    first_fail.setdefault('F_written', (res, pw))
                F2 = written_frame(w, by2, fix2, res['readout'][0])
                okb = res['pres'] == [panti(F2, gd) for _, gd, _ in setup.pres_all]
                c['F_bridge_only'] += okb
                if not okb:
                    first_fail.setdefault('F_bridge_only', (res, [panti(F2, gd) for _, gd, _ in setup.pres_all]))
        stats[r] = (k, c)
    if show:
        print('%s  [%s]' % (name, mode))
        if single and mode == 'rows':
            print_system(setup, windows[0])
        for r, (k, c) in stats.items():
            n = c['branches']
            line = '    rounds=%d random bits=%d branches=%d | O %d  C %d  round-stable %d  deformed-first %d | R written %d  R corrected %d | F lemma %d' % (
                r, k, n, c['O'], c['C'], c['stable'], c['deform_first'], c['R_written'], c['R_corrected'], c['F_lemma'])
            if single:
                line += '  F written %d  F bridge-only %d' % (c['F_written'], c['F_bridge_only'])
            print(line)
        for key in ('F_written', 'F_bridge_only', 'R_written'):
            if key in first_fail:
                res, pred = first_fail[key]
                if key == 'R_written':
                    print('    first failing branch of %s: readouts %s  check values %s  rule says %s' % (
                        key, res['readout'], res['stab'], pred))
                else:
                    labs = [g[0] for g in setup.pres_all]
                    bad = [(labs[i], res['pres'][i], pred[i]) for i in range(len(labs)) if res['pres'][i] != pred[i]]
                    print('    first failing branch of %s: readout %s  (operator, simulated sign bit, predicted) %s' % (
                        key, [bin(x) for x in res['readout']], bad))
    return stats


def rank_base_then_new(w, rows):
    """Order B': base rows in declared order, then the new checks without a bridge site, then those with one."""
    base = [i for i, r in enumerate(rows) if r[0] != 'new']
    nb = [i for i, r in enumerate(rows) if r[0] == 'new' and not any(s[0] == 'a' and s[1] >= w.nE for s in r[2])]
    br = [i for i, r in enumerate(rows) if r[0] == 'new' and any(s[0] == 'a' and s[1] >= w.nE for s in r[2])]
    return base + nb + br


def rank_new_then_base(w, rows):
    return [i for i, r in enumerate(rows) if r[0] == 'new'] + [i for i, r in enumerate(rows) if r[0] != 'new']


def crossed(w, rows, gates):
    """Mutant 20: one new check and one deformed check cross on their two shared qubits (serial otherwise)."""
    new = next(i for i, r in enumerate(rows) if r[0] == 'new')
    a = next(s for s in rows[new][2] if s[0] == 'a' and s[1] < w.nE)
    dq = next(s for s in rows[new][2] if s[0] == 'd')
    de = next(i for i, r in enumerate(rows) if r[0] == 'deform' and a in r[2])
    seq = []
    for ci in range(len(rows)):
        if ci in (new, de):
            continue
        seq += [(ci, s, l) for s, l in rows[ci][2].items()]
    seq.append((new, dq, rows[new][2][dq]))
    seq += [(de, s, l) for s, l in rows[de][2].items()]
    seq += [(new, s, l) for s, l in rows[new][2].items() if s != dq]
    return [(t + 1, ci, s, l) for t, (ci, s, l) in enumerate(seq)]


def main():
    t0 = time.time()
    T = TOY
    Z0, Z1, X0, X1 = (0, 'Z', 0), (0, 'Z', 1), (0, 'X', 0), (0, 'X', 1)
    inst = [
        ('T1  example 1: Z[0] and Z[1], one block', [T], [Window([T], [[Z0], [Z1]])]),
        ('T2a example 2: Z[0] only', [T], [Window([T], [[Z0]])]),
        ('T2b X-type set: X[0] only', [T], [Window([T], [[X0]])]),
        ('T2b2 X-type set: X[0] and X[1]', [T], [Window([T], [[X0], [X1]])]),
        ('T2c two-body product inside one block: Z[0]Z[1], Q = product row', [T], [Window([T], [[Z0, Z1]])]),
        ('T2c2 the same product, Q = union of the factor rows (one logical check)', [T],
         [Window([T], [[Z0, Z1]], q_mode='union')]),
        ('T2d two-body product inside one block: X[0]X[1], Q = product row', [T], [Window([T], [[X0, X1]])]),
        ('T3a Z[d.0] Z[p.0], two blocks, lightest bridge', [T, T], [Window([T, T], [[(0, 'Z', 0), (1, 'Z', 0)]])]),
        ('T3a2 the same, bridge row on data qubits {d.2, p.0}', [T, T],
         [Window([T, T], [[(0, 'Z', 0), (1, 'Z', 0)]], rho=[{2, 4}])]),
        ('T3b X[d.0] Z[p.0], two blocks', [T, T], [Window([T, T], [[(0, 'X', 0), (1, 'Z', 0)]])]),
        ('T3c shared factor: Z[a.0]Z[p1.0] and Z[a.0]Z[p2.0], three blocks, one bridge', [T, T, T],
         [Window([T, T, T], [[(0, 'Z', 0), (1, 'Z', 0)], [(0, 'Z', 0), (2, 'Z', 0)]])]),
        ('T3d two products with overlapping data rows: Z[d.0]Z[p1.0] and Z[d.1]Z[p2.0], two bridges', [T, T, T],
         [Window([T, T, T], [[(0, 'Z', 0), (1, 'Z', 0)], [(0, 'Z', 1), (2, 'Z', 0)]])]),
    ]
    seq = [
        ('S1  two windows in a row on one block: Z[0] only, then Z[0] only', [T],
         [Window([T], [[Z0]]), Window([T], [[Z0]])]),
        ('S2  two windows in a row: Z[0] and Z[1], then X[0] only', [T],
         [Window([T], [[Z0], [Z1]]), Window([T], [[X0]])]),
        ('S3  two windows in a row on two blocks: Z[d.0]Z[p.0], then Z[d.1]Z[p.1]', [T, T],
         [Window([T, T], [[(0, 'Z', 0), (1, 'Z', 0)]]), Window([T, T], [[(0, 'Z', 1), (1, 'Z', 1)]])]),
    ]
    print('== row level (projective measurement of each merged row), every branch ==')
    for name, blocks, wins in inst + seq:
        evaluate(name, blocks, wins, rounds=(1,) if name.startswith('S3') else (1, 2))
    print()
    print('== gate level, order B\' (base rows, new checks, bridged new checks last), every branch ==')
    for name, blocks, wins in inst + seq[:1]:
        evaluate(name, blocks, wins, rounds=(2,), mode='gates', rank_fn=rank_base_then_new)
    print()
    print('== gate level, open / bridge / close (all bridge-site gates after every other gate), every branch ==')
    for name, blocks, wins in inst[7:]:
        evaluate(name, blocks, wins, rounds=(2,), mode='gates', rank_fn=rank_base_then_new, split=True)
    print()
    print('== gate level, order A (new checks first, then base rows), every branch ==')
    for name, blocks, wins in (inst[1], inst[7], inst[10]):
        evaluate(name, blocks, wins, rounds=(2,), mode='gates', rank_fn=rank_new_then_base)
    print()
    print('== gate level, mutant 20 (a new check and a deformed check cross on their two shared qubits) ==')
    for name, blocks, wins in (inst[1], inst[7]):
        evaluate(name, blocks, wins, rounds=(2,), mode='gates', rank_fn=rank_base_then_new, gate_edit=crossed)
    print()
    print('letter-consistency refusals on the toy code (design 2.2):')
    for prods in ([[X0], [Z1]], [[X0], [Z0]]):
        try:
            Window([T], prods)
            print('   ', prods, 'accepted')
        except ValueError as e:
            print('   ', prods, 'refused:', e)
    print('elapsed %.1f s' % (time.time() - t0))


if __name__ == '__main__':
    sys.exit(main())
