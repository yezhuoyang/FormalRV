"""Design note D: first-order size of a support-hypergraph surgery system on LP24 (MODEL input).

For a set S of t same-type declared logical rows (rows 0..t-1 of the header basis), with Q the union of
their supports, this prints the sizes that the skeleton of the randomized construction of arXiv 2510.08523
(steps 1-4, `Library/2510.08523/source/main.tex:933-942`) would have BEFORE any distance boosting:

  new checks        = |Q|                                  one per data qubit of Q
  ancilla qubits    = (opposite-type checks meeting Q) + (logical checks)
  logical checks    = unwanted = dim ker(H_opp|Q) - dim(same-type stabilizers inside Q) - t
  naive logical-check weight = |conj_j & Q| for the conjugate rows of unmeasured logicals

It is linear algebra over GF(2) on Python integers as bit masks (no dense matrix, well under 1 GB).
It builds no system and proves nothing about distance.  Reads the stage through scripts/program_sources.py.
Run from the repository root: python <this file>
"""
import sys

sys.path.insert(0, '.')
sys.path.insert(0, 'FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/notes')
from R3_lp24_stats import load, pc, N, K  # noqa: E402


def rank(rows):
    piv = {}
    r = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            p = piv.get(h)
            if p is None:
                piv[h] = v
                r += 1
                break
            v ^= p
    return r


def main():
    stab, log = load()
    full = (1 << N) - 1
    rk = {t: rank(stab[t]) for t in 'XZ'}
    print('rank H_X, H_Z:', rk['X'], rk['Z'], ' k =', N - rk['X'] - rk['Z'])
    for typ, opp in (('X', 'Z'), ('Z', 'X')):
        for t in (1, 3, 8, 32, 64, 130, 256, 1160, 1480):
            q = 0
            for i in range(t):
                q |= log[typ][i]
            nq = pc(q)
            opp_rows = [s & q for s in stab[opp]]
            meet = sum(1 for s in opp_rows if s)
            ker = nq - rank(opp_rows)
            stab_in_q = rk[typ] - rank([s & (full ^ q) for s in stab[typ]])
            classes = ker - stab_in_q
            unwanted = classes - t
            ws = sorted(pc(log[opp][j] & q) for j in range(t, K))
            wtxt = '-' if not ws else '%d/%d/%d' % (ws[0], ws[len(ws) // 2], ws[-1])
            anc = meet + max(unwanted, 0)
            print('%s t=%4d |Q|=%4d opp checks meeting Q=%4d  logical classes in Q=%4d  unwanted=%4d  '
                  'ancilla qubits=%5d (%.2f n)  new checks=%4d  naive logical-check weight min/med/max=%s'
                  % (typ, t, nq, meet, classes, unwanted, anc, anc / N, nq, wtxt))


if __name__ == '__main__':
    main()
