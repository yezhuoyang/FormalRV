"""Phase 0, verification of item X1: independent re-checks of X1_lib / X1_systems.

  1. The LP24 header basis is symplectic (|logX[i] meet logZ[j]| is odd exactly when i = j) and every declared
     row commutes with every check of the other letter.  X1_lib.Part.as4 computes logical classes by pairing
     with the conjugate rows, so its class and unwanted-class counts are right only if this holds.
  2. dim K, the stabilizers supported in Q and the unwanted classes of named real windows, re-derived by rank
     formulas that do not use the logical basis and share no code with Part.as4:
         dim K        = |Q| - rank(H_other restricted to the columns of Q)
         stabs in Q   = rank(H_same) - rank(H_same restricted to the columns outside Q)
         unwanted     = dim K - stabs in Q - t
  3. With the path of a saved X1_systems.py output as argument: the section-2.3 summary recomputed for the
     16 random parts alone and for the distinct parts (the published summary mixes 12 hand-picked windows with
     the 16 random ones and counts repeated parts twice).

Reads only the LP24 component stage (11.5 MB) through the shared reader; bit masks; about 0.1 GB, under 1 minute.
Run: python X1_verify.py [saved output of X1_systems.py]
"""
import re
import sys
import time

sys.path.insert(0, __file__.rsplit('X1_verify.py', 1)[0] or '.')
import X1_lib as L  # noqa: E402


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


def weight2(stab, log):
    """4. The four distinct t = 64 parts where single-qubit rows (form F) do not cover every class: is the
    shortfall closed by rows of TWO data qubits?  A row {q1, q2} vanishes on the stabilizers supported in Q
    exactly when q1 and q2 lie in the same set of them.  Candidates: every eligible single qubit, and every
    pair inside a group of qubits with the same stabilizer-incidence vector (all pairs for groups of at most
    60 qubits, a chain otherwise).  Greedy by port sites, then weight.  The number of independent rows found
    is the exact rank of all rows of weight <= 2: a chain spans every pair of its group.  Only the port-site
    figure depends on the chain cut."""
    print('4. rows of weight <= 2 for the t = 64 parts without a single-qubit basis (form F incomplete)')

    class C:
        pass
    code = C()
    code.stab, code.log = stab, log
    code.qchk = {}
    for t in 'XZ':
        inc = [0] * L.N
        for e, s in enumerate(stab[t]):
            for q in L.bits(s):
                inc[q] |= 1 << e
        code.qchk[t] = inc
    cases = [('InitG tele blk 4, Z 339..402', 'Z', range(339, 403)),
             ('InitG fixW1 blk 4, Z 339..370', 'Z', range(339, 371)),
             ('CLevel s=2 tele blk 6, Z 2.. stride 8', 'Z', range(2, 2 + 8 * 64, 8)),
             ('PLevel s=3 fixW2 blk 7, Z 1375.. stride 2', 'Z', range(1375, 1480, 2))]
    for name, letter, idx in cases:
        P = L.Part(code, letter, list(idx)).as4()
        t = len(P.idxs)
        smask = (1 << t) - 1
        need = t + len(P.unwanted)
        sv, vec = {}, {}
        for k, s in enumerate(P.stab_in_Q):
            for q in L.bits(s):
                sv[q] = sv.get(q, 0) | (1 << k)
        for j, r in enumerate(P.rows):
            for q in L.bits(r):
                vec[q] = vec.get(q, 0) | (1 << j)
        for h, (c, u) in enumerate(P.unwanted):
            for q in L.bits(u):
                vec[q] = vec.get(q, 0) | (1 << (t + h))
        groups = {}
        for q in L.bits(P.Q):
            groups.setdefault(sv.get(q, 0), []).append(q)
        cand = [(vec.get(q, 0), (q,)) for q in groups.get(0, [])]
        cut = 0
        for s, qs in groups.items():
            if s == 0 or len(qs) < 2:
                continue
            if len(qs) <= 60:
                prs = [(a, b) for i, a in enumerate(qs) for b in qs[i + 1:]]
            else:
                cut += 1
                prs = list(zip(qs, qs[1:]))
            cand += [(vec.get(a, 0) ^ vec.get(b, 0), (a, b)) for a, b in prs]
        cand = [c for c in cand if c[0]]
        cand.sort(key=lambda c: ((c[0] & smask).bit_count(), len(c[1]), c[1]))
        piv, chosen = {}, []
        for v0, qs in cand:
            v = v0
            while v:
                h = v.bit_length() - 1
                p = piv.get(h)
                if p is None:
                    piv[h] = v
                    chosen.append((v0, qs))
                    break
                v ^= p
            if len(chosen) == need:
                break
        use = {}
        for _, qs in chosen:
            for q in qs:
                use[q] = use.get(q, 0) + 1
        inc = code.qchk[L.OPP[letter]]
        sites = [(v & smask).bit_count() for v, _ in chosen]
        print('   %-42s t %2d stabs in Q %3d need %4d rows; eligible single qubits %4d; groups of equal stabilizer '
              'incidence with >= 2 qubits %4d (cut to a chain: %d); candidates %6d; independent rows found %4d (%s); '
              'of them weight 2: %d; largest port sites of a row %d (bridge degree <= %d + weight); largest '
              'new-check weight %d'
              % (name, t, len(P.stab_in_Q), need, len(groups.get(0, [])),
                 sum(1 for s, qs in groups.items() if s and len(qs) >= 2), cut, len(cand), len(chosen),
                 'COMPLETE' if len(chosen) == need else 'short by %d' % (need - len(chosen)),
                 sum(1 for _, qs in chosen if len(qs) == 2), max(sites) if sites else 0, max(sites) if sites else 0,
                 max(1 + inc[q].bit_count() + use.get(q, 0) for q in L.bits(P.Q))))


def main():
    t0 = time.time()
    stab, log = L.load_lp24(L.read_program(L.REPO / L.LP24_STAGE))
    K, N = L.K, L.N
    full = (1 << N) - 1

    bad = 0
    for i in range(K):
        x = log['X'][i]
        for j in range(K):
            if ((x & log['Z'][j]).bit_count() & 1) != (i == j):
                bad += 1
    print('1. symplectic pairing of the header basis: %d of %d (i, j) pairs violate delta_ij' % (bad, K * K))
    bad = sum(1 for t, o in (('X', 'Z'), ('Z', 'X')) for r in log[t] for s in stab[o] if (r & s).bit_count() & 1)
    print('   declared rows that anticommute with a check of the other letter: %d' % bad)
    rk = {t: rank(stab[t]) for t in 'XZ'}
    print('   rank H_X %d, rank H_Z %d; n - rank H_X - rank H_Z = %d (k = %d)' % (rk['X'], rk['Z'], N - rk['X'] - rk['Z'], K))
    for t in 'XZ':
        w = sorted(r.bit_count() for r in log[t])
        print('   log%s row weights min/median/max %d/%d/%d; weight of row 0: %d' % (t, w[0], w[K // 2], w[-1], log[t][0].bit_count()))
    print('   weights of logZ[339..346]:', [log['Z'][i].bit_count() for i in range(339, 347)])

    print('2. rank formulas (no logical basis) against the figures X1.md prints in section 2.2')
    cases = [('InitG tele blk 3, Z 0..7', 'Z', range(0, 8), (639, 8, 0, 0)),
             ('InitG tele blk 4, Z 339..346', 'Z', range(339, 347), (2321, 476, 132, 336)),
             ('InitG tele blk 3, Z 0..63', 'Z', range(0, 64), (697, 64, 0, 0)),
             ('InitG tele blk 4, Z 339..402', 'Z', range(339, 403), (2739, 840, 424, 352)),
             ('InitG tele blk 6, X 0..63', 'X', range(0, 64), (335, 64, 0, 0)),
             ('InitG tele blk 3, Z all', 'Z', range(K), (4520, 2621, 1141, 0)),
             ('InitG tele blk 6, X all', 'X', range(K), (3854, 1955, 475, 0))]
    for name, letter, idx, want in cases:
        opp = L.OPP[letter]
        Q = 0
        for i in idx:
            Q |= log[letter][i]
        nQ = Q.bit_count()
        dimK = nQ - rank([s & Q for s in stab[opp]])
        sQ = rk[letter] - rank([s & (full & ~Q) for s in stab[letter]])
        unw = dimK - sQ - len(idx)
        got = (nQ, dimK, sQ, unw)
        print('   %-30s |Q| %4d dim K %4d stabs in Q %4d unwanted %4d   X1.md: %s   %s'
              % (name, nQ, dimK, sQ, unw, want, 'equal' if got == want else 'DIFFERENT'))

    weight2(stab, log)
    if len(sys.argv) > 1:
        print('3. summary of X1_systems.py output %s, by subset' % sys.argv[1])
        pat = re.compile(r'^  (.{34}) ([XZ]) t=(\d+)\s+(.{18}) \|Q\|\s*(\d+) \|E\|\s*(\d+) cok\s*(\d+) \| dimK\s*(\d+) stabQ\s*(\d+) '
                         r'unwanted\s*(\d+) .*? new-check wt max (\d+), bridge degree max (\d+) \| F: rows (\d+) of (\d+) .*?'
                         r'new-check wt max (\d+), bridge degree max (\d+) \| .*? part text (\d+) B \(by rows (\d+) B\)')
        sect = None
        rows = {}
        for ln in open(sys.argv[1], encoding='utf-8', errors='replace'):
            if ln.startswith('== named real windows'):
                m = re.search(r't=(\d+)|t = max', ln)
                sect = ('named', m.group(1) or 'max')
            elif ln.startswith('== ') and 'drawn at random' in ln:
                sect = ('random', re.search(r't=(\d+)', ln).group(1))
            elif ln.startswith('== ') or ln.startswith('\n'):
                if ln.startswith('== '):
                    sect = None
            m = pat.match(ln)
            if m and sect:
                g = m.groups()
                rows.setdefault(sect, []).append(dict(
                    key=(g[1], g[3].strip(), int(g[2]), int(g[4])), unw=int(g[9]), sq=int(g[8]), newD=int(g[10]),
                    degD=int(g[11]), fok=g[12] == g[13], newF=int(g[14]), degF=int(g[15]), bytes=int(g[16]),
                    by=int(g[17])))

        def q3(v):
            v = sorted(v)
            return '%d/%d/%d' % (v[0], v[len(v) // 2], v[-1])

        for t in ('8', '64'):
            nm, rd = rows.get(('named', t), []), rows.get(('random', t), [])
            seen, dist = set(), []
            for r in nm + rd:
                if r['key'] not in seen:
                    seen.add(r['key'])
                    dist.append(r)
            for lab, R in (('12 named (hand-picked)', nm), ('16 random', rd), ('distinct of the 28', dist)):
                if not R:
                    continue
                F = [r for r in R if r['fok']]
                print('   t=%-3s %-22s n=%2d: unwanted %s, with any %d; stabs in Q %s, with any %d; D new-check wt %s, '
                      'over 64 in %d; D bridge degree %s, over 64 in %d; F complete in %d; F bridge degree (complete '
                      'parts) %s; mean part text %.2f MB (%.2f MB without by rows)'
                      % (t, lab, len(R), q3([r['unw'] for r in R]), sum(r['unw'] > 0 for r in R),
                         q3([r['sq'] for r in R]), sum(r['sq'] > 0 for r in R), q3([r['newD'] for r in R]),
                         sum(r['newD'] > 64 for r in R), q3([r['degD'] for r in R]), sum(r['degD'] > 64 for r in R),
                         len(F), q3([r['degF'] for r in F]) if F else '-',
                         sum(r['bytes'] for r in R) / len(R) / 1e6, sum(r['bytes'] - r['by'] for r in R) / len(R) / 1e6))
    print('run time %.0f s; peak memory %.0f MB' % (time.time() - t0, L.peak_mb()))


if __name__ == '__main__':
    main()
