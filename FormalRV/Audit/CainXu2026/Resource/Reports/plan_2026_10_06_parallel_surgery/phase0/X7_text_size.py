"""Phase 0b, item X7: text size of the `.qec` parts / systems and of the generated round helpers for the
adder of CainXu2026.qec at the RSA-2048 paper point, without thickening (one layer), and five ways to
bring it under a cap near the present stage size.

Read-only, small Python: bit masks and integer arithmetic, no dense matrix.  It reuses the evaluator, the
LP24 rows and the generator of X1_lib.py and the window cutter of X1_windows.py.

  python X7_text_size.py            counts, exact light bytes, lift-group study        (about 5 minutes)
  python X7_text_size.py --sample   the same plus sampled `by` rows and logical checks (about 15 minutes)

Labels printed with every block: COMPUTED = exact on the installed text; MODEL = arithmetic on computed
values with a stated assumption.
"""
import random
import sys
import time
from collections import Counter, defaultdict
from math import gcd, ceil

sys.path.insert(0, __file__.rsplit('X7_text_size.py', 1)[0] or '.')
import X1_lib as L  # noqa: E402
import X1_windows as W  # noqa: E402

ELL = 91                       # lift size: n = 58 * 91, checks = 21 * 91 per type
KFREE = 16 * ELL               # 1,456 logical qubits in 16 free orbits (computed below)
PER_SITE, PER_ROW = 89.7, 234.8        # QUOTED X1.md 3.1: bytes per two-qubit site / per row of a round helper
OURS = ('tele', 'fixW1', 'fixW2', 'cxZ', 'cxX')
PORT_ONLY = 172                # QUOTED X1.md 1.3: port-only steps of one addition
# X6 model (QUOTED X6.md sections 1, 4.1, 6)
M3_ADDER = 28319.153874
LOOKUP = (3591.0, 5127.0)
UNLOOKUP, COPY, FIXED_D, REPS = 3740.0, 1.44129, 3630.17, 506616


def tau_w(b):
    """Window time in s (X6 W2, W3): reset + 24 rounds + measure + decode + frame; a round has 22 + b layers."""
    rho = 100000 + 1000 + 10000 + (22 + b) * 20000 + 400000
    return (100000 + 24 * rho + 400000 + 1000000 + 1000) / 1e9


def b_up(t):
    """MODEL: largest qubit degree of a single-qubit-row system, linear between the two X1 measurements
    (8 at t = 8, 48 at t = 64)."""
    return max(8, ceil(0.75 * t))


def program_days(adder):
    return [(lk + adder + UNLOOKUP + 4 * COPY) * REPS / 86400 + FIXED_D for lk in LOOKUP]


# --------------------------------------------------------------------------- windows under a cut rule
def stride_of(idxs):
    s = sorted(set(idxs))
    g = 0
    for a, b in zip(s, s[1:]):
        g = gcd(g, b - a)
    return g or 1


def cut(products, rule, t, kb):
    """Windows of one PPM step.  products = (global data position, letter, port, port letter).
    kb = logical qubits used per block (1480, or 1456 for the orbit layout).
    Returns (steps, [(block, letter, sorted distinct indices, number of Z-port and X-port products)])."""
    grp = defaultdict(list)
    for q, letter, port, pl in products:
        grp[(q // kb, letter)].append((q % kb, pl))
    per_block = Counter()
    wins = []
    for (b, letter), lst in grp.items():
        if rule == 'prog':
            buckets = W.chunks(lst, t)
        else:
            if rule == 'grid':
                key = lambda i: i // t
            elif rule == 'res':
                g = stride_of(i for i, _ in lst)
                key = lambda i, g=g: (i % g, i // (g * t))
            elif rule == 'orbit':
                key = lambda i: i // ELL
            elif rule == 'orbres':
                g = stride_of(i for i, _ in lst)
                key = lambda i, g=g: (i // ELL, (i % ELL) % g if ELL % g == 0 else 0)
            d = defaultdict(list)
            for i, pl in lst:
                d[key(i)].append((i, pl))
            buckets = []
            for v in d.values():
                # a bucket may hold more than t distinct logicals only under 'orbit' (91 > t): cut it
                if rule in ('orbit', 'orbres') and t < ELL:
                    buckets += W.chunks(v, t)
                else:
                    buckets.append(v)
        per_block[b] += len(buckets)
        for c in buckets:
            wins.append((b, letter, tuple(sorted({i for i, _ in c})),
                         (sum(1 for _, pl in c if pl == 'Z'), sum(1 for _, pl in c if pl == 'X'))))
    return (max(per_block.values()) if per_block else 0), wins


def canon(idx):
    """Canonical form of an index set under the simultaneous cyclic shift of the orbit coordinate."""
    best = None
    for c in range(ELL):
        k = tuple(sorted((i // ELL) * ELL + (i % ELL + c) % ELL for i in idx))
        if best is None or k < best:
            best = k
    return best


def study_rule(regs, rule, t, kb=L.K, cov=False):
    parts = Counter()
    raw = set()
    systems = {}
    steps = {tag: 0 for tag in regs}
    inst = 0
    cc = {}
    for tag, layers in regs.items():
        for name, kind, gates, st in layers:
            for sk in OURS:
                if sk not in st:
                    continue
                n, wins = cut(st[sk], rule, t, kb)
                steps[tag] += n
                seen = Counter()
                by_step = defaultdict(list)
                for b, letter, idx, npl in wins:
                    raw.add((letter, idx))
                    if cov:
                        if idx not in cc:
                            cc[idx] = canon(idx)
                        key = (letter, cc[idx])
                    else:
                        key = (letter, idx)
                    parts[key] += 1
                    inst += 1
                    by_step[seen[b]].append((key, npl))
                    seen[b] += 1
                for lst in by_step.values():
                    k = tuple(sorted(lst))
                    systems[k] = sum(a + c for _, (a, c) in lst)
    return dict(parts=parts, raw=raw, systems=systems, inst=inst,
                steps=sum(steps.values()) / len(steps))


# --------------------------------------------------------------------------- exact light bytes of a part
def digits_sum(mask, thresholds):
    """Sum over the set bits of mask of the number of decimal digits of the bit's rank, the ranks being
    those of an ordered set whose elements of rank 10, 100, 1000 are `thresholds`."""
    w = mask.bit_count()
    for th in thresholds:
        if th is not None:
            w += (mask >> th).bit_count()
    return w


def rank_thresholds(elems):
    return [elems[k] if len(elems) > k else None for k in (10, 100, 1000)]


_LIGHT = {}


def light(code, letter, idx, rows=None):
    """Bytes of the `part` block of X1_lib.Part.text without the `by` rows and without logical-check sites
    (exact; the same lines, counted instead of built).  Returns (bytes, |Q|, |E|, new-check sites, sum of
    the measured row weights)."""
    key = (letter, idx)
    if rows is None and key in _LIGHT:
        return _LIGHT[key]
    opp = L.OPP[letter]
    rs = rows if rows is not None else [code.log[letter][i] for i in idx]
    Q = 0
    for r in rs:
        Q |= r
    inc = code.qchk[opp]
    qs = list(L.bits(Q))
    emask = 0
    for q in qs:
        emask |= inc[q]
    E = list(L.bits(emask))
    eth = rank_thresholds(E)
    qth = rank_thresholds(qs)
    nb = 70 + 2 * 26
    sites = 0
    for q in qs:
        m = inc[q]
        nb += 11 + len(str(q)) + 6 * m.bit_count() + digits_sum(m, eth)
        sites += 1 + m.bit_count()
    off = 0 if opp == 'X' else L.NCHK
    for i, e in enumerate(E):
        nb += 19 + len(str(off + e)) + len(str(i))
    sw = 0
    for g, (i, r) in enumerate(zip(idx, rs)):
        nb += 18 + len(str(g)) + len(str(i)) + 6 * r.bit_count() + digits_sum(r, qth)
        sw += r.bit_count()
    out = (nb, len(qs), len(E), sites, sw)
    if rows is None:
        _LIGHT[key] = out
    return out


def helper_bytes(nQ, nE, sites, delta):
    if delta:
        return (nE + nQ) * PER_ROW + (11 * nE + sites) * PER_SITE
    return (2 * L.NCHK + nQ) * PER_ROW + (2 * L.NCHK * 10 + nE + sites) * PER_SITE


def sizes(code, keys):
    tb = hf = hd = 0
    for letter, idx in keys:
        nb, nQ, nE, sites, _ = light(code, letter, idx)
        tb += nb
        hf += helper_bytes(nQ, nE, sites, False)
        hd += helper_bytes(nQ, nE, sites, True)
    return tb, hf, hd


def sample_heavy(code, keys, n, rng):
    """`by` rows and naive logical checks of n random parts: mean bytes of the `by` rows, mean number of
    logical-check sites, mean light bytes of the same parts.  Uses X1_lib.Part (A-S4, frame basis)."""
    ks = rng.sample(sorted(keys), min(n, len(keys)))
    byb = lcs = lb = unw = 0
    for letter, idx in ks:
        P = L.Part(code, letter, idx).as4()
        P.frame_basis()
        by = P.by_rows()
        assert P.by_unsolved == 0 and P.span_ok
        lines = P.text('P', by)
        byb += L.nbytes([x for x in lines if x.startswith('    by ')])
        lcs += sum(r.bit_count() for r in P.logchk)
        unw += len(P.unwanted)
        lb += light(code, letter, idx)[0]
    k = len(ks)
    return dict(n=k, by=byb / k, lc_sites=lcs / k, light=lb / k, unwanted=unw / k)


# --------------------------------------------------------------------------- the lift group
M91 = (1 << ELL) - 1


def rot(m, c, norb):
    out = 0
    for o in range(norb):
        f = (m >> (ELL * o)) & M91
        if f:
            f = ((f << c) | (f >> (ELL - c))) & M91
            out |= f << (ELL * o)
    return out


def pmod(a, b):
    db = b.bit_length()
    while a.bit_length() >= db:
        a ^= b << (a.bit_length() - db)
    return a


def lift_study(code):
    print('\n== 4. the lift group in the LP24 rows (COMPUTED)')
    norb = L.N // ELL
    for t in 'XZ':
        S = set(code.stab[t])
        ok = sum(rot(s, 1, norb) in S for s in code.stab[t])
        print('   shift sigma: q -> 91*(q // 91) + (q %% 91 + 1) %% 91 maps %d of %d %s checks to %s checks'
              % (ok, len(S), t, t))
        assert ok == len(S)
    # (a) are declared logical rows shifts of one another, as operators?
    for t in 'XZ':
        rows = code.log[t]
        prof = defaultdict(list)
        for i, r in enumerate(rows):
            prof[tuple(sorted(((r >> (ELL * o)) & M91).bit_count() for o in range(norb)))].append(i)
        pairs = selfs = 0
        for grp in prof.values():
            if len(grp) < 2:
                continue
            S = {rows[i]: i for i in grp}
            for i in grp:
                for c in range(1, ELL):
                    j = S.get(rot(rows[i], c, norb))
                    if j is not None and j != i:
                        pairs += 1
        orbit_sup = Counter()
        for r in rows:
            orbit_sup[sum(1 for o in range(norb) if (r >> (ELL * o)) & M91)] += 1
        print('   log%s rows: %d ordered pairs (i, j != i) with row j = a shift of row i as an operator; rows touch '
              'min / median / max %d / %d / %d of the 58 qubit orbits'
              % (t, pairs, min(orbit_sup), sorted(orbit_sup.elements())[len(rows) // 2], max(orbit_sup)))
    # (b) the action of sigma on the logical classes, in the header basis
    out = {}
    for t in 'ZX':
        conj = code.log[L.OPP[t]]
        M = []
        for i in range(L.K):
            s = rot(code.log[t][i], 1, norb)
            v = 0
            for j in range(L.K):
                if (s & conj[j]).bit_count() & 1:
                    v |= 1 << j
            M.append(v)
        wts = sorted(v.bit_count() for v in M)
        nxt = sum(1 for i, v in enumerate(M) if v.bit_count() == 1)
        print('   class of sigma(log%s[i]) in the header basis: a product of min / median / max %d / %d / %d header '
              'classes; a single header class for %d of %d rows' % (t, wts[0], wts[len(wts) // 2], wts[-1], nxt, L.K))
        out[t] = M
    M = out['Z']

    def mul(A, B):
        res = []
        for a in A:
            v = 0
            for j in L.bits(a):
                v ^= B[j]
            res.append(v)
        return res

    ident = [1 << i for i in range(L.K)]
    pw = [ident, M]
    for _ in range(11):
        pw.append(mul(pw[-1], M))
    x91 = (1 << ELL) | 1
    factors = [3] + [p for p in range(9, 16, 2) if pmod(x91, p) == 0] + \
              [p for p in range((1 << 12) | 1, 1 << 13, 2) if pmod(x91, p) == 0]
    assert sum(p.bit_length() - 1 for p in factors) == ELL, factors
    mult = []
    for p in factors:
        F = [0] * L.K
        for k in L.bits(p):
            F = [a ^ b for a, b in zip(F, pw[k])]
        dk = L.K - L.rank(F)
        d = p.bit_length() - 1
        assert dk % d == 0
        mult.append((d, dk // d))
    print('   x^91 + 1 over GF(2) has %d irreducible factors of degrees %s; multiplicity of each in the module of Z '
          'logical classes: %s' % (len(factors), [d for d, _ in mult], [m for _, m in mult]))
    free = min(m for _, m in mult)
    print('   => the classes contain a free F2[Z_91] module of rank %d = %d logical qubits in %d orbits of length 91; '
          '%d logical qubits are outside any free orbit (MODEL step: semisimple, 91 odd)'
          % (free, free * ELL, free, L.K - free * ELL))
    # (c) greedy: seeds among the header Z rows whose 91 shifts are independent classes
    order = sorted(range(L.K), key=lambda i: (code.log['Z'][i].bit_count(), i))
    piv = {}
    seeds = []
    tried = 0
    for i in order:
        tried += 1
        v = 1 << i
        added = []
        ok = True
        for _ in range(ELL):
            w = v
            while w:
                h = w.bit_length() - 1
                p = piv.get(h)
                if p is None:
                    piv[h] = w
                    added.append(h)
                    break
                w ^= p
            else:
                ok = False
                break
            nv = 0
            for j in L.bits(v):
                nv ^= M[j]
            v = nv
        if ok:
            seeds.append(i)
            if len(seeds) == free:
                break
        else:
            for h in added:
                del piv[h]
    print('   greedy over the header Z rows by weight: %d seeds whose 91 shifts are %d independent classes, after '
          'trying %d rows; seed rows %s; seed weights %s'
          % (len(seeds), len(piv), tried, seeds, [code.log['Z'][i].bit_count() for i in seeds]))
    return seeds, norb


def orbit_windows(code, seeds, norb):
    """Sizes of Z windows in the orbit basis z[o][s] = sigma^s(header logZ[seed_o]) (the X duals are not built)."""
    print('\n== 5. Z windows in the orbit basis built from the seeds (COMPUTED; rows = shifts of header rows)')
    opp = 'X'
    inc = code.qchk[opp]
    conj = code.log[opp]
    print('   window                         t   |Q|   |E|  dimK  stabilizers in Q  classes  unwanted   light bytes')
    for label, o, shifts in (('orbit 0, shifts 0..7', 0, range(8)), ('orbit 0, shifts 0..63', 0, range(64)),
                             ('orbit 0, all 91 shifts', 0, range(91)), ('orbit 0, stride 2, 45 shifts', 0, range(0, 90, 2)),
                             ('orbit 7, shifts 0..63', 7, range(64)), ('orbit 15, shifts 0..63', 15, range(64)),
                             ('orbit 15, all 91 shifts', 15, range(91))):
        if o >= len(seeds):
            continue
        rows = [rot(code.log['Z'][seeds[o]], s, norb) for s in shifts]
        nb, nQ, nE, sites, sw = light(code, 'Z', tuple(range(len(rows))), rows)
        Q = 0
        for r in rows:
            Q |= r
        pv, null = L.eliminate([(inc[q], 1 << q) for q in L.bits(Q)])
        cls = []
        for u in null:
            c = 0
            for i in range(L.K):
                if (u & conj[i]).bit_count() & 1:
                    c |= 1 << i
            cls.append((c, u))
        cp, cn = L.eliminate(cls)
        print('   %-28s %3d  %4d  %4d  %4d  %16d  %7d  %8d  %12d'
              % (label, len(rows), nQ, nE, len(null), len(cn), len(cp), len(cp) - len(rows), nb))


# --------------------------------------------------------------------------- interleaved orbit labelling
SERIAL_PRODUCT = 1.243659 / 9          # s; MODEL: one compiled M3 Toffoli slot (X6.md 2.1) over its 9 two-body merges
NORB = KFREE // ELL


def canon_il(idx):
    """Canonical form under the shift of s in the labelling j = 16 * s + o (j < 1456; j >= 1456 fixed)."""
    best = None
    for c in range(ELL):
        k = tuple(sorted((((j // NORB + c) % ELL) * NORB + j % NORB) if j < KFREE else j for j in idx))
        if best is None or k < best:
            best = k
    return best


def interleave_study(lname, regs):
    """Labelling logical[16 * s + o] = sigma^s(seed_o).  A window is shift-invariant when it holds whole orbits.
    Per (step, block, letter): one window of the whole orbits, one window of the rest."""
    inv, par, par_raw = Counter(), Counter(), set()
    n_inv = n_par = 0
    steps_all = {t: 0 for t in regs}
    steps_inv = {t: 0 for t in regs}
    par_sizes = []
    cc = {}
    for tag, layers in regs.items():
        for name, kind, gates, st in layers:
            for sk in OURS:
                if sk not in st:
                    continue
                grp = defaultdict(list)
                for q, letter, port, pl in st[sk]:
                    grp[(q // L.K, letter)].append(q % L.K)
                wa, wi = Counter(), Counter()
                for (b, letter), js in grp.items():
                    by_o = defaultdict(set)
                    for j in js:
                        if j < KFREE:
                            by_o[j % NORB].add(j // NORB)
                    full = frozenset(o for o, S in by_o.items() if len(S) == ELL)
                    rest = tuple(sorted({j for j in js if j >= KFREE or j % NORB not in full}))
                    if full:
                        inv[(letter, full)] += 1
                        n_inv += sum(1 for j in js if j < KFREE and j % NORB in full)
                        wa[b] += 1
                        wi[b] += 1
                    if rest:
                        if rest not in cc:
                            cc[rest] = canon_il(rest)
                        par[(letter, cc[rest])] += 1
                        par_raw.add((letter, rest))
                        par_sizes.append(len(rest))
                        n_par += sum(1 for j in js if j >= KFREE or j % NORB not in full)
                        wa[b] += 1
                steps_all[tag] += max(wa.values()) if wa else 0
                steps_inv[tag] += max(wi.values()) if wi else 0
    nreg = len(regs)
    sa, si = sum(steps_all.values()) / nreg, sum(steps_inv.values()) / nreg
    n_inv /= nreg
    n_par /= nreg
    par_sizes.sort()
    print('   %s' % lname)
    print('     shift-invariant windows (whole orbits): %d distinct parts (Z %d, X %d) in %d instances; %.0f products '
          'per addition (%.1f %%)' % (len(inv), sum(1 for l, _ in inv if l == 'Z'), sum(1 for l, _ in inv if l == 'X'),
                                      sum(inv.values()), n_inv, 100 * n_inv / (n_inv + n_par)))
    print('     orbit sets of the invariant parts (set: instances): %s'
          % sorted(Counter(tuple(sorted(f)) for _, f in inv.elements()).items(), key=lambda kv: (len(kv[0]), kv[0]))[:40])
    print('     other windows (partial orbits, the 24 residual logicals): %d distinct index sets, %d classes under the '
          'shift, in %d instances; %.0f products per addition; logicals per window min / median / max %d / %d / %d'
          % (len(par_raw), len(par), sum(par.values()), n_par, par_sizes[0], par_sizes[len(par_sizes) // 2],
             par_sizes[-1]))
    base = program_days(M3_ADDER)
    for label, adders in (
            ('A: the other windows as literal parts', [(sa + PORT_ONLY) * tau_w(b) for b in (0, 1317)]),
            ('B: the other products serial (no window)', [(si + PORT_ONLY) * tau_w(b) + n_par * SERIAL_PRODUCT
                                                          for b in (0, 1317)])):
        days = [program_days(a) for a in adders]
        gains = sorted(base[k] / days[i][k] for i in range(2) for k in range(2))
        print('     %s: steps per addition %.0f (invariant only %.0f); adder %.1f-%.1f s; program gain x%.2f-%.2f (MODEL; '
              'upper window time with the largest bridge degree of a whole-block window, 1,317, X1.md 2.2)'
              % (label, sa, si, adders[0], adders[1], gains[0], gains[-1]))
    return inv, par_raw


def invariant_parts_z(code, seeds, norb, inv):
    """Sizes of the shift-invariant Z parts in the orbit basis built from the seeds (orbit o = seed o by weight)."""
    print('   Z side of the invariant parts with the 16 seeds (COMPUTED): orbits | t | |Q| | |E| | dim K | '
          'stabilizers in Q | classes | unwanted | seed text: gives bytes | literal light text | literal helper full / '
          'delta (MODEL) | helper as a shift family, delta / 91 (MODEL)')
    inc = code.qchk['X']
    conj = code.log['X']
    tot = Counter()
    for F in sorted({f for l, f in inv if l == 'Z'}, key=lambda f: (len(f), sorted(f))):
        rows = [rot(code.log['Z'][seeds[o]], s, norb) for o in sorted(F) for s in range(ELL)]
        nb, nQ, nE, sites, sw = light(code, 'Z', tuple(range(len(rows))), rows)
        Q = 0
        for r in rows:
            Q |= r
        pv, null = L.eliminate([(inc[q], 1 << q) for q in L.bits(Q)])
        cls = []
        for u in null:
            c = 0
            for i in range(L.K):
                if (u & conj[i]).bit_count() & 1:
                    c |= 1 << i
            cls.append((c, u))
        cp, cn = L.eliminate(cls)
        gives_seed = sum(18 + 10 * code.log['Z'][seeds[o]].bit_count() for o in F)
        hf, hd = helper_bytes(nQ, nE, sites, False), helper_bytes(nQ, nE, sites, True)
        tot['light'] += nb
        tot['hf'] += hf
        tot['hd'] += hd
        tot['gs'] += gives_seed
        tot['n'] += 1
        print('     %-44s %4d %4d %4d %4d %5d %5d %5d | %6d | %8d | %.2f / %.2f MB | %.3f MB'
              % (sorted(F), len(rows), nQ, nE, len(null), len(cn), len(cp), len(cp) - len(rows), gives_seed, nb,
                 hf / 1e6, hd / 1e6, hd / 91 / 1e6))
    print('     totals over the %d invariant Z parts: gives seed rows %.2f MB; literal light text %.1f MB; literal '
          'helpers full %.0f MB, delta %.0f MB; family helpers %.1f MB'
          % (tot['n'], tot['gs'] / 1e6, tot['light'] / 1e6, tot['hf'] / 1e6, tot['hd'] / 1e6, tot['hd'] / 91 / 1e6))
    # universal rows: one seed per qubit orbit (new rows) and per check orbit (deformed rows), per letter
    ub = 0
    for letter in 'ZX':
        m = code.qchk[L.OPP[letter]]
        for q in range(0, L.N, ELL):
            ub += 16 + len(str(q)) + 12 * m[q].bit_count()
        ub += (L.NCHK // ELL) * 30
    print('     new and deformed rows as shift families, both letters, with a block-wide ancilla numbering (one ancilla '
          'per check): about %d bytes (MODEL: 58 + 21 seed rows per letter)' % ub)


# --------------------------------------------------------------------------- main
def main():
    t0 = time.time()
    do_sample = '--sample' in sys.argv
    rng = random.Random(20261007)
    prog = L.Program()
    pp = L.paper_point()
    code = L.Code(prog.text)
    qec_bytes = len(prog.text.encode())
    print('joined CainXu2026.qec: %d bytes (COMPUTED); installed .sysprog stage: 347 MB (QUOTED X1.md 3.2)' % qec_bytes)

    def regs_for(wbase, anc):
        p2 = dict(pp)
        p2['ancZone'] = anc
        regs = {}
        for tag, base in (('w', wbase), ('p', pp['pBase'])):
            sink = L.adder_layers(prog, p2, base)
            layers = []
            for lay in sink.layers:
                kind, gates = L.normalise(lay)
                if gates:
                    layers.append((L.layer_name(lay), kind, gates, L.steps_of(kind, gates)))
            regs[tag] = layers
        return regs

    layouts = {
        'L0 installed (wBase 4173, ancZone 8346)': regs_for(pp['wBase'], pp['ancZone']),
        'L1 block-aligned (wBase 4440, ancZone 8880)': regs_for(3 * L.K, 6 * L.K),
        'L2 orbit layout, 1456 per block (wBase 4368, ancZone 8736)': regs_for(3 * KFREE, 6 * KFREE),
    }
    print('layouts evaluated in %.0f s' % (time.time() - t0))

    # calibration of the system text: X1's 0.53 GB for the program-order cut at t = 64 (MODEL in X1)
    base64 = study_rule(layouts['L0 installed (wBase 4173, ancZone 8346)'], 'prog', 64)
    sys_per_product = 0.53e9 / sum(base64['systems'].values())
    print('system text: %.0f bytes per product of a distinct system (MODEL: X1.md 3.2 total of 0.53 GB at t = 64 '
          'over %d products in %d distinct systems)' % (sys_per_product, sum(base64['systems'].values()),
                                                         len(base64['systems'])))

    heavy = {}

    def report(lname, rule, t, kb=L.K, cov=False, sample=False):
        regs = layouts[lname]
        R = study_rule(regs, rule, t, kb, cov)
        raw = R['raw']
        tb, hf, hd = sizes(code, raw)
        n_raw, n = len(raw), len(R['parts'])
        scale = n / n_raw                       # cov: bytes of one representative per class (stand-in rows)
        tag = (lname[:2], rule, t)
        hv = None
        if sample and do_sample:
            hv = heavy[tag] = sample_heavy(code, raw, 16, rng)
        steps = R['steps']
        adders = [(steps + PORT_ONLY) * tau_w(b) for b in (0, b_up(min(t, ELL) if rule.startswith('orb') else t))]
        days = [program_days(a) for a in adders]
        base = program_days(M3_ADDER)
        gains = sorted(base[k] / days[i][k] for i in range(2) for k in range(2))
        sysb = sum(R['systems'].values()) * sys_per_product
        print('   %-3s %-6s t=%-3d | parts %5d%s | instances %6d | systems %5d | steps/addition %7.0f | light part text '
              '%7.1f MB | helpers full %8.1f MB, delta %7.1f MB | system text %6.1f MB | adder %6.1f-%6.1f s | '
              'program gain x%.2f-%.2f'
              % (lname[:2], rule, t, n, (' (of %d index sets)' % n_raw) if cov else '', R['inst'], len(R['systems']),
                 steps, tb * scale / 1e6, hf * scale / 1e6, hd * scale / 1e6, sysb / 1e6, adders[0], adders[1],
                 gains[0], gains[-1]))
        if hv:
            print('        sample of %d parts: mean `by` rows %.2f MB, mean naive logical-check sites %.0f, mean unwanted '
                  'classes %.0f, mean light text %.2f MB  =>  MODEL total with `by` rows %.0f MB; helpers with the '
                  'naive logical checks: full %.0f MB, delta %.0f MB'
                  % (hv['n'], hv['by'] / 1e6, hv['lc_sites'], hv['unwanted'], hv['light'] / 1e6,
                     (tb * scale + n * hv['by']) / 1e6, (hf * scale + n * hv['lc_sites'] * PER_SITE) / 1e6,
                     (hd * scale + n * hv['lc_sites'] * PER_SITE) / 1e6))
        return R

    L0, L1, L2 = list(layouts)
    print('\n== 1. baseline and option (1): identical parts shared across steps and slots (COMPUTED counts; exact '
          'light bytes = part text without `by` rows and logical-check sites; helpers and gains MODEL)')
    print('   no window: adder %.1f s, program %.0f-%.0f d (X6 model, M3 + S2 + S1 phase 2)'
          % ((M3_ADDER,) + tuple(program_days(M3_ADDER))))
    for t in (64, 8):
        R = report(L0, 'prog', t, sample=True)
        trans = {(l, tuple(i - idx[0] for i in idx)) for l, idx in R['parts']}
        print('        classes under plain index translation i -> i + c (not a symmetry of the header basis): %d'
              % len(trans))

    print('\n== 2. option (2): windows on a fixed grid of the block index (grid: bucket = index // t; res: bucket = '
          '(index mod stride, index // (stride * t)) with the stride of the layer on that block)')
    for rule in ('grid', 'res'):
        for t in (8, 64):
            report(L0, rule, t, sample=(rule == 'res' and t == 64))

    print('\n== 3. option (3): layout with the register bases on block boundaries, alone and with the grids')
    for rule in ('prog', 'grid', 'res'):
        for t in (8, 64):
            report(L1, rule, t, sample=(rule == 'res' and t == 64))

    print('\n== 6. option (5): smaller t (program-order cut and residue grid, installed layout)')
    for t in (1, 2, 4, 16, 32, 128, 256):
        report(L0, 'prog', t, sample=(t in (1, 16)))
        if t > 1:
            report(L0, 'res', t)

    seeds, norb = lift_study(code)
    orbit_windows(code, seeds, norb)

    print('\n== 7. option (4): parts as functions of a shift, in a shift-covariant basis on 1,456 logical qubits per '
          'block (counts COMPUTED on the index sets of the orbit layout; bytes MODEL: one header-row part per class as '
          'a stand-in, because the covariant rows are not built)')
    for rule, t in (('prog', 64), ('prog', 8), ('orbit', 91), ('orbit', 64), ('orbit', 8), ('orbres', 91),
                    ('res', 64)):
        report(L2, rule, t, kb=KFREE, cov=True)
    print('   the same cuts on the orbit layout without the shift symmetry (literal parts):')
    for rule, t in (('prog', 64), ('orbit', 91), ('orbres', 91)):
        report(L2, rule, t, kb=KFREE, cov=False)

    print('\n== 8. options (3) + (4) together: logical[16 * s + o] = sigma^s(seed_o) for the 1,456 free logical qubits '
          '(the program keeps its index arithmetic; only the declared basis changes).  COMPUTED counts; times MODEL')
    inv0 = None
    for lname in (L0, L1):
        inv, par_raw = interleave_study(lname, layouts[lname])
        if inv0 is None:
            inv0 = inv
            tb, hf, hd = sizes(code, par_raw)
            print('     the other windows as literal parts, header rows as a stand-in (MODEL): light text %.1f MB, helpers '
                  'full %.0f MB, delta %.0f MB' % (tb / 1e6, hf / 1e6, hd / 1e6))
    invariant_parts_z(code, seeds, norb, inv0)

    print('\nrun time %.0f s; peak memory %.0f MB' % (time.time() - t0, L.peak_mb()))


if __name__ == '__main__':
    main()
