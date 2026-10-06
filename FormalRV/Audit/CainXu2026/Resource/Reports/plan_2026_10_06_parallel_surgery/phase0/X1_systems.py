"""Phase 0, items X1 (part 2) and X3: the design's generator (section 2.3) and the A-S4 algorithms
(section 3.4) on real windows of the CainXu2026 adder at the RSA-2048 paper point, and the bytes of the
`part` / `system` text and of the round helpers per index option.

For each window (a set of same-letter data logicals of one LP24 block, taken from the program by
X1_windows.windows) it builds the support-hypergraph part with X1_lib.Part and prints
  sizes        |Q| (= new checks), |E| (= ancilla qubits of the part before bridges), cokernel
  A-S4         dim K, stabilizers supported in Q, logical classes, unwanted classes (classes not in the set)
  bridges, D   one bridge per data logical (the design's form): data-side weight found (exact minimum for
               t <= 10 without stabilizers in Q, else weight <= 4 by search when it exists, else one
               elimination: an upper bound), the logical checks for the unwanted classes ("naive" rows)
  bridges, F   a free basis of single-qubit rows (X1_lib.Part.free_bridges)
  frame        `by` rows (count, weight found) and the data side of the `fix bridge` rows
  text         bytes of the part block in the grammar of design section 3.1
Then it checks whole steps (several data blocks, ports, bridges) with the system-level A-S4 computation,
and prints the byte totals per index option.  Every number printed here is COMPUTED by this script unless
the line says MODEL.

Memory: bit masks only; the largest elimination is 4,520 rows of about 7,000 bits.  Measured peak 730 MB
(586 MB with --quick), of which 358 MB is the joined .qec text and its parse.  Run time about 6 minutes
(4 minutes with --quick).
Run from anywhere: python X1_systems.py [--quick]     (--quick skips the t = max parts)
"""
import random
import statistics as st
import sys
import time
from collections import Counter, defaultdict

sys.path.insert(0, __file__.rsplit('X1_systems.py', 1)[0] or '.')
import X1_lib as L  # noqa: E402
import X1_windows as W  # noqa: E402

TMAX = 10 ** 9
QUICK = '--quick' in sys.argv
NSAMPLE = 16


def q3(v):
    v = sorted(v)
    return '%d/%d/%d' % (v[0], v[len(v) // 2], v[-1]) if v else '-'


def pattern(idx):
    d = {idx[i + 1] - idx[i] for i in range(len(idx) - 1)}
    if not d:
        return 'single %d' % idx[0]
    if len(d) == 1:
        return '%d.. stride %d' % (idx[0], d.pop())
    return '%d.. irregular' % idx[0]


class Study:
    def __init__(self, code):
        self.code = code
        self.cache = {}
        self.as4_time = 0.0
        self.as4_max = 0.0

    def part(self, key, by=True):
        if key in self.cache:
            return self.cache[key]
        letter, idx = key
        t1 = time.time()
        P = L.Part(self.code, letter, idx).as4()
        dt = time.time() - t1
        self.as4_time += dt
        self.as4_max = max(self.as4_max, dt)
        P.t_as4 = dt
        t1 = time.time()
        P.bridges()
        P.free_bridges()
        P.frame_basis()
        P.by = P.by_rows() if by else []
        P.fix = P.fix_rows()
        P.t_rest = time.time() - t1
        nw = P.new_weights()
        P.new_max_D = max(nw[q] + P.bridge_use.get(q, 0) for q in nw)
        fs = set(P.free)
        deg = self.code.qchk[L.OPP[letter]]
        P.new_max_F = max(1 + deg[q].bit_count() + (q in fs) for q in nw)
        P.lines = P.text('P', P.by)
        P.bytes = L.nbytes(P.lines)
        P.bytes_by = L.nbytes([x for x in P.lines if x.startswith('    by ')])
        self.cache[key] = P
        return P

    def row(self, label, key, ports_per_logical=1):
        P = self.part(key)
        t = len(key[1])
        bw = [len(b) for b in P.bridge]
        lw = [r.bit_count() for r in P.logchk]
        print('  %-34s %s t=%-4d %-18s |Q| %4d |E| %4d cok %3d | dimK %4d stabQ %4d unwanted %3d exact-check %s | '
              'D: bridge wt %s (%s) most bridges on a qubit %d, logical-check wt %s, new-check wt max %d, bridge '
              'degree max %d | F: rows %d of %d (eligible qubits %d), port sites %s, bridges per port max %d, '
              'new-check wt max %d, bridge degree max %d | by rows %d wt %s, fix wt %s | part text %d B (by rows '
              '%d B) | A-S4 %.2f s, rest %.1f s'
              % (label, key[0], t, pattern(key[1]), P.nQ, P.nE, P.cokernel, len(P.kernel), len(P.stab_in_Q),
                 len(P.unwanted), 'ok' if P.span_ok else 'FAIL',
                 q3(bw), ' '.join('%s:%d' % kv for kv in sorted(Counter(P.bridge_method).items())),
                 max(P.bridge_use.values()), q3(lw), P.new_max_D, max(bw) + ports_per_logical,
                 len(P.free), P.free_need, P.eligible, q3(P.free_sites), max(P.free_port_load) if P.free_port_load else 0,
                 P.new_max_F, 1 + max(P.free_sites) * ports_per_logical if P.free_sites else 0,
                 len(P.by), q3([z.bit_count() for _, z in P.by]), q3([z.bit_count() for z in P.fix]),
                 P.bytes, P.bytes_by, P.t_as4, P.t_rest))
        assert P.by_unsolved == 0
        return P


def system_as4(slots, mode):
    """System-level A-S4 (design 3.4): a GF(2) problem on logical classes.  slots = [(Part, chunk)], chunk =
    [(data index, port id, port letter)].  Coordinates: for each data part its measured rows and its
    unwanted-class representatives; then one coordinate per port (K of a port part has one class; checked
    in main).  Every bridge row is evaluated on every basis operator of its own part by overlap parity.
    Returns (dim V, products, rows, rank rows, rank products, all rows vanish on all products)."""
    port_coord = {}
    products, rows = [], []
    off = 0
    for P, chunk in slots:
        pos = {i: j for j, i in enumerate(P.idxs)}
        t = len(P.idxs)
        ports_of = defaultdict(list)
        for i, port, _ in chunk:
            pc = port_coord.setdefault(port, len(port_coord))
            products.append((off + pos[i], pc))
            ports_of[pos[i]].append(pc)
        basis = P.rows + [u for _, u in P.unwanted]
        if mode == 'D':
            masks = [sum(1 << q for q in A) for A in P.bridge] + list(P.logchk)
        else:
            masks = [1 << q for q in P.free]
        for A in masks:
            v = 0
            for b, u in enumerate(basis):
                if (A & u).bit_count() & 1:
                    v |= 1 << b
            att = [pc for j in range(t) if v >> j & 1 for pc in ports_of[j]]
            rows.append((v << off, att))
        off += len(basis)
    nd = off
    fv = [v | sum(1 << (nd + pc) for pc in att) for v, att in rows]
    pv = [(1 << a) | (1 << (nd + pc)) for a, pc in products]
    ok = all((f & p).bit_count() & 1 == 0 for p in pv for f in fv) if len(fv) * len(pv) < 4e7 else None
    if ok is None:
        # same test, by coordinates: a product (a, pc) meets a row oddly iff exactly one of the two bits is set
        ok = all(((f >> a) ^ (f >> (nd + pc))) & 1 == 0 for a, pc in products for f in fv)
    return nd + len(port_coord), len(pv), len(fv), L.rank(fv), L.rank(pv), ok


def helper_calibration():
    text = L.read_program(L.REPO / L.LP24_LISTING)
    lines = text.split('\n')
    a = next(i for i, x in enumerate(lines) if x.startswith('gadget surfaceRound['))
    b = next(i for i, x in enumerate(lines) if x.startswith('gadget surfaceRoundLogicalAncilla['))
    body = lines[a:b]
    cn = [x for x in body if '  CNOT  ' in x]
    rt = [x for x in body if '  route  ' in x]
    other = [x for x in body if '  CNOT  ' not in x and '  route  ' not in x]
    sites = len(cn)
    nrows = sum(1 for x in body if '  measure  ' in x)
    return dict(bytes=L.nbytes(body), lines=len(body), sites=sites, rows=nrows,
                per_site=(L.nbytes(cn) + L.nbytes(rt)) / sites, per_row=L.nbytes(other) / nrows,
                lines_per_site=1.0, lines_per_row=(len(body) - sites) / nrows)


def main():
    t0 = time.time()
    random.seed(20261006)
    prog = L.Program()
    pp = L.paper_point()
    code = L.Code(prog.text)
    comp = L.load_lp24(L.read_program(L.REPO / L.LP24_STAGE))
    assert comp[0] == code.stab and comp[1] == code.log
    print('LP24 rows of the CainXu2026.qec header equal the rows of the LP24 component stage: yes')
    regs = {}
    for tag, base in (('w', pp['wBase']), ('p', pp['pBase'])):
        sink = L.adder_layers(prog, pp, base)
        regs[tag] = []
        for lay in sink.layers:
            kind, gates = L.normalise(lay)
            if gates:
                regs[tag].append((L.layer_name(lay), kind, gates, L.steps_of(kind, gates)))
    cal = helper_calibration()
    prog.text = None
    print('load and evaluation %.0f s, peak memory so far %.0f MB (the joined .qec text and its parse)'
          % (time.time() - t0, L.peak_mb()))
    base_peak = L.peak_mb()
    S = Study(code)

    # ------------------------------------------------------------------ distinct parts and systems
    distinct = {}
    nsys = {}
    nsyswin = {}
    for t in (8, 64, TMAX):
        parts = {}
        systems = {}
        for tag in ('w', 'p'):
            for name, kind, gates, steps in regs[tag]:
                for stp in W.OURS:
                    if stp not in steps:
                        continue
                    wins = W.windows(steps[stp], t)[2]
                    seen = Counter()
                    by_step = defaultdict(list)
                    for b, letter, chunk in wins:
                        key = W.part_key(letter, chunk)
                        parts.setdefault(key, (tag, name, stp, b, chunk))
                        pos = {i: n for n, i in enumerate(key[1])}
                        by_step[seen[b]].append((key, tuple((pos[i], pl) for i, _, pl in chunk)))
                        seen[b] += 1
                    for lst in by_step.values():
                        systems[tuple(sorted(lst))] = len(lst)
        distinct[t] = parts
        nsys[t] = len(systems)
        nsyswin[t] = sum(systems.values())

    # ------------------------------------------------------------------ cheap sizes of ALL distinct parts
    print('\n== sizes of every distinct data part of the adder as written (both registers)')
    for t in (8, 64, TMAX):
        qs, es, ws, n = [], [], [], 0
        for (letter, idx) in distinct[t]:
            P = L.Part(code, letter, idx)
            qs.append(P.nQ); es.append(P.nE); ws.append(sum(r.bit_count() for r in P.rows)); n += 1
        print('   %-6s: %5d distinct parts; |Q| min/median/max %s; |E| %s; sum of the measured row weights %s; '
              'parts with |E| = 1911 (every opposite check deformed): %d; distinct systems %d holding %d windows'
              % (W.TNAME[t], n, q3(qs), q3(es), q3(ws), sum(e == L.NCHK for e in es), nsys[t], nsyswin[t]))

    # ------------------------------------------------------------------ port parts
    print('\n== port parts (logical 0 of a port block)')
    port = {}
    for letter in 'ZX':
        P = S.row('port %s[0]' % letter, (letter, (0,)))
        assert len(P.kernel) == 1 and not P.unwanted and not P.stab_in_Q
        conj = code.log[L.OPP[letter]][0] & P.Q
        best = min((P.solve_frame(conj ^ (1 << q)).bit_count(), q) for q in L.bits(P.rows[0]))
        port[letter] = (P, best[0])
        nobytes = P.bytes - P.bytes_by
        print('     port side of a `fix bridge` row: least weight over the %d possible sites %d; part text without '
              'the `by` rows of the %d unused logicals: %d B' % (P.nQ, best[0], len(P.by), nobytes))

    # ------------------------------------------------------------------ named real windows
    def first(tag, layer, stp, block, letter, t):
        for name, kind, gates, steps in regs[tag]:
            if name == layer and stp in steps:
                for b, l, chunk in W.windows(steps[stp], t)[2]:
                    if b == block and l == letter:
                        return W.part_key(l, chunk), chunk
        raise KeyError((tag, layer, stp, block, letter))

    named = [('InitG', 'tele', 3, 'Z'), ('InitG', 'tele', 4, 'Z'), ('InitG', 'tele', 6, 'X'),
             ('PLevel s=1', 'tele', 3, 'Z'), ('PLevel s=1', 'tele', 7, 'X'), ('GLevel s=1', 'tele', 6, 'Z'),
             ('GLevel s=3', 'tele', 6, 'X'), ('GLevel s=3', 'tele', 7, 'Z'), ('InitG', 'fixW1', 4, 'Z'),
             ('InitG', 'fixW2', 6, 'X'), ('InitP', 'cxZ', 4, 'Z'), ('InitP', 'cxX', 3, 'X')]
    results = {8: [], 64: [], TMAX: []}
    for t in (8, 64):
        print('\n== named real windows, register w, %s (first window of the block and letter)' % W.TNAME[t])
        for layer, stp, block, letter in named:
            key, chunk = first('w', layer, stp, block, letter, t)
            ppl = max(Counter(i for i, _, _ in chunk).values())
            results[t].append(S.row('%s %s blk %d' % (layer, stp, block), key, ppl))
        print('== %d more distinct parts of %s drawn at random (seed 20261006)' % (NSAMPLE, W.TNAME[t]))
        keys = sorted(distinct[t])
        for key in random.sample(keys, NSAMPLE):
            tag, name, stp, b, chunk = distinct[t][key]
            ppl = max(Counter(i for i, _, _ in chunk).values())
            results[t].append(S.row('%s:%s %s blk %d' % (tag, name, stp, b), key, ppl))
    if not QUICK:
        print('\n== named real windows, register w, t = max (the whole letter group of the block)')
        for layer, stp, block, letter in named[:6]:
            key, chunk = first('w', layer, stp, block, letter, TMAX)
            results[TMAX].append(S.row('%s %s blk %d' % (layer, stp, block), key, 1))

    # ------------------------------------------------------------------ summary over the sampled parts
    print('\n== summary over the parts built above')
    for t in (8, 64, TMAX):
        R = results[t]
        if not R:
            continue
        print('   %-6s (%d parts): unwanted classes %s, parts with any %d; stabilizers in Q %s; D bridge weight max '
              'over parts %s; D new-check weight max %s; D bridge degree max %s; D logical-check weight max %s; F rows '
              'found for all classes in %d parts; F port sites max %s; F bridges per port max %s; `by` rows %s with '
              'median weight %s; part text bytes %s (mean %.0f; `by` share %.0f %%)'
              % (W.TNAME[t], len(R), q3([len(P.unwanted) for P in R]), sum(1 for P in R if P.unwanted),
                 q3([len(P.stab_in_Q) for P in R]), q3([max(len(b) for b in P.bridge) for P in R]),
                 q3([P.new_max_D for P in R]), q3([max(len(b) for b in P.bridge) + 1 for P in R]),
                 q3([max([r.bit_count() for r in P.logchk] or [0]) for P in R]),
                 sum(1 for P in R if len(P.free) == P.free_need), q3([max(P.free_sites or [0]) for P in R]),
                 q3([max(P.free_port_load or [0]) for P in R]), q3([len(P.by) for P in R]),
                 q3([sorted(z.bit_count() for _, z in P.by)[len(P.by) // 2] for P in R if P.by]),
                 q3([P.bytes for P in R]), st.mean(P.bytes for P in R),
                 100.0 * sum(P.bytes_by for P in R) / sum(P.bytes for P in R)))

    # ------------------------------------------------------------------ whole steps: system-level A-S4
    print('\n== whole steps (system-level A-S4, r = 24 rounds for the syndrome bits)')
    sys_bytes = {}
    for layer, stp, letter in (('InitG', 'tele', 'Z'), ('InitG', 'tele', 'X'), ('GLevel s=1', 'tele', 'Z'),
                               ('InitG', 'fixW1', 'Z'), ('InitG', 'fixW2', 'X')):
        for t in ((8, 64) if QUICK else (8, 64, TMAX)):
            if t == TMAX and (layer, stp, letter) not in (('InitG', 'tele', 'Z'), ('InitG', 'tele', 'X')):
                continue
            name, kind, gates, steps = next(x for x in regs['w'] if x[0] == layer)
            firsts = {}
            for b, l, chunk in W.windows(steps[stp], t)[2]:
                if l == letter:
                    firsts.setdefault(b, chunk)
            t1 = time.time()
            slots = [(S.part(W.part_key(letter, c), by=(t != TMAX)), c) for b, c in sorted(firsts.items())]
            t2 = time.time()
            out = {}
            for mode in 'DF':
                dimv, npro, nrow, rrow, rpro, ok = system_as4(slots, mode)
                out[mode] = (nrow, rrow, ok, rrow + rpro == dimv)
            dt = time.time() - t2
            S.as4_max = max(S.as4_max, dt)
            nports = npro
            portP = {'Z': port['Z'][0], 'X': port['X'][0]}
            pl = Counter(c[2] for _, ch in slots for c in ch)
            anc = sum(P.nE + len(P.idxs) + len(P.unwanted) for P, _ in slots) + sum(n * portP[k].nE for k, n in pl.items())
            newc = sum(P.nQ for P, _ in slots) + sum(n * portP[k].nQ for k, n in pl.items())
            blocks = len(slots) + nports
            rows_round = L.NCHK * 2 * blocks + newc
            # text of the system block, mode D
            lines = ['  system S measures=%d bridges=%d layers=1 type2=0 distance=unclaimed:' % (npro, out['D'][0])]
            e = 0
            b0 = 0
            slot_port = len(slots)
            for s, (P, chunk) in enumerate(slots):
                lines.append('    slot %d P%d' % (s, s))
                pos = {i: j for j, i in enumerate(P.idxs)}
                qs = {q: n for n, q in enumerate(L.bits(P.Q))}
                pof = defaultdict(list)
                for i, _, plet in chunk:
                    lines.append('    product[%d] %d.gives[%d] %d.gives[0]' % (e, s, pos[i], slot_port))
                    pof[pos[i]].append((slot_port, plet))
                    slot_port += 1
                    e += 1
                for j in range(len(P.idxs)):
                    lines.append('    bridge[%d]' % (b0 + j) + ''.join(' %d.new[%d]' % (s, qs[q]) for q in P.bridge[j])
                                 + ''.join(' %d.new[0]' % sp for sp, _ in pof[j]))
                    lines.append('    fix bridge[%d] %s[%d.0] on bridge[%d]' % (b0 + j, L.OPP[letter], pof[j][0][0], b0 + j)
                                 + ''.join(' %d.a[%d]' % (s, k) for k in L.bits(P.fix[j]))
                                 + ''.join(' %d.a[%d]' % (sp, k) for sp, plet in pof[j] for k in range(port[plet][1])))
                b0 += len(P.idxs)
            lines.append('    slot %d..%d Port' % (len(slots), slot_port))
            sb = L.nbytes(lines)
            sys_bytes[(layer, stp, letter, t)] = (sb, len(slots))
            print('   %-10s %-5s %s %-5s: data blocks %s, bound blocks %d, products %d | ancilla qubits %d (%.2f n; %.3f of '
                  'the data qubits of the bound blocks) | new checks %d | rows per round %d, syndrome bits per window %d | '
                  'D: rows %d rank %d vanish-on-products %s exact %s | F: rows %d rank %d vanish %s exact %s | system '
                  'A-S4 %.2f s (parts %.1f s) | system text %d B'
                  % (layer, stp, letter, W.TNAME[t], sorted(firsts), blocks, npro, anc, anc / L.N, anc / (L.N * blocks),
                     newc, rows_round, 24 * rows_round + anc, out['D'][0], out['D'][1], out['D'][2], out['D'][3],
                     out['F'][0], out['F'][1], out['F'][2], out['F'][3], dt, t2 - t1, sb))

    # ------------------------------------------------------------------ X3: bytes per index option
    print('\n== X3: bytes of text and helpers')
    print('   calibration (COMPUTED from the installed LP24 round helper `surfaceRound` of the component listing): '
          '%d bytes, %d lines, %d rows, %d two-qubit sites; %.1f bytes per site (CNOT and route lines), %.1f bytes per '
          'row (the other lines)' % (cal['bytes'], cal['lines'], cal['rows'], cal['sites'], cal['per_site'], cal['per_row']))

    def helper(P, mode='D', delta=False):
        """MODEL: bytes of a round helper for the part.  D counts the naive logical-check sites, F one site per
        free row.  delta = only the deformed and the new rows (the kept rows left to the installed helper)."""
        deg = code.qchk[L.OPP[P.letter]]
        new_sites = sum(1 + deg[q].bit_count() for q in L.bits(P.Q))
        if mode == 'D':
            new_sites += sum(r.bit_count() for r in P.logchk) + sum(len(b) for b in P.bridge)
        else:
            new_sites += len(P.free)
        if delta:
            rows, sites = P.nE + P.nQ, 11 * P.nE + new_sites
        else:
            rows, sites = 2 * L.NCHK + P.nQ, 2 * L.NCHK * 10 + P.nE + new_sites
        return rows * cal['per_row'] + sites * cal['per_site']

    for letter in 'ZX':
        P = port[letter][0]
        print('   port part %s: text %d B with its %d `by` rows, %d B without; helper (MODEL) %.2f MB'
              % (letter, P.bytes, len(P.by), P.bytes - P.bytes_by, helper(P) / 1e6))
    for t in (8, 64, TMAX):
        R = results[t]
        if not R:
            continue
        mp = st.mean(P.bytes for P in R)
        mn = st.mean(P.bytes - P.bytes_by for P in R)
        mh = st.mean(helper(P) for P in R)
        mf = st.mean(helper(P, 'F') for P in R)
        md = st.mean(helper(P, 'F', True) for P in R)
        nd = len(distinct[t])
        trans = len({(l, tuple(i - idx[0] for i in idx)) for l, idx in distinct[t]})
        sb = [v[0] / v[1] for k, v in sys_bytes.items() if k[3] == t]
        ms = st.mean(sb) if sb else 0.0
        print('   %-6s: sample of %d parts: mean part text %.2f MB, %.2f MB without the `by` rows; mean helper (MODEL) '
              '%.2f MB with the naive logical checks (D), %.2f MB with single-qubit rows (F), %.2f MB for the deformed '
              'and new rows only (F, delta); mean system text per bound data block %.2f MB (the steps above)'
              % (W.TNAME[t], len(R), mp / 1e6, mn / 1e6, mh / 1e6, mf / 1e6, md / 1e6, ms / 1e6))
        for opt, npart, note in (('O2', nd, 'one part per distinct literal set'),
                                 ('O5', nd, 'same parts, selected by `case`'),
                                 ('O3', trans, 'one part per class under index translation; needs a basis that LP24 does not have')):
            print('     %s (%s): %d data parts + 2 port parts; MODEL (count x sample mean): part text %.0f MB (%.0f MB '
                  'without `by` rows); system text %.0f MB (%d windows in %d distinct systems); helpers %.0f MB (D), '
                  '%.0f MB (F), %.0f MB (F, delta)'
                  % (opt, note, npart, npart * mp / 1e6, npart * mn / 1e6, nsyswin[t] * (npart / nd) * ms / 1e6,
                     nsyswin[t], nsys[t], (npart + 2) * mh / 1e6, (npart + 2) * mf / 1e6, (npart + 2) * md / 1e6))
    print('\nA-S4 per part: total %.1f s over %d parts, slowest %.2f s; slowest single A-S4 call of either kind %.2f s'
          % (S.as4_time, len(S.cache), max(P.t_as4 for P in S.cache.values()), S.as4_max))
    print('run time %.0f s; peak memory %.0f MB (%.0f MB before the first part was built)'
          % (time.time() - t0, L.peak_mb(), base_peak))


if __name__ == '__main__':
    main()
