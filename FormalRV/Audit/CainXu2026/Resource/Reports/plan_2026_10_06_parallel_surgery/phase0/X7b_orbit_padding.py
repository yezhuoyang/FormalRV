"""Phase 0b, item X7, second script: whole-orbit windows in the labelling logical[16 * s + o] = sigma^s(seed_o),
when a logical qubit that holds no data may be measured alone inside a window ("padding").

A logical index of a block is LIVE in one addition when a product of that addition touches it, or when it
lies in one of the two registers.  An orbit of a block is COVERED by a window when the window holds every live
logical of the orbit; the other logicals of the orbit are then measured as single-body products without a
port.  That the non-live logicals really hold no data is a property the layout must guarantee; this script
only counts.

Small Python on the installed text, about 1 minute, under 0.6 GB.  python X7b_orbit_padding.py
"""
import sys
import time
from collections import Counter, defaultdict

sys.path.insert(0, __file__.rsplit('X7b_orbit_padding.py', 1)[0] or '.')
import X1_lib as L  # noqa: E402
import X7_text_size as X  # noqa: E402

NORB, ELL, KFREE = X.NORB, X.ELL, X.KFREE


def study(lname, regs, bases, bits, pad):
    inv, par = Counter(), Counter()
    par_raw = set()
    n_inv = n_par = n_pad = 0
    steps_all = steps_inv = 0
    where = Counter()
    cc = {}
    for tag, layers in regs.items():
        live = defaultdict(set)
        for base in bases:
            for g in range(base, base + bits):
                live[g // L.K].add(g % L.K)
        for name, kind, gates, st in layers:
            for sk in X.OURS:
                for q, letter, port, pl in st.get(sk, ()):
                    live[q // L.K].add(q % L.K)
        for name, kind, gates, st in layers:
            for sk in X.OURS:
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
                    if pad:
                        lv = defaultdict(set)
                        for j in live[b]:
                            if j < KFREE:
                                lv[j % NORB].add(j // NORB)
                        full = frozenset(o for o, S in by_o.items() if S >= lv[o])
                    else:
                        full = frozenset(o for o, S in by_o.items() if len(S) == ELL)
                    rest = tuple(sorted({j for j in js if j >= KFREE or j % NORB not in full}))
                    if full:
                        inv[(letter, full)] += 1
                        n_inv += sum(1 for j in js if j < KFREE and j % NORB in full)
                        n_pad += sum(ELL - len(by_o[o]) for o in full)
                        wa[b] += 1
                        wi[b] += 1
                    if rest:
                        if rest not in cc:
                            cc[rest] = X.canon_il(rest)
                        par[(letter, cc[rest])] += 1
                        par_raw.add((letter, rest))
                        k = sum(1 for j in js if j >= KFREE or j % NORB not in full)
                        n_par += k
                        where[name] += k
                        wa[b] += 1
                steps_all += max(wa.values()) if wa else 0
                steps_inv += max(wi.values()) if wi else 0
    nreg = len(regs)
    sa, si, n_inv, n_par, n_pad = steps_all / nreg, steps_inv / nreg, n_inv / nreg, n_par / nreg, n_pad / nreg
    print('   %s, padding %s' % (lname, 'on' if pad else 'off'))
    print('     whole-orbit windows: %d distinct data parts (Z %d, X %d) in %d instances; %.0f products per addition '
          '(%.1f %%); %.0f single-body padding measurements per addition'
          % (len(inv), sum(1 for l, _ in inv if l == 'Z'), sum(1 for l, _ in inv if l == 'X'), sum(inv.values()),
             n_inv, 100 * n_inv / (n_inv + n_par), n_pad))
    print('     other windows: %d distinct index sets, %d classes under the shift, %d instances; %.0f products per '
          'addition; by layer (both registers): %s'
          % (len(par_raw), len(par), sum(par.values()), n_par, where.most_common(12)))
    base = X.program_days(X.M3_ADDER)
    for label, adders in (
            ('A: the other windows as literal parts', [(sa + X.PORT_ONLY) * X.tau_w(b) for b in (0, 1317)]),
            ('B: the other products serial (no window)',
             [(si + X.PORT_ONLY) * X.tau_w(b) + n_par * X.SERIAL_PRODUCT for b in (0, 1317)])):
        days = [X.program_days(a) for a in adders]
        gains = sorted(base[k] / days[i][k] for i in range(2) for k in range(2))
        print('     %s: steps per addition %.0f (whole-orbit only %.0f); adder %.1f-%.1f s; program gain x%.2f-%.2f (MODEL)'
              % (label, sa, si, adders[0], adders[1], gains[0], gains[-1]))
    return inv


def shapes(lname, regs):
    """Shape of the index set of every (step, block, letter): an arithmetic progression of stride g, or not.
    With every register tail and every tree level alone in its blocks and starting at index 0 (a layout the
    program does not have today), a progression of stride 1, 2, 4, 8 or 16 is a union of whole orbits after
    padding.  MODEL: the shares below are the products that such a layout could put in whole-orbit windows."""
    by = Counter()
    sets = Counter()
    n = 0
    for tag, layers in regs.items():
        for name, kind, gates, st in layers:
            for sk in X.OURS:
                if sk not in st:
                    continue
                grp = defaultdict(list)
                for q, letter, port, pl in st[sk]:
                    grp[(q // L.K, letter)].append(q % L.K)
                for (b, letter), js in grp.items():
                    s = sorted(set(js))
                    g = X.stride_of(s)
                    ap = len(s) == (s[-1] - s[0]) // g + 1
                    key = ('stride %d' % g) if ap and len(s) > 1 else ('single' if len(s) == 1 else 'not a progression')
                    by[key] += len(js)
                    sets[key] += 1
                    n += len(js)
    good = sum(v for k, v in by.items() if k in ('stride 1', 'stride 2', 'stride 4', 'stride 8', 'stride 16'))
    print('   %s: products by the shape of their (step, block, letter) index set: %s'
          % (lname, ', '.join('%s: %d (%.1f %%) in %d sets' % (k, v, 100 * v / n, sets[k]) for k, v in by.most_common())))
    print('     progressions of stride 1 to 16: %.1f %% of the products' % (100 * good / n))
    return good / n


def main():
    t0 = time.time()
    prog = L.Program()
    pp = L.paper_point()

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

    print('== whole-orbit windows with and without padding (COMPUTED counts; times MODEL as in X7_text_size.py)')
    for lname, wb, anc in (('L0 installed (wBase 4173, ancZone 8346)', pp['wBase'], pp['ancZone']),
                           ('L1 block-aligned (wBase 4440, ancZone 8880)', 3 * L.K, 6 * L.K)):
        regs = regs_for(wb, anc)
        share = shapes(lname, regs)
        npr = sum(len(st[sk]) for layers in regs.values() for _, _, _, st in layers for sk in X.OURS if sk in st) / len(regs)
        nlay = sum(1 for sk in X.OURS for _, _, _, st in regs['w'] if sk in st)
        base = X.program_days(X.M3_ADDER)
        adders = [(4 * nlay + X.PORT_ONLY) * X.tau_w(b) + (1 - share) * npr * X.SERIAL_PRODUCT for b in (0, 1317)]
        days = [X.program_days(a) for a in adders]
        gains = sorted(base[k] / days[i][k] for i in range(2) for k in range(2))
        print('     MODEL for that layout: %d two-body PPM steps per addition, at most 4 windows each on a block; the '
              'other %.0f products serial: adder %.1f-%.1f s; program gain x%.2f-%.2f'
              % (nlay, (1 - share) * npr, adders[0], adders[1], gains[0], gains[-1]))
        for pad in (False, True):
            inv = study(lname, regs, (pp['pBase'], wb), pp['bits'], pad)
        print('     orbit sets with padding (set: instances): %s'
              % sorted(Counter(tuple(sorted(f)) for _, f in inv.elements()).items(),
                       key=lambda kv: (len(kv[0]), kv[0])))
    print('\nrun time %.0f s; peak memory %.0f MB' % (time.time() - t0, L.peak_mb()))


if __name__ == '__main__':
    main()
