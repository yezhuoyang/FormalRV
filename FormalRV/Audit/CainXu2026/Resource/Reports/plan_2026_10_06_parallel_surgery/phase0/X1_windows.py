"""Phase 0, item X1, part 1: the real windows of the carry-lookahead adder of CainXu2026.qec at the
RSA-2048 paper point.

It executes the installed .qec text of one addition (qclaRunwayAddC) for both target registers with the
evaluator of X1_lib.py and prints, per layer and per PPM step: the products, the LP24 blocks, the Z and X
data factors per block, the number of letter-consistent windows at t = 8, 64 and unbounded t, the ports and
bridges, and the number of distinct data parts.

Definitions used here (they are the design's, section 2.2 and 3.2):
  product   one two-body PPM: one data logical (block q / 1480, index q % 1480) times logical 0 of a port block
  window    a set of products that run in one `surgery` statement.  On one data block a window holds at most
            t products and all its data factors carry one Pauli letter (the header rows of an X-type and of a
            Z-type logical of one block share qubits; the script measures how often).
  step      windows on different data blocks that run at the same time; the number of steps of a PPM step of
            a layer is the largest number of windows on one block.
  bridges   one per distinct data logical of the window (design 2.3 step 4: products that share a data
            factor share a bridge); one port site per product.

Integer arithmetic and a few bit masks; peak memory about 0.3 GB (the joined .qec text), about 1 minute.
Run from anywhere: python X1_windows.py
"""
import random
import sys
import time
from collections import Counter, defaultdict
from math import ceil

sys.path.insert(0, __file__.rsplit('X1_windows.py', 1)[0] or '.')
import X1_lib as L  # noqa: E402

TS = (8, 64, 10 ** 9)
TNAME = {8: 't=8', 64: 't=64', 10 ** 9: 't=max'}
OURS = ('tele', 'fixW1', 'fixW2', 'cxZ', 'cxX')
PAPER = ('teleZZ', 'fixP1', 'fixP2', 'cxZ', 'cxX')


def per_block(products):
    """block -> letter -> list of (data index in block, port id, port letter), in program order."""
    out = defaultdict(lambda: {'Z': [], 'X': []})
    for q, letter, port, pl in products:
        out[q // L.K][letter].append((q % L.K, port, pl))
    return out


def chunks(lst, t):
    return [lst[i:i + t] for i in range(0, len(lst), t)] if lst else []


def windows(products, t):
    """(steps with the letter split, steps without it, list of windows).  A window is
    (block, letter, chunk)."""
    pb = per_block(products)
    split = nosplit = 0
    wins = []
    for b, d in pb.items():
        cz, cx = chunks(d['Z'], t), chunks(d['X'], t)
        split = max(split, len(cz) + len(cx))
        nosplit = max(nosplit, ceil((len(d['Z']) + len(d['X'])) / t))
        wins += [(b, 'Z', c) for c in cz] + [(b, 'X', c) for c in cx]
    return split, nosplit, wins


def part_key(letter, chunk):
    return letter, tuple(sorted({i for i, _, _ in chunk}))


def main():
    t0 = time.time()
    random.seed(20261006)
    prog = L.Program()
    pp = L.paper_point()
    code = L.Code(prog.text)
    print('paper point: bits %d pieceLen %d lgPiece %d pBase %d wBase %d ancZone %d' %
          (pp['bits'], pp['pieceLen'], pp['lgPiece'], pp['pBase'], pp['wBase'], pp['ancZone']))
    regs = {}
    for tag, base in (('w', pp['wBase']), ('p', pp['pBase'])):
        sink = L.adder_layers(prog, pp, base)
        layers = []
        for lay in sink.layers:
            kind, gates = L.normalise(lay)
            if gates:
                layers.append((L.layer_name(lay), kind, gates, L.steps_of(kind, gates)))
        regs[tag] = layers
        nT = sum(len(g) for _, k, g, _ in layers if k == 'T')
        nC = sum(len(g) for _, k, g, _ in layers if k == 'C')
        print('register %s: %d Toffoli layers, %d Toffolis (%d |CCZ> statements executed), %d CX layers, %d CX; '
              'the 15 (3) merges of every trip have the shapes asserted in X1_lib.normalise'
              % (tag, sum(k == 'T' for _, k, _, _ in layers), nT, sink.nccz, sum(k == 'C' for _, k, _, _ in layers), nC))
        assert nT == sink.nccz

    # ------------------------------------------------------------------ 1. layers, blocks, factors
    for tag in ('w', 'p'):
        print('\n== register %s: products per layer and block (teleport step of a Toffoli layer; both steps of a CX layer)' % tag)
        print('   layer        gates  blocks  [block: Z factors / X factors] ...')
        for name, kind, gates, steps in regs[tag]:
            prods = steps['tele'] if kind == 'T' else steps['cxZ'] + steps['cxX']
            pb = per_block(prods)
            txt = ' '.join('%d:%d/%d' % (b, len(pb[b]['Z']), len(pb[b]['X'])) for b in sorted(pb))
            print('   %-11s %5d  %5d  %s' % (name, len(gates), len(pb), txt))

    # ------------------------------------------------------------------ 2. windows per layer
    tot = {tag: {t: Counter() for t in TS} for tag in regs}
    for tag in ('w', 'p'):
        print('\n== register %s: steps per layer (largest number of windows on one block), at t = 8 / 64 / max' % tag)
        print('   columns: tele = our teleport with the letter split | teleZZ = the paper\'s all-ZZ teleport | '
              'fixW1+fixW2 = fix-ups as written, split | fixP1+fixP2 = paper two-layer form, split | same, no split')
        for name, kind, gates, steps in regs[tag]:
            cells = []
            for t in TS:
                c = tot[tag][t]
                if kind == 'T':
                    a = windows(steps['tele'], t)[0]
                    z = windows(steps['teleZZ'], t)[0]
                    w = windows(steps['fixW1'], t)[0] + windows(steps['fixW2'], t)[0]
                    ps = windows(steps['fixP1'], t)[0] + windows(steps['fixP2'], t)[0]
                    pn = windows(steps['fixP1'], t)[1] + windows(steps['fixP2'], t)[1]
                    c['tele'] += a; c['teleZZ'] += z; c['fixW'] += w; c['fixP split'] += ps; c['fixP no split'] += pn
                    c['port-only steps'] += 2
                    cells.append('%s: %d | %d | %d | %d | %d' % (TNAME[t], a, z, w, ps, pn))
                else:
                    a = windows(steps['cxZ'], t)[0] + windows(steps['cxX'], t)[0]
                    c['cx'] += a
                    c['port-only steps'] += 1
                    cells.append('%s: cx %d' % (TNAME[t], a))
            print('   %-11s %5d   %s' % (name, len(gates), '   '.join(cells)))
        for t in TS:
            c = tot[tag][t]
            print('   TOTAL %s: our teleport %d; all-ZZ teleport %d (our letter split adds %d); fix-ups as written %d; '
                  'paper-form fix-ups %d with the split, %d without (the split adds %d); CX %d; port-only steps %d'
                  % (TNAME[t], c['tele'], c['teleZZ'], c['tele'] - c['teleZZ'], c['fixW'], c['fixP split'],
                     c['fixP no split'], c['fixP split'] - c['fixP no split'], c['cx'], c['port-only steps']))
            print('         one addition as written = teleport + fix-ups as written + CX = %d two-body steps (plus %d '
                  'port-only steps); the paper counts 3 per Toffoli layer and 2 per CX layer = %d'
                  % (c['tele'] + c['fixW'] + c['cx'], c['port-only steps'],
                     3 * sum(k == 'T' for _, k, _, _ in regs[tag]) + 2 * sum(k == 'C' for _, k, _, _ in regs[tag])))

    # ------------------------------------------------------------------ 3. is the letter split forced?
    print('\n== letter consistency of the header rows inside one block (teleport step, register w and p)')
    for tag in ('w', 'p'):
        mixed = both_disjoint_layers = 0
        npairs = ndis = 0
        small = []
        for name, kind, gates, steps in regs[tag]:
            if kind != 'T':
                continue
            pb = per_block(steps['tele'])
            for b, d in pb.items():
                if not d['Z'] or not d['X']:
                    continue
                mixed += 1
                zs = [code.log['Z'][i] for i, _, _ in d['Z']]
                xs = [code.log['X'][i] for i, _, _ in d['X']]
                qz = 0
                for r in zs:
                    qz |= r
                qx = 0
                for r in xs:
                    qx |= r
                if qz & qx == 0:
                    both_disjoint_layers += 1
                pairs = [(a, c) for a in range(len(zs)) for c in range(len(xs))]
                if len(pairs) > 4000:
                    pairs = random.sample(pairs, 4000)
                dis = sum(1 for a, c in pairs if zs[a] & xs[c] == 0)
                npairs += len(pairs); ndis += dis
                if len(zs) + len(xs) <= 6:
                    small.append((name, b, len(zs), len(xs), (qz & qx).bit_count()))
        print('   register %s: (layer, block) pairs that hold both Z and X teleport factors: %d; of them with no shared '
              'qubit between the Z rows and the X rows: %d' % (tag, mixed, both_disjoint_layers))
        print('     (Z row, X row) pairs tested (all, or 4,000 sampled per block): %d; qubit-disjoint: %d (%.2f %%)'
              % (npairs, ndis, 100.0 * ndis / max(npairs, 1)))
        print('     the smallest mixed blocks (layer, block, Z rows, X rows, shared qubits):', small[:12])

    # ------------------------------------------------------------------ 4. distinct data parts and systems
    print('\n== distinct data parts (letter, set of block-relative logical indices), both registers together')
    for fam_name, fam in (('as written', OURS), ('paper form', PAPER)):
        for t in TS:
            parts = Counter()
            systems = Counter()
            inst = 0
            sizes = []
            for tag in ('w', 'p'):
                for name, kind, gates, steps in regs[tag]:
                    for st in fam:
                        if st not in steps:
                            continue
                        _, _, wins = windows(steps[st], t)
                        by_step = defaultdict(list)
                        seen = Counter()
                        for b, letter, chunk in wins:
                            key = part_key(letter, chunk)
                            parts[key] += 1
                            inst += 1
                            sizes.append(len(key[1]))
                            pos = {i: n for n, i in enumerate(key[1])}
                            pattern = tuple((pos[i], pl) for i, _, pl in chunk)
                            k = seen[b]
                            seen[b] += 1
                            by_step[k].append((key, pattern))
                        for k, lst in by_step.items():
                            systems[tuple(sorted(lst))] += 1
            trans = {(l, tuple(i - idx[0] for i in idx)) for l, idx in parts}
            contig = sum(1 for l, idx in parts if idx[-1] - idx[0] + 1 == len(idx))
            strides = Counter()
            for l, idx in parts:
                d = {idx[i + 1] - idx[i] for i in range(len(idx) - 1)}
                strides['one stride %d' % d.pop() if len(d) == 1 else ('single' if not d else 'irregular')] += 1
            sizes.sort()
            print('   %-10s %-6s: window instances %6d; distinct data parts %5d (Z %d, X %d); classes under index '
                  'translation %4d; contiguous index sets %d; distinct systems (multi-block steps) %5d; '
                  'logicals per part min/median/max %d/%d/%d'
                  % (fam_name, TNAME[t], inst, len(parts), sum(1 for l, _ in parts if l == 'Z'),
                     sum(1 for l, _ in parts if l == 'X'), len(trans), contig, len(systems),
                     sizes[0], sizes[len(sizes) // 2], sizes[-1]))
            print('              index pattern of the distinct parts:', dict(strides.most_common(8)))
    # the same count with windows cut on a fixed grid of the block-relative index (bucket = index // t), so
    # that layers with the same stride reuse parts; a window then holds fewer than t products when the
    # layer's stride is above 1
    print('   variant: windows cut on a fixed index grid (bucket = index // t), adder as written')
    for t in (8, 64):
        parts = Counter()
        steps_total = 0
        inst = 0
        for tag in ('w', 'p'):
            for name, kind, gates, steps in regs[tag]:
                for st in OURS:
                    if st not in steps:
                        continue
                    worst = 0
                    for b, d in per_block(steps[st]).items():
                        nb = 0
                        for letter in 'ZX':
                            buckets = defaultdict(set)
                            for i, _, _ in d[letter]:
                                buckets[i // t].add(i)
                            for members in buckets.values():
                                parts[(letter, tuple(sorted(members)))] += 1
                            nb += len(buckets)
                            inst += len(buckets)
                        worst = max(worst, nb)
                    steps_total += worst
        print('     %-5s: window instances %6d; distinct data parts %5d; two-body steps per addition (mean of the two '
              'registers) %d' % (TNAME[t], inst, len(parts), steps_total // 2))
    print('   port parts: 2 (logical 0 of a port block measured in Z, and in X)')

    # ------------------------------------------------------------------ 5. ports and bridges per step
    print('\n== ports and bridges of the widest steps (register w)')
    for name, kind, gates, steps in regs['w'][:14]:
        for st in (('tele', 'fixW1', 'fixW2') if kind == 'T' else ('cxZ', 'cxX')):
            for t in TS:
                _, _, wins = windows(steps[st], t)
                # step 0 = the first window of each letter on each block; report the largest step by products
                first = {}
                for b, letter, chunk in wins:
                    first.setdefault((b, letter), chunk)
                zblocks = {b: c for (b, l), c in first.items() if l == 'Z'}
                xblocks = {b: c for (b, l), c in first.items() if l == 'X'}
                for lab, blk in (('Z', zblocks), ('X', xblocks)):
                    if not blk:
                        continue
                    prods = sum(len(c) for c in blk.values())
                    logs = sum(len({i for i, _, _ in c}) for c in blk.values())
                    print('   %-11s %-5s %-5s first %s windows: data blocks %s; bound blocks %d; products = ports %d; '
                          'bridges %d' % (name, st, TNAME[t], lab, sorted(blk), len(blk) + prods, prods, logs))
    print('\nrun time %.0f s; peak memory %.0f MB' % (time.time() - t0, L.peak_mb()))


if __name__ == '__main__':
    main()
