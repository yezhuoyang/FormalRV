"""R4 model: same-block parallel PPM demand of the CainXu2026 .qec at the RSA-2048 paper point.

MODEL, not a compile. The gadget index formulas below are transcribed from the installed CainXu2026.qec
(read through scripts/program_sources.py; line numbers are in R4_program_demand.md).
Pure integer arithmetic, a few MB of memory. Run: python R4_program_demand_model.py
"""
from math import ceil
from collections import Counter

K = 1480                      # LP24 logical qubits per block
NB = 5278                     # LP24 physical data qubits per block
BAND = 3822                   # one extraction band per block (report 10-05, section 6.2)
# paper point (System/Full/CainXu2026.paper_point.inputs)
bits = 2086; pieceLen = 2086; lgPiece = 11; W = 2048; w = 10
pBase = 0; wBase = 4173; ancZone = 8346; addrZone = 12519
numMults = 606; numWinMul = 418
LA = numMults * 2 * numWinMul          # 506,616 lookup-additions


def blk(q):
    return q // K


def qcla_layers(runBase, anz):
    """Layers of qclaRunwayAddC -> qclaPieceAddC -> qclaInPlace(n, lg, qa, qb, 1, qz, qx)."""
    n = pieceLen; lg = lgPiece; st = 1
    qb = runBase; qa = runBase + pieceLen; qz = anz; qx = anz + n + 1
    L = []

    def initG(n_, name):
        L.append((name, 'T', [(qa + k*st, qb + k*st, qz + k + 1) for k in range(n_)]))

    def initP(n_, a, b, name):
        L.append((name, 'C', [(a + k*st, b + k*st) for k in range(n_)]))

    def P(n_, s):
        if s == 1:
            g = [(qb + 2*r*st, qb + 2*r*st + st, qx + r) for r in range(1, n_//2**s)]
        else:
            g = [(qx + n_ - n_//2**(s-2) + 2*r, qx + n_ - n_//2**(s-2) + 2*r + 1, qx + n_ - n_//2**(s-1) + r)
                 for r in range(1, n_//2**s)]
        L.append(('P s=%d' % s, 'T', g))

    def G(n_, s):
        if s == 1:
            g = [(qz + 2*r + 1, qb + 2*r*st + st, qz + 2*r + 2) for r in range(n_//2**s)]
        else:
            g = [(qz + r*2**s + 2**(s-1), qx + n_ - n_//2**(s-2) + 2*r + 1, qz + r*2**s + 2**s)
                 for r in range(n_//2**s)]
        L.append(('G s=%d' % s, 'T', g))

    def C(n_, s):
        if s == 0:
            g = [(qz + 2*r, qb + 2*r*st, qz + 2*r + 1) for r in range(1, (n_//2**s + 1)//2)]
        else:
            g = [(qz + r*2**s*2, qx + n_ - n_//2**(s-1) + 2*r, qz + r*2**s*2 + 2**s)
                 for r in range(1, (n_//2**s + 1)//2)]
        L.append(('C s=%d' % s, 'T', g))

    def carry(n_, lg_):
        for s in range(1, lg_): P(n_, s)
        for s in range(1, lg_ + 1): G(n_, s)
        for s in range(lg_ - 1, -1, -1): C(n_, s)
        for s in range(lg_ - 1, 0, -1): P(n_, s)

    def carryInv(n_, lg_):
        for s in range(1, lg_): P(n_, s)
        for s in range(0, lg_): C(n_, s)
        for s in range(lg_, 0, -1): G(n_, s)
        for s in range(lg_ - 1, 0, -1): P(n_, s)

    lg2 = lg - 1 + (n - ((n - (2**lg + 1)) + 2**lg))
    initG(n - 1, 'InitG'); initP(n, qa, qb, 'InitP')
    carry(n - 1, lg2)
    L.append(('SumIn', 'C', [(qz + 1 + k, qb + st + k*st) for k in range(n - 1)]))
    initP(n - 2, qa + st, qb + st, 'InitP')
    carryInv(n - 1, lg2)
    initP(n - 2, qa + st, qb + st, 'InitP'); initG(n - 1, 'InitG')
    return [l for l in L if l[2]]


def layer_stats(layer):
    name, kind, g = layer
    ops = [q for tup in g for q in tup]
    roles = len(g[0])
    per_role = [Counter(blk(t[i]) for t in g) for i in range(roles)]
    tot = Counter(blk(q) for q in ops)
    # Pauli type of the data factor: Toffoli = (Z, Z, X); CX = (Z control, X target)
    typ = ('Z', 'Z', 'X') if kind == 'T' else ('Z', 'X')
    zb = Counter(); xb = Counter()
    for t in g:
        for i, q in enumerate(t):
            (zb if typ[i] == 'Z' else xb)[blk(q)] += 1
    mixed = sum(1 for b in tot if zb[b] and xb[b])
    return dict(name=name, kind=kind, n=len(g), disjoint=len(ops) == len(set(ops)),
                mA=max(max(c.values()) for c in per_role),      # one role at a time
                mB=max(tot.values()),                           # all data factors of the layer at once
                blocks=len(tot), mixed=mixed,
                same=sum(1 for t in g if len({blk(q) for q in t}) == 1))


QL = {}
for tag, base in (('w', wBase), ('p', pBase)):
    Ls = [layer_stats(l) for l in qcla_layers(base, ancZone)]
    QL[tag] = Ls
    T = [l for l in Ls if l['kind'] == 'T']; Cx = [l for l in Ls if l['kind'] == 'C']
    print('== QCLA, target register %s (runBase = %d): %d Toffoli layers, %d Toffolis; %d CX layers, %d CX'
          % (tag, base, len(T), sum(l['n'] for l in T), len(Cx), sum(l['n'] for l in Cx)))
    print('   every layer acts on pairwise distinct logical qubits:', all(l['disjoint'] for l in Ls))
    print('   widest Toffoli layer %d; layers wider than 1160: %d; wider than 580: %d; with fewer than 5 Toffolis: %d'
          % (max(l['n'] for l in T), sum(l['n'] > 1160 for l in T), sum(l['n'] > 580 for l in T), sum(l['n'] < 5 for l in T)))
    print('   Toffolis with all 3 operands in one LP24 block: %d of %d; CX with both operands in one block: %d of %d'
          % (sum(l['same'] for l in T), sum(l['n'] for l in T), sum(l['same'] for l in Cx), sum(l['n'] for l in Cx)))
    print('   Toffoli layers in which some block holds both Z-type and X-type factors: %d of %d'
          % (sum(l['mixed'] > 0 for l in T), len(T)))
    print('   data blocks touched by one layer: max %d' % max(l['blocks'] for l in Ls))
    print('   layers (name, gates, max factors of one role in a block, max factors of all roles in a block, blocks):')
    for l in Ls[:25]:
        print('     %-7s %5d %5d %5d %2d' % (l['name'], l['n'], l['mA'], l['mB'], l['blocks']))
    for t in (1, 3, 8, 64, 256, 1160, 1480):
        sB = sum(ceil(l['mB']/t) for l in T); cB = sum(ceil(l['mB']/t) for l in Cx)
        Gm = max(ceil(l['n']/ceil(l['mB']/t)) for l in T)
        print('   t=%5d: Toffoli layer-slots %6d; CX layer-slots %5d; most Toffolis in one slot G=%d' % (t, sB, cB, Gm))

# target word of the lookup and of the unlookup: posBase = runBase + pieceLen, W consecutive logicals
MT = {}
for tag, base in (('w', wBase), ('p', pBase)):
    c = Counter(blk(base + pieceLen + m) for m in range(W)); MT[tag] = max(c.values())
    print('lookup target word, register %s: logicals per block %s' % (tag, dict(c)))
# address zone of window k: AZ = addrZone + 84 k; addr [0,10), anc [10,20), ppLow [20,52), ppHigh [52,84)
strad = sum(1 for k in range(numWinMul) if blk(addrZone + 84*k) != blk(addrZone + 84*k + 83))
strpp = sum(1 for k in range(numWinMul) if blk(addrZone + 84*k + 20) != blk(addrZone + 84*k + 83))
strtr = sum(1 for k in range(numWinMul) if blk(addrZone + 84*k) != blk(addrZone + 84*k + 19))
print('address zones (84 logicals each) that straddle a block boundary: %d of %d; whose 64 power-product logicals '
      'straddle: %d; whose 20 address and tree logicals straddle: %d' % (strad, numWinMul, strpp, strtr))

# ---------------------------------------------------------------- runtime model
DAY = 86400.0
M3 = dict(lookup=79030.629057, adder=28319.153874, unlookup=1219499.745908, copy=4*1.44129)
FULL = dict(lookup=3323953.317229, adder=928798.454398, unlookup=6683662.161108, copy=7.83664)
M3_fixed = 2*174.4355 + 3281.1321 + (13802.592635 + 981.995742)/DAY   # 2 coset preparations, IQFT, Hadamards, readout
FULL_fixed = 2*1159.0017 + 4425.8019 + 0.31


def program_days(la_seconds, fixed):
    return la_seconds*LA/DAY + fixed


print('\n(i) today, identities on the breakdown files: Full %.0f d ; M3 %.0f d ; fixed part of M3 %.0f d'
      % (program_days(sum(FULL.values()), FULL_fixed), program_days(sum(M3.values()), M3_fixed), M3_fixed))

# M3 unit costs. Exact from the M3 breakdown where an identity exists, otherwise scaled from the installed listing.
NT = sum(l['n'] for l in QL['w'] if l['kind'] == 'T'); NC = sum(l['n'] for l in QL['w'] if l['kind'] == 'C')
uCX = 1.44129/5                               # copyWindowTo(w = 5) is 5 serial CX (Full: 7.83664/5 = 1.567 vs 1.576 read)
uT = (M3['adder'] - NC*uCX)/NT                # adder = NT Toffolis + NC CX, serial and packed
scale = 1.576/uCX                             # installed listing unit / M3 unit, on the CX
uNode = 17.549/scale; uRead = 7.317/scale; pp = 2216/scale
tree = 1023*uNode
uMember = (M3['lookup'] - tree)/(W*2**w)      # one member of the fused fan-out
uCZslot = (M3['unlookup'] - W*uRead - pp)/(W*2**w)
tau_hi = uCX/2                                # one two-body PPM with its share of patch preparation and readout
tau_lo = uMember                              # 24 bare rounds of one fan-ladder merge
print('M3 units: CX %.4f s (exact); Toffoli %.4f s (exact, from the adder); scale to the installed listing %.3f; '
      'node %.3f s; tree %.0f s; fused member %.1f ms; CZ fix-up slot %.4f s; word-bit readout %.3f s; '
      'power products %.0f s; tau_hi %.4f s; tau_lo %.4f s'
      % (uCX, uT, scale, uNode, tree, uMember*1e3, uCZslot, uRead, pp, tau_hi, tau_lo))
mT = max(MT.values())


def unlookup(S2, t):
    passes = 1 if S2 else W
    if t == 1:
        return passes*1024*uCZslot + W*uRead + pp
    # a pass = 32 grid layers of 32 disjoint CZ (Z-type on the data block); a layer of 32 needs ceil(32/t) slots
    return passes*32*ceil(32/t)*uCZslot + ceil(mT/t)*uRead + pp


def lookup(mode, t=1):
    if mode == 'ph2':                          # one product PPM per block per address: 1 or 2 blocks, plus the ZZ leg
        return tree + 1024*0.3, tree + 1024*1.8
    # 'ghz': no product PPM. Two-body logically disjoint PPMs only: a GHZ chain over m ancilla logicals
    # (2 layers of ZZ, each ceil(m/2) wide), then m disjoint XX onto the targets.
    per = (2*ceil(ceil(mT/2)/t) + ceil(mT/t))
    tr = tree - 1023*max(0.0, uT - 3*tau_hi) if t >= 3 else tree
    return tr + 1024*per*tau_lo, tr + 1024*per*tau_hi


def adder(t):
    Ls = QL['w']
    T = [l for l in Ls if l['kind'] == 'T']; Cx = [l for l in Ls if l['kind'] == 'C']
    if t == 1:
        return M3['adder'], M3['adder']
    sT = sum(ceil(l['mB']/t) for l in T); sC = sum(ceil(l['mB']/t) for l in Cx)
    return sT*3*tau_lo + sC*2*tau_lo, sT*3*tau_hi + sC*2*tau_hi


BASE = program_days(sum(M3.values()), M3_fixed)


def row(label, lk, ad, ul):
    lo = lk[0] + ad[0] + ul + M3['copy']; hi = lk[1] + ad[1] + ul + M3['copy']
    dlo = program_days(lo, M3_fixed); dhi = program_days(hi, M3_fixed)
    print('%-44s lookup %7.0f-%7.0f  adder %6.0f-%6.0f  unlookup %8.0f  LA %8.0f-%8.0f s  program %9.0f-%9.0f d  '
          'x%.2f-%.2f vs M3  %.0f-%.0f x 97 d' % (label, lk[0], lk[1], ad[0], ad[1], ul, lo, hi, dlo, dhi,
                                                   BASE/dhi, BASE/dlo, dlo/97, dhi/97))


def one(v):
    return (v, v)


print()
row('(i)    M3 as is', one(M3['lookup']), adder(1), unlookup(False, 1))
row('(i+)   M3 + S2', one(M3['lookup']), adder(1), unlookup(True, 1))
row('(ii)   M3 + S1 phase 2', lookup('ph2'), adder(1), unlookup(False, 1))
row('(ii+)  M3 + S2 + S1 phase 2', lookup('ph2'), adder(1), unlookup(True, 1))
for t in (8, 64, 256, 1160):
    row('(iii-a) M3 + parallel t=%d' % t, lookup('ghz', t), adder(t), unlookup(False, t))
for t in (8, 64, 256, 1160):
    row('(iii-b) M3 + S2 + parallel t=%d' % t, lookup('ghz', t), adder(t), unlookup(True, t))
for t in (8, 64, 256, 1160):
    ph = lookup('ph2'); tr = 1023*max(0.0, uT - 3*tau_hi)
    row('(iii-c) M3 + S2 + S1 ph2 + parallel t=%d' % t, (ph[0] - tr, ph[1] - tr), adder(t), unlookup(True, t))
T = [l for l in QL['w'] if l['kind'] == 'T']; Cx = [l for l in QL['w'] if l['kind'] == 'C']
print('paper scale for reference: %d Toffoli layers x 3 tau_s + %d CX layers x 2 tau_s at tau_s = 13.33 ms = %.2f s per '
      'addition, %.1f d for %d additions' % (len(T), len(Cx), (3*len(T) + 2*len(Cx))*0.01333,
                                             (3*len(T) + 2*len(Cx))*0.01333*LA/DAY, LA))
print('cross-block parallelism only (t = 1 factor per block at a time, blocks in parallel): %d layer-slots for %d Toffolis'
      % (sum(l['mB'] for l in T), sum(l['n'] for l in T)))

# ---------------------------------------------------------------- ancilla, first order
WZ, WX, WZmax = 710.5, 442.3, 1532          # LP24 representative weights in the .qec header (computed, see the note)
print('\nancilla, first order, for the widest group of G simultaneous Toffolis (teleport layer: 3G two-body PPMs):')
Bd = max(l['blocks'] for l in T)
for t in (1, 8, 64, 256, 1160):
    G = 1 if t == 1 else max(ceil(l['n']/ceil(l['mB']/t)) for l in T)
    fb = ceil(6*G/K)                                  # blocks holding 3G CCZ outputs + 3G fix-up logicals, packed
    today = G*24029                                   # report 10-05 section 6.2, one Toffoli trip, replicated
    la_today = 6*G*NB                                 # today: one whole LP24 block per logical ancilla
    paper = [g*6*G*NB/K for g in (1, 2, 3)]           # gamma (6P/r), main.tex:778, with r = K/NB
    perblock = [g*NB*(Bd + fb) for g in (1, 2, 3)]    # an O(n) gadget on every block the layer touches
    weight = G*(2*WZ + WX) + 3*G*WZ                   # sum of the measured operators' weights (mean representatives)
    wmax = 6*G*WZmax
    print(' t=%5d G=%5d | logical-ancilla blocks: today %10d, packed %6d | surgery ancilla: today x G %10d | '
          'paper gamma=1,2,3 %7.0f %7.0f %7.0f | gamma n per touched block (%d+%d blocks) %7d %7d %7d | '
          'sum of weights %9.0f (at the heaviest %9d)'
          % (t, G, la_today, fb*NB, today, paper[0], paper[1], paper[2], Bd, fb, perblock[0], perblock[1], perblock[2],
             weight, wmax))
