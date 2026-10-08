"""Phase 0b, item Y6: how the adder's address sites meet the placement regions (PLACEMENT_O6.md).

Placement is resolved per address site by R1 (agreed with the staged-compiler owner, 2026-10-07): a site whose
index stays inside one region gets the affine address of that region, with the region bounds as `requires`; a
loop that crosses a region boundary is split there. Gadget bodies are generic in their arguments, so a site may
meet different regions in different calls. This script runs the adder at the paper point with the X1 evaluator
(the installed .qec text, every fix-up taken) and, for every merge factor on LogicData, maps its program index to
the region of section 1 of PLACEMENT_O6.md. It reports per address site (gadget, line, factor position):
  - within one call: how many regions the site's trips meet (more than 1 = a loop to split);
  - across calls: how many regions the site meets in all (more than 1 = a site to specialise per call).
COMPUTED, nothing modelled. Usage: python Y6_placement_sites.py
"""
import sys
import time
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import X1_lib as L  # noqa: E402


def regions(pp):
    bits, n = pp['bits'], pp['pieceLen']
    reg_w = 2 * n + 1
    out = []
    for name, base in (('p', pp['pBase']), ('w', pp['wBase'])):
        out += [(name + '.acc', base, base + bits), (name + '.addend', base + bits, base + reg_w)]
    qz = pp['ancZone']
    out.append(('qz', qz, qz + n + 1))
    qx = qz + n + 1
    n1 = n - 1                                           # the carry runs at n' = pieceLen - 1 (scoping, 2026-10-07)
    for s in range(1, pp['lgPiece']):
        lo = qx + n1 - n1 // 2 ** (s - 1) + 1
        hi = qx + n1 - n1 // 2 ** (s - 1) + n1 // 2 ** s
        if hi > lo:
            out.append(('P%d' % s, lo, hi))
    return out


def main():
    t0 = time.time()
    pp = L.paper_point()
    prog = L.Program()
    regs = regions(pp)

    def region_of(p):
        for name, lo, hi in regs:
            if lo <= p < hi:
                return name
        return 'rest'
    per_call = defaultdict(list)       # site -> list of region sets, one per call
    for base in (pp['pBase'], pp['wBase']):
        sink = L.adder_layers(prog, pp, base)
        for lay in sink.layers:
            seen = defaultdict(set)
            for trip, merges in lay['trips'].items():
                for num, depth, fs, lineno in merges:
                    for pos, (letter, fam, idx) in enumerate(fs):
                        if fam == 'd':
                            seen[(lay['gadget'], lineno, pos)].add(region_of(idx))
            for site, rs in seen.items():
                per_call[site].append(frozenset(rs))
    sites = len(per_call)
    straddle = {s: max(len(r) for r in calls) for s, calls in per_call.items()}
    across = {s: len(frozenset().union(*calls)) for s, calls in per_call.items()}
    print('== Y6: address sites of the adder against the placement regions (COMPUTED, paper point)')
    print('   regions: ' + ', '.join('%s [%d,%d)' % r for r in regs) + ', rest')
    print('   LogicData address sites: %d (gadget, line, factor position)' % sites)
    print('   sites whose trips in one call stay in one region: %d; meet 2 regions: %d; more: %d'
          % (sum(1 for v in straddle.values() if v == 1), sum(1 for v in straddle.values() if v == 2),
             sum(1 for v in straddle.values() if v > 2)))
    print('   sites that meet one region over all calls: %d; 2 to 4: %d; more than 4: %d'
          % (sum(1 for v in across.values() if v == 1), sum(1 for v in across.values() if 2 <= v <= 4),
             sum(1 for v in across.values() if v > 4)))
    by_gadget = defaultdict(lambda: [0, 0, 0])
    for s in per_call:
        g = by_gadget[s[0]]
        g[0] += 1
        g[1] += straddle[s] > 1
        g[2] += across[s] > 1
    print('   per gadget: sites / straddling within a call / several regions across calls')
    for g, (a, b, c) in sorted(by_gadget.items()):
        print('     %-28s %4d / %4d / %4d' % (g, a, b, c))
    examples = [s for s in per_call if straddle[s] > 1][:5]
    for s in examples:
        print('   straddling example %s: regions per call %s' % (s, [sorted(r) for r in per_call[s][:3]]))
    print('   %.0f s, peak %d MB' % (time.time() - t0, L.peak_mb()))


if __name__ == '__main__':
    main()
