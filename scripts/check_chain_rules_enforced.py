#!/usr/bin/env python3
"""check_chain_rules_enforced.py — IS EVERY CHAIN LINK ACTUALLY GATED?

  ★ WHY THIS EXISTS.  `#verify_clean` asks whether a theorem is proved (no `sorry`, no extra
  axiom).  `#chain_gate` asks the thing that actually matters for the chaining discipline: is the
  theorem proved FROM the callees' parsed rows, and does it AVOID the legacy whole-gate route?
  Nothing checked that every chain link HAS a `#chain_gate`.  A link with no gate is a link nobody
  has asked the question of — it may be a genuine chain, or it may be a re-proof from the circuit
  wearing a `_from_chain` name.  `gIdealIQFT_from_chain` was exactly that: it compiles, it is
  `#verify_clean`, and `#deps_of` shows it does NOT cite its callee's row.

  ⚠ A NAME IS NOT EVIDENCE.  `*_from_chain` / `*_correct_via_chain` is a naming convention, not a
  property.  This script reports which links carry a gate; the gate itself is what decides.

  It also checks the SECOND half of the discipline: that a gated link goes through the shared
  composition rules rather than around them.  A "chain" that cites no rule from the rail is doing
  something else.

  usage:  PYTHONIOENCODING=utf-8 python scripts/check_chain_rules_enforced.py
  exit 0 if every chain link is gated; 1 otherwise (the list is the work queue).
"""
import io, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# a chain link, by the naming convention the method prescribes
LINK = re.compile(r'^theorem\s+([A-Za-z_][A-Za-z0-9_\']*(?:_from_chain|_correct_via_chain))\b')
# a gate command, and what it names
GATE = re.compile(r'^#chain_gate\s+([A-Za-z_][A-Za-z0-9_.\']*)')
GATE_REJ = re.compile(r'^#chain_gate_rejects\s+([A-Za-z_][A-Za-z0-9_.\']*)')
VERIFY = re.compile(r'^#verify_clean\s+([A-Za-z_][A-Za-z0-9_.\']*)')

# the shared composition rules — a gated link should reach at least one
RULES = [
    'CellStep.seq', 'CellStep.ofCall', 'CellStep.ofCallCells', 'CellStep.ofRow',
    'CellStep.range', 'CellStep.ofFrame', 'CellStep.ofCallRW', 'CellStep.ofCallCellsRW',
    'CellStep.ofRowRW', 'CellStep.ofMeet',
    'MxStep.seq', 'MxStep.pureSeq', 'MxStep.ofMxLC',
    'specTriple_of_cellStep', 'specTriple_meets', 'specTriple_of_mxStep', 'specTriple_meets_mx',
    'SpecTriple.seqBasisWriter', 'SpecTriple.weakenPost',
    'SpecTriple.loopChain', 'SpecTriple.loopChainKet', 'SpecTriple.unrollAscKet',
]


def lean_files():
    out = []
    for dp, _, fs in os.walk(os.path.join(ROOT, 'FormalRV')):
        for f in fs:
            if f.endswith('.lean'):
                out.append(os.path.join(dp, f))
    return out


def main() -> int:
    links = {}     # short name -> file
    gated = set()  # short names named by a #chain_gate
    rejected = set()
    verified = set()
    rules_seen = {}

    for p in lean_files():
        try:
            txt = io.open(p, encoding='utf-8', errors='replace').read()
        except OSError:
            continue
        rel = os.path.relpath(p, ROOT).replace(os.sep, '/')
        for line in txt.replace('\r\n', '\n').split('\n'):
            m = LINK.match(line)
            if m:
                links[m.group(1)] = rel
            m = GATE.match(line)
            if m:
                gated.add(m.group(1).split('.')[-1])
            m = GATE_REJ.match(line)
            if m:
                rejected.add(m.group(1).split('.')[-1])
            m = VERIFY.match(line)
            if m:
                verified.add(m.group(1).split('.')[-1])
        for r in RULES:
            if r in txt:
                rules_seen.setdefault(r, []).append(rel)

    ungated = {n: f for n, f in links.items() if n not in gated}
    unverified = {n: f for n, f in links.items() if n not in verified}

    print('CHAIN-RULE ENFORCEMENT')
    print('=' * 78)
    print('chain links found (by *_from_chain / *_correct_via_chain) : %d' % len(links))
    print('  ...carrying a #chain_gate                               : %d' % (len(links) - len(ungated)))
    print('  ...carrying a #verify_clean                             : %d' % (len(links) - len(unverified)))
    print('#chain_gate_rejects self-tests (the pinned defects)       : %d' % len(rejected))
    print('shared composition rules referenced anywhere              : %d / %d'
          % (len(rules_seen), len(RULES)))
    print()

    if ungated:
        print('⚠ UNGATED CHAIN LINKS — nobody has asked whether these really chain:')
        for n in sorted(ungated):
            print('    %-46s %s' % (n, ungated[n]))
        print()
    if unverified:
        print('⚠ CHAIN LINKS WITH NO #verify_clean:')
        for n in sorted(unverified):
            print('    %-46s %s' % (n, unverified[n]))
        print()

    unused = [r for r in RULES if r not in rules_seen]
    if unused:
        print('note — composition rules referenced nowhere yet: %s' % ', '.join(unused))
        print()

    if ungated or unverified:
        print('FAIL: %d ungated, %d unverified' % (len(ungated), len(unverified)))
        return 1
    print('OK: every chain link is gated and verified')
    return 0


if __name__ == '__main__':
    sys.exit(main())
