"""V0_listing_forms.py: what installed listings print for maintenance, round helpers, patches and parities.

Phase 0, item V0 of plan_2026_10_06_parallel_surgery.  Read-only.  Reads two installed `.sysprog` stages
through the shared reader `scripts/program_sources.py` (`read_program`) and prints counts.  Every number it
prints is COMPUTED (by this script) from the installed listing named on the same line.

The CainXu2026 listing is NOT read: it is 347 MB on disk, and its join holds non-Latin-1 characters, so the
joined Python string would take about 0.7 GB and the join about twice that (above the 1 GB rule of phase 0).

usage (from the repository root):  python <this file>
memory: the two listings are 5.5 MB and 7.0 MB of text; peak well under 200 MB.  time: a few seconds.
"""
from __future__ import annotations

import io
import re
import sys
from collections import Counter
from pathlib import Path

REPO = Path(__file__).resolve().parents[7]
sys.path.insert(0, str(REPO))
from scripts.program_sources import read_program  # noqa: E402

sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8')

LISTINGS = {
    'Gidney2025': 'FormalRV/Audit/Gidney2025/Gidney2025.sysprog',
    'GE2021': 'FormalRV/Audit/GidneyEkera2021/GE2021.sysprog',
}
XOR, AND = '⊕', '∧'


def fields(resource_line: str) -> dict[str, str]:
    inner = resource_line[resource_line.index('{') + 1:resource_line.rindex('}')]
    return {k.strip(): v.strip() for k, v in (e.split(':', 1) for e in inner.split(',') if ':' in e)}


def survey(name: str, rel: str) -> None:
    text = read_program(REPO / rel)
    lines = text.splitlines()
    print(f'== {name}: {rel}')
    print(f'   characters {len(text)}, lines {len(lines)}')
    # 1. the maintenance declaration and the contracts
    decl = [l for l in lines if re.match(r'maintenance\s', l)]
    print(f'   `maintenance <mode>` declaration lines: {len(decl)} {decl[:1]}')
    machine = next(l for l in lines if l.startswith('machine '))
    mf = fields(machine)
    for k in ('decoders', 'decoder_bandwidth', 'decoder_window_rounds', 'classical_memory',
              'classical_data_bandwidth', 'decoder_latency_ns', 'pauli_frame_update_ns'):
        print(f'   machine {k}: {mf.get(k, "absent")}')
    for i, l in enumerate(lines):
        if re.match(r'spec (maintenance|inputs\.maintenance)', l):
            f = fields(lines[i + 1])
            print(f'   line {i + 1}: {l.strip()}')
            for k, v in f.items():
                print(f'      {k}: {v}')
            nxt = lines[i + 2].strip() if i + 2 < len(lines) else ''
            print(f'      round_body line: {nxt if nxt.startswith("round_body") else "absent"}')
    print(f'   `table NAME = [...]` listing tables: {sum(l.startswith("table ") for l in lines)}')
    # 2. round helpers: gadgets and calls, by name (the VMs do not read these names; the compiler does)
    gadgets = [re.match(r'gadget\s+([^\s\[]+)', l)[1] for l in lines if l.startswith('gadget ')]
    helpers = [g for g in gadgets if re.match(r'(surfaceRound|rv_maintenance_)', g)]
    print(f'   gadgets {len(gadgets)}; round helpers by name: {helpers}')
    calls = Counter(m[1] for l in lines for m in [re.search(r'\bcall\s+([^\s(]+)\(', l)] if m)
    for h in helpers:
        print(f'      static call sites of {h}: {calls.get(h, 0)}')
    # 3. patch allocations (blocks the OCaml VM charges while live)
    patch = [l for l in lines if re.search(r'\b(request|release)_ancilla\b.*\spatch\s', l)]
    print(f'   `request_ancilla/release_ancilla ... patch` lines: {len(patch)}')
    # 4. record parities: bits=, family, mask forms
    par = [l.strip() for l in lines if re.search(r'\bparity\s+bits=', l)]
    fam = [l for l in par if XOR in l]
    print(f'   parity statements: {len(par)}; with a family ({XOR}): {len(fam)}')
    bits = Counter('literal' if re.search(r'bits=\d+(\s|$)', l) else 'expression' for l in par)
    print(f'   bits= forms: {dict(bits)}')
    declared = {re.match(r'table\s+(\w+)', l)[1] for l in lines if l.startswith('table ')}
    masks, counts, special = Counter(), Counter(), []
    for l in fam:
        body = l[l.index(XOR) + 1:]
        m = re.match(r'\s*(\w+)\s*<\s*(.+?)\s+\.\s+\((.*)\)\s*(->.*)?$', body)
        if not m:
            masks['unparsed'] += 1
            continue
        parts = [q.strip() for q in m[3].split(AND)]
        mask = parts[-1]
        tables = re.findall(r"([A-Za-z_][A-Za-z_0-9']*)\[", mask)
        kind = 'literal' if mask.isdecimal() else 'table read' if tables else 'arithmetic'
        masks[kind] += 1
        counts['literal' if m[2].isdecimal() else 'symbolic'] += 1
        if kind != 'literal' or not m[2].isdecimal() or not re.search(r'bits=\d+(\s|$)', l):
            special.append((l, mask, m[2], tables))
    print(f'   family mask forms: {dict(masks)}; family term counts: {dict(counts)}')
    for l in fam[:2]:
        print(f'      example: {l[:260]}')
    # 5. the parities whose mask is not a literal, or whose bits= or term count is not a literal
    print(f'   parities with a non-literal mask, term count or bits=: {len(special)}')
    for l, mask, count, tables in special:
        where = {n: ('listing table' if n in declared else 'not declared in the listing: an execution input')
                 for n in tables}
        print(f'      {l[:420]}')
        print(f'         mask: {mask} | terms: {count} | tables in the mask: {where}')
    print()


if __name__ == '__main__':
    for n, p in LISTINGS.items():
        survey(n, p)
