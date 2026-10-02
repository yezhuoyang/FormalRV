"""Check exact parsed helper reuse; no new resource theorem is asserted here."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import parse_source
from scripts.program_sources import read_program_bytes


def shape(nodes):
    return [(node.text, shape(node.children)) for node in nodes]


def main():
    saved_path = HERE.parent / 'GE2021PreparationShared/input.sysprog'
    current_path = HERE / 'cPrepMasked.sysprog'
    saved, current = parse_source(saved_path), parse_source(current_path)
    evidence = json.loads((saved_path.parent / 'EXECUTION_AUDIT.json').read_text(encoding='utf-8'))
    saved_hash = hashlib.sha256(read_program_bytes(saved_path)).hexdigest()
    assert evidence['status'] == 'PASS'
    assert evidence['inputs_sha256'][str(saved_path.relative_to(ROOT))] == saved_hash
    assert saved.machine == current.machine
    helpers = []
    for name in ['surfaceRound', 'surfaceRoundLogicalAncilla']:
        a, b = saved.gadgets[name], current.gadgets[name]
        assert (a.name, a.widths, a.formals, a.span, shape(a.body)) == (
                b.name, b.widths, b.formals, b.span, shape(b.body)), name
        assert saved.interfaces[name] == current.interfaces[name], name
        helpers.append(name)
    report = dict(status='PASS', scope='Exact parsed extraction helper/interface/machine identity only; '
        'not a fresh import of the saved resource proofs or a full caller certificate',
        compiled_source_sha256=current.sha256, saved_source_sha256=saved_hash,
        identical_helpers=helpers)
    (HERE / 'HELPER_BINDINGS.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: both extraction helpers, interfaces and machine match the saved source exactly')


if __name__ == '__main__':
    main()
