"""Independent resource execution plus preserved pre-fix ownership counterexample."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source


def audit():
    hashes, cases = {}, []
    for name, finish, gates in [('parallel', 1100, [0]), ('prepare_limited', 2000, [0]),
                                ('slow_gate', 1700, [0]), ('oversized_legacy', 1100, [0, 1])]:
        directory = ROOT / 'FormalRV/Examples/AllocationExtents'
        for extension in ['.qec', '.sysprog']:
            path = directory / (name + extension)
            hashes[path.relative_to(ROOT).as_posix()] = hashlib.sha256(read_program_bytes(path)).hexdigest()
        source = parse_source(directory / (name + '.sysprog'))
        result = execute(source)
        ops, _ = expand(source)
        actual = [i for op in ops if op.kind == 'H' for _, i in op.qubits]
        assert actual == gates
        assert result['final_time_ns'] == finish
        assert result['peak_qubits'] == result['reserved_peak_qubits'] == 2
        cases.append(dict(name=name, simulation=result, hadamard_targets=actual,
                          valid_source_extent=(name != 'oversized_legacy')))
    for relative, digest in hashes.items():
        assert hashlib.sha256(read_program_bytes(ROOT / relative)).hexdigest() == digest
    return dict(scope='Compiler allocation extent fix; resource admission alone does not prove '
                      'QEC source ownership. Legacy artifact is an intentional negative source case.',
                artifacts=hashes, cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
