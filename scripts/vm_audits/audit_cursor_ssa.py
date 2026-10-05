"""Compare local SSA reservations with independent VM histories and live resources."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source


# Hand-counted identities are cumulative, whereas peak qubits are simultaneous.
CASES = [
    ('CallProjection/parallel', 500, 8, 3, 0, 0),
    ('CallProjection/serial', 1000, 7, 3, 0, 0),
    ('CallProjection/nested', 500, 8, 3, 0, 0),
    ('ExtractionSequence/three', 77880, 6, 16, 0, 16),
    ('ExtractionSequence/traffic', 55160, 6, 16, 0, 16),
    ('ExtractionSequence/nested-steane', 96560, 8, 24, 0, 24),
    ('MixedSystemCalls/mixed_two', 23800, 6, 10, 2, 4),
]


def audit():
    cases = []
    for name, finish, peak, ancilla, classical, syndrome in CASES:
        path = ROOT / 'FormalRV/Examples' / f'{name}.sysprog'
        source = parse_source(path)
        result = execute(source)
        ops, _ = expand(source)
        allocations = [key for op in ops for key in (
            op.qubits if op.kind == 'request_ancilla' else op.work)]
        records = [key for op in ops for key in op.writes]
        counts = Counter(space for space, _ in allocations + records)
        expected = Counter({'ancilla': ancilla, 'c': classical, 'syndrome': syndrome})
        if counts != expected:
            raise AssertionError((name, counts, expected))
        if len(set(allocations)) != len(allocations) or len(set(records)) != len(records):
            raise AssertionError((name, 'historical identity collision'))
        if (result['final_time_ns'], result['peak_qubits']) != (finish, peak):
            raise AssertionError((name, result))
        hashes = {ext: hashlib.sha256(read_program_bytes(path.with_suffix(f'.{ext}'))).hexdigest()
                  for ext in ['qec', 'machine', 'sysspec', 'sysprog']
                  if path.with_suffix(f'.{ext}').exists()}
        cases.append({'case': name, 'sha256': hashes, 'machine': source.machine,
                      'historical_identities': dict(expected), 'audit': result})
    return {'scope': 'Finite independent resource/SSA audits; arbitrary-family SSA is proved '
                     'separately in Lean. This is not universal compiler correctness.',
            'cases': cases}


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
