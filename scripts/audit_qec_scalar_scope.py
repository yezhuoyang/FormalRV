"""Independent executions of the source-scope regression compiler artifacts."""
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, parse_source


def audit():
    directory = ROOT / 'FormalRV/Examples/ScalarScope'
    cases = []
    for latency in [90, 170]:
        name = f'scope{latency}'
        source = parse_source(directory / f'{name}.sysprog')
        result = execute(source)
        if (result['final_time_ns'], result['peak_qubits']) != (latency, 15):
            raise AssertionError(result)
        hashes = {ext: hashlib.sha256(read_program_bytes(directory / f'{name}.{ext}')).hexdigest()
                  for ext in ['qec', 'machine', 'sysspec', 'sysprog']}
        cases.append({'case': name, 'sha256': hashes, 'machine': source.machine,
                      'witness': source.witness, 'audit': result})
    return {'scope': 'Resource observations at k=3; universal scalar scope is a separate Lean '
                     'theorem, not a universal resource bound.', 'cases': cases}


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
