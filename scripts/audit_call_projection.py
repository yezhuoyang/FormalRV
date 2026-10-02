"""Audit the saved R2 call-projection outputs with the independent system VM."""
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, parse_source


def audit():
    directory = ROOT / 'FormalRV/Examples/CallProjection'
    cases = []
    for name, time, peak in [('parallel', 500, 8), ('serial', 1000, 7), ('nested', 500, 8)]:
        path = directory / f'{name}.sysprog'
        result = execute(parse_source(path))
        assert (result['final_time_ns'], result['peak_qubits']) == (time, peak), result
        hashes = {extension: hashlib.sha256(
            read_program_bytes(directory / f'{name}.{extension}')).hexdigest()
            for extension in ['qec', 'machine', 'sysspec', 'sysprog']}
        cases.append({'case': name, 'sha256': hashes, 'audit': result})
    return {'scope': 'Concrete compiled allocation calls; not universal compiler correctness',
            'cases': cases}


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
