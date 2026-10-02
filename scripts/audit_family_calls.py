"""Independent VM observations for the actual family-admitted frame-call outputs."""
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, parse_source


def audit():
    directory = ROOT / 'FormalRV/Examples/FamilyCalls'
    cases = []
    for latency in [30, 90]:
        name = f'frame{latency}'
        result = execute(parse_source(directory / f'{name}.sysprog'))
        assert (result['final_time_ns'], result['peak_qubits']) == (latency, 5), result
        hashes = {extension: hashlib.sha256(
            read_program_bytes(directory / f'{name}.{extension}')).hexdigest()
            for extension in ['qec', 'machine', 'sysspec', 'sysprog']}
        cases.append({'case': name, 'sha256': hashes, 'audit': result})
    return {'scope': 'Concrete resource audit; QEC family and quantum proofs are separate Lean checks',
            'cases': cases}


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
