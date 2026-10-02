"""Independent audits of compiled encoded-ancilla extraction under two machines."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, parse_source


def audit():
    directory = ROOT / 'FormalRV/Examples/ExtractionTargets'
    cases = []
    for reset, elapsed in ((1000, 5500), (2000, 9500)):
        base = directory / f'ancilla{reset}'
        artifacts = {ext: base.with_suffix('.' + ext)
                     for ext in ('qec', 'machine', 'sysspec', 'sysprog')}
        artifacts['compiler_ast'] = directory / 'Source.lean'
        hashes = {ext: hashlib.sha256(read_program_bytes(path)).hexdigest()
                  for ext, path in artifacts.items()}
        source = parse_source(artifacts['sysprog'])
        result = execute(source)
        if (result['peak_qubits'], result['final_time_ns']) != (3, elapsed):
            raise AssertionError(result)
        if hashes != {ext: hashlib.sha256(read_program_bytes(path)).hexdigest()
                      for ext, path in artifacts.items()}:
            raise RuntimeError('concurrent artifact change')
        cases.append(dict(case=base.name, sha256=hashes, machine=source.machine, audit=result))
    return dict(scope='VM admission and hand resource checks on exact compiler outputs. '
                'Quantum branches are proved separately in Quantum.lean and tested by '
                'test_extraction_targets.py; this audit is not a universal compiler theorem.',
                cases=cases)


if __name__ == '__main__':
    result = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(result, encoding='utf-8')
    else:
        print(result, end='')
