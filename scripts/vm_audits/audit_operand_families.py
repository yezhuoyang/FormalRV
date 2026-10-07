"""Audit exact source/spec/output artifacts for operand-family admission examples."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, parse_source


def audit():
    directory = ROOT / 'FormalRV/Examples/OperandFamilies'
    cases = []
    for latency in (70, 190):
        base = directory / f'frame{latency}'
        artifacts = {ext: base.with_suffix('.' + ext)
                     for ext in ('qec', 'machine', 'sysspec', 'sysprog')}
        hashes = {ext: hashlib.sha256(read_program_bytes(path)).hexdigest()
                  for ext, path in artifacts.items()}
        source = parse_source(artifacts['sysprog'])
        result = execute(source)
        if (result['peak_qubits'], result['final_time_ns']) != (5, latency):
            raise AssertionError(result)
        if hashes != {ext: hashlib.sha256(read_program_bytes(path)).hexdigest()
                      for ext, path in artifacts.items()}:
            raise RuntimeError('concurrent artifact change')
        cases.append(dict(case=base.name, sha256=hashes, machine=source.machine, audit=result))
    return dict(scope='The VM checks target resources. Source operand-family correctness is '
                'a separate compiler/Lean obligation; target admission cannot detect erased typos.',
                cases=cases)


if __name__ == '__main__':
    result = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(result, encoding='utf-8')
    else:
        print(result, end='')
