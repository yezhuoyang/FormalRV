"""Repeat independent resource and ideal scheduled-circuit audits for split binding."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, expand, parse_source
from ftq_vm.test_split_binding import CASES, quantum_error


def audit():
    directory = ROOT / 'FormalRV/Examples/SplitBinding'
    cases = []
    for name, elapsed in CASES.items():
        base = directory / name
        artifacts = {ext: base.with_suffix('.' + ext)
                     for ext in ('qec', 'machine', 'sysspec', 'sysprog')}
        hashes = {ext: hashlib.sha256(read_program_bytes(path)).hexdigest()
                  for ext, path in artifacts.items()}
        source = parse_source(artifacts['sysprog'])
        result = execute(source)
        error = quantum_error(expand(source)[0])
        if (result['peak_qubits'], result['final_time_ns']) != (5, elapsed) or error >= 1e-12:
            raise AssertionError((result, error))
        if hashes != {ext: hashlib.sha256(read_program_bytes(path)).hexdigest()
                      for ext, path in artifacts.items()}:
            raise RuntimeError('concurrent artifact change')
        cases.append(dict(case=name, sha256=hashes, machine=source.machine, audit=result,
                          scheduled_quantum_max_error=error))
    return dict(scope='Independent resource admission and ideal scheduled-circuit tests. '
                'Floating-point Choi-state checks are not Lean premises or a universal compiler '
                'theorem. Lean separately checks source split binding and resource bounds.', cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
