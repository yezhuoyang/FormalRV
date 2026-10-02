"""Hash-linked independent resource observations for actual R2 allocation outputs."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import execute, parse_source
from ftq_vm.test_physical_ranges import CASES, ROOT as EXAMPLES


def audit():
    paths = [EXAMPLES / f'{name}.{suffix}' for name, *_ in CASES for suffix in ('qec', 'sysprog')]
    paths.append(EXAMPLES / 'split_factory.sysprog')
    digests = {str(path.relative_to(ROOT).as_posix()): hashlib.sha256(path.read_bytes()).hexdigest()
               for path in paths}
    results = []
    for name, count, runtime, bandwidth in CASES:
        result = execute(parse_source(EXAMPLES / f'{name}.sysprog'))
        assert result['peak_qubits'] == count
        assert result['final_time_ns'] == runtime
        assert result['service_peaks']['ancilla_bandwidth'] == bandwidth
        assert result['operations'] == (2 if count else 0)
        results.append(dict(name=name, expected=dict(qubits=count, runtime_ns=runtime,
                            ancilla_qubits_per_us=bandwidth), simulation=result))
    factory = execute(parse_source(EXAMPLES / 'split_factory.sysprog'))
    assert (factory['peak_qubits'], factory['final_time_ns'], factory['operations']) == (6, 6000, 5)
    assert factory['service_peaks']['factories'] == 1
    results.append(dict(name='split_factory', stage='R2 release pass on a physical SysProg AST',
                        expected=dict(qubits=6, runtime_ns=6000), simulation=factory))
    for path in paths:
        assert digests[path.relative_to(ROOT).as_posix()] == hashlib.sha256(path.read_bytes()).hexdigest()
    return dict(scope='Four full R2 outputs and one R2 release-pass output with explicit contracts. '
                'Simulation is an independent audit, not a premise of the Lean certificates. '
                'These cases do not establish universal QEC lowering correctness.',
                artifacts=digests, cases=results)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
