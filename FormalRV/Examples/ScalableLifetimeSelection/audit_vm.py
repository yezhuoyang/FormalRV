"""Independent, hand-calculated checks of the exact text used by the Lean selection tests."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.sysprog import VMError, execute, parse_source


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def machine_value(text, field, value):
    machine = re.search(r'machine \{[^}]+\}', text)
    changed, count = re.subn(rf'(?<![\w]){field}: \d+', f'{field}: {value}', machine[0])
    assert count == 1
    result = text[:machine.start()] + changed + text[machine.end():]
    hold = {'reset_ns': 'request_ancilla', 'gate1q_ns': 'gate1q',
            'magic_state_latency_ns': 'request_magic'}.get(field)
    if hold:
        result = re.sub(rf'\b{hold}=\d+', f'{hold}={value}', result)
    if field == 'factories':
        result = re.sub(r'\bfactories=\d+', f'factories={value}', result)
    return result


def main():
    observations, refusals = {}, {}
    cases = [('partial_fast', 7, 400, 40, 480, 13, 2),
             ('partial_slow', 7, 1250, 90, 1430, 5, 2),
             ('borrowed', 4, 900, 73, 973, 4, 1)]
    with tempfile.TemporaryDirectory(prefix='lifetime_selection_') as folder:
        trial = Path(folder) / 'case.sysprog'
        for name, operations, reset, gate, finish, bandwidth, gates in cases:
            path = HERE / f'{name}.sysprog'
            text = read_program(path).replace('\r\n', '\n')
            result = execute(parse_source(path))
            assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (
                operations, 5, finish), result
            assert result['service_peaks']['ancilla_bandwidth'] == bandwidth, result
            assert result['service_peaks']['max_parallel_gates'] == gates, result
            observations[name] = dict(sha256=digest(path), operations=operations, peak_qubits=5,
                                      completion_ns=finish, ancilla_qubits_per_us=bandwidth,
                                      simultaneous_gates=gates)
            changes = {
                'preparation_late': machine_value(text, 'reset_ns', reset + 1),
                'gate_late': machine_value(text, 'gate1q_ns', gate + 1),
                'ancilla_overload': machine_value(text, 'ancilla_bandwidth', bandwidth - 1),
                'physical_overload': machine_value(text, 'qubits', 4),
                'missing_allocation': '\n'.join(line for line in text.splitlines()
                    if not ('request_ancilla' in line and 'count=3' in line)) + '\n',
            }
            for label, changed in changes.items():
                trial.write_text(changed, encoding='utf-8')
                try:
                    execute(parse_source(trial))
                except VMError as error:
                    expected = {'ancilla_overload': 'SERVICE_CAPACITY',
                                'physical_overload': 'QUBIT_CAPACITY',
                                'preparation_late': 'QUBIT_BUSY', 'gate_late': 'QUBIT_BUSY',
                                'missing_allocation': 'USE_BEFORE_ALLOCATION'}
                    assert error.info['code'] == expected[label], error.info
                    refusals[f'{name}/{label}'] = error.info
                else:
                    raise AssertionError(f'VM accepted {name}/{label}')
        resident = HERE / 'resident.sysprog'
        result = execute(parse_source(resident))
        assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (
            194, 101, 400 + 64 * 440), result
        assert result['service_peaks']['ancilla_bandwidth'] == 250, result
        observations['resident'] = dict(sha256=digest(resident), operations=194, peak_qubits=101,
                                        completion_ns=28560, ancilla_qubits_per_us=250,
                                        simultaneous_gates=1)
        factory_path = ROOT / 'FormalRV/Examples/MachineParameters/factory_slots.sysprog'
        factory_text = read_program(factory_path).replace('\r\n', '\n')
        result = execute(parse_source(factory_path))
        assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (4, 6, 6000)
        assert result['service_peaks']['factories'] == 2
        factory_control = dict(path=str(factory_path.relative_to(ROOT)), sha256=digest(factory_path),
                               operations=4, peak_qubits=6, completion_ns=6000, simultaneous_factories=2)
        changes = {
            'factory_slots': machine_value(factory_text, 'factories', 1),
            'factory_late': machine_value(factory_text, 'magic_state_latency_ns', 5001).replace(
                'latency: 5000 ns', 'latency: 5001 ns'),
            'workspace_not_released': factory_text.replace(
                'release_ancilla  count=6  ancilla[0:5]', 'release_ancilla  count=2  ancilla[0:1]'),
        }
        for label, changed in changes.items():
            assert changed != factory_text
            trial.write_text(changed, encoding='utf-8')
            try:
                execute(parse_source(trial))
            except VMError as error:
                expected = {'factory_slots': 'SERVICE_CAPACITY', 'factory_late': 'QUBIT_BUSY',
                            'workspace_not_released': 'ANCILLA_LEAK'}
                assert error.info['code'] == expected[label], error.info
                refusals[f'factory/{label}'] = error.info
            else:
                raise AssertionError(f'VM accepted factory/{label}')
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  observations=observations, refusals=refusals, driver_sha256=digest(Path(__file__)),
                  factory_control=factory_control,
                  vm_sha256=digest(ROOT / 'ftq_vm/sysprog.py'),
                  scope='Actual SysProg execution; independent of the Lean selection implementation.')
    (HERE / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(observations)} new text programs, reused factory control, '
          f'and {len(refusals)} rejected mutations.')


if __name__ == '__main__':
    main()
