"""Vary each machine field on the existing nested mixed workload, without changing its schedule."""
from pathlib import Path
import hashlib
import json
import re
import tempfile

from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program, read_program_bytes

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog'
CAPACITY_CONTROLS = dict(qubits=5, factories=0, max_parallel_gates=1, decoders=1,
                         classical_data_bandwidth=20, qubit_routing_bandwidth=3,
                         ancilla_bandwidth=1)
LATENCY_HEADERS = dict(gate1q_ns='gate1q', gate2q_ns='gate2q', measure_ns='measure',
                       reset_ns='request_ancilla', route_latency_ns='transit',
                       decoder_latency_ns='decode_syndrome', magic_state_latency_ns='request_magic',
                       pauli_frame_update_ns='pauli_frame_update')
EXPECTED_PEAKS = dict(factories=1, max_parallel_gates=2, decoders=2,
                      classical_data_bandwidth=21, qubit_routing_bandwidth=4, ancilla_bandwidth=2)
EXPECTED_ERRORS = dict(qubits='QUBIT_CAPACITY',
    **{name: 'SERVICE_CAPACITY' for name in EXPECTED_PEAKS},
    gate1q_ns='CALL_SPAN', gate2q_ns='CALL_OWNERSHIP', measure_ns='QUBIT_BUSY',
    reset_ns='QUBIT_BUSY', route_latency_ns='QUBIT_BUSY', decoder_latency_ns='CALL_SPAN',
    magic_state_latency_ns='QUBIT_BUSY', pauli_frame_update_ns='QUBIT_BUSY')


def changed_text(parameter, value):
    text = read_program(SOURCE).replace('\r\n', '\n')
    # Machine declarations are executable syntax; the schedule and contracts stay fixed.
    text, count = re.subn(r'(machine \{[^\n]*?\b' + re.escape(parameter) + r': )\d+',
                         lambda match: match[1] + str(value), text, count=1)
    assert count == 1
    return text


def baseline():
    return execute(parse_source(SOURCE))


def audit():
    """Record executable controls, including their exact error and mutated text digest."""
    original = parse_source(SOURCE)
    changes = dict(CAPACITY_CONTROLS)
    changes.update({name: original.machine[name] + 1 for name in LATENCY_HEADERS})
    assert set(changes) == set(original.machine) == set(EXPECTED_ERRORS)
    result = baseline()
    assert (result['peak_qubits'], result['final_time_ns']) == (6, 23800)
    assert result['service_peaks'] == EXPECTED_PEAKS
    controls = []
    for name, value in changes.items():
        text = changed_text(name, value)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text, encoding='utf-8')
            mutated = parse_source(path)
            assert (mutated.body, mutated.gadgets, mutated.specs) == (
                original.body, original.gadgets, original.specs)
            assert {key for key in original.machine
                    if original.machine[key] != mutated.machine[key]} == {name}
            try:
                execute(mutated)
            except VMError as error:
                assert error.info['code'] == EXPECTED_ERRORS[name], error.info
                controls.append(dict(parameter=name, before=original.machine[name], after=value,
                    sha256=hashlib.sha256(text.encode('utf-8')).hexdigest(), error=error.info))
            else:
                raise AssertionError(f'{name}: invalid schedule was accepted')
    paths = [SOURCE, Path(__file__), ROOT / 'ftq_vm/sysprog.py']
    return dict(passed=True, source=str(SOURCE.relative_to(ROOT)), baseline=result, controls=controls,
                source_hashes={str(p.relative_to(ROOT)): hashlib.sha256(read_program_bytes(p)).hexdigest()
                               for p in paths})


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = json.dumps(audit(), indent=2) + '\n'
    if args.output:
        args.output.write_text(report, encoding='utf-8')
    else:
        print(report, end='')
