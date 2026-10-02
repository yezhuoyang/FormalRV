"""Check the verbatim readout preparation, including its live-output boundary."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from FormalRV.Examples.GE2021Readout.audit_surgery_source import actual_prefix, fixture


def preparation():
    return actual_prefix().split('  for 0 <= rv_s < 27 ', 1)[0]


def control(blocks=1, patch=0, abase=0):
    header, body = fixture(blocks, patch, abase).split('program[data:', 1)
    declaration = 'program[data:' + body.splitlines()[0] + '\n'
    header = header.replace('runtime_min: 81000 ns', 'runtime_min: 2760 ns')
    header = header.replace('runtime: 279840 ns', 'runtime: 3240 ns')
    return (header + declaration + preparation()
            + f'  @3240 ns release_ancilla count=55 ancilla[{abase}:{abase+54}]\n')


def check():
    report = dict(scope='actual preparation and control-only release at its live boundary',
                  prefix_sha256=hashlib.sha256(preparation().encode()).hexdigest(),
                  positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-preparation-') as directory:
        def run(label, text):
            path = Path(directory) / (label + '.sysprog')
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=5000)

        base = control()
        for label, text, peak in [
                ('base', base, 784),
                ('relocated', control(3, 2, 101), 2242),
                ('tight_supply', base.replace('qubits: 20000000 total', 'qubits: 784 total')
                 .replace('max_parallel_gates: 96 total', 'max_parallel_gates: 1 total')
                 .replace('decoders: 12 total', 'decoders: 0 total')
                 .replace('factories: 28 total', 'factories: 0 total')
                 .replace('factories=28', 'factories=0')
                 .replace('classical_data_bandwidth: 192 bits/us',
                          'classical_data_bandwidth: 0 bits/us')
                 .replace('qubit_routing_bandwidth: 12 qubits/us',
                          'qubit_routing_bandwidth: 0 qubits/us'), 784)]:
            result = run(label, text)
            assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (
                10, peak, 3240), result
            report['positive'][label] = {key: result[key] for key in
                ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks') if key in result}

        variants = {
            'ancilla_bandwidth': (base.replace('ancilla_bandwidth: 20 qubits/us',
                                               'ancilla_bandwidth: 19 qubits/us'), 'SERVICE_CAPACITY'),
            'preparation_latency': (base.replace('reset_ns: 400 ns', 'reset_ns: 401 ns')
                                    .replace('request_ancilla=400', 'request_ancilla=401'), 'QUBIT_BUSY'),
            'gate_latency': (base.replace('gate1q_ns: 40 ns', 'gate1q_ns: 2841 ns')
                             .replace('gate1q=40', 'gate1q=2841'), 'QUBIT_BUSY'),
            'gate_count': (base.replace('max_parallel_gates: 96 total',
                                        'max_parallel_gates: 0 total'), 'SERVICE_CAPACITY'),
            'qubit_capacity': (base.replace('qubits: 20000000 total', 'qubits: 783 total'),
                               'QUBIT_CAPACITY'),
            'early_boundary': (base.replace('@3240 ns release_ancilla', '@3239 ns release_ancilla'),
                               'QUBIT_BUSY'),
            'missing_allocation': (base.replace(next(line for line in base.splitlines(True)
                                                    if '@0 ns  request_ancilla' in line), ''),
                                   'USE_BEFORE_ALLOCATION'),
            'missing_last_batch': (base.replace('rv_prepare_batch < 7 ', 'rv_prepare_batch < 6 '),
                                   'USE_BEFORE_ALLOCATION'),
        }
        for label, (text, expected) in variants.items():
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == expected, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError(f'invalid preparation accepted: {label}')
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
