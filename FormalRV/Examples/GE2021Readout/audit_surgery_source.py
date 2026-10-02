"""Independent controls for the actual GE2021 allocation and surgery prefix.

The source loop is preserved verbatim; only its enclosing caller bindings and the
standalone control's decoder/release suffix are supplied here.
"""
import hashlib
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from ftq_vm.sysprog import VMError, execute, parse_source


def actual_prefix():
    source = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n')
    readout = source.split('\ngadget readout[', 1)[1].splitlines()
    start = next(i for i, line in enumerate(readout)
                 if line.startswith('    @0 ns  request_ancilla'))
    stop = next(i for i, line in enumerate(readout)
                if line.startswith('    for 0 <= rv_r < 27 '))
    prefix = '\n'.join(line[2:] for line in readout[start:stop]) + '\n'
    assert 'for 0 <= rv_s < 27 every 9800 ns:' in prefix
    return prefix


def fixture(blocks=1, patch=0, abase=0, cbase=0):
    source = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n')
    header = source.split('spec surfaceRound:', 1)[0]
    header = '\n'.join(line for line in header.splitlines()
                       if not line.startswith(('resource {', '# resource scheduler:')))
    values = dict(rv_pabase=abase, i=0, dataBlocks=blocks, rv_database=patch,
                  pBase=0, numMults=0, wBase=0, rv_recbase=cbase)
    header += ('\nparams ' + ', '.join(values) + '\nwitness '
               + ', '.join(f'{key}={value}' for key, value in values.items()) + '\n'
               'spec program:\n'
               f'  resource {{ qubits_min: {blocks*729} total, qubits: {blocks*729+55} total, '
               'runtime_min: 81000 ns, runtime: 279840 ns }\n')
    body = (f'program[data: {blocks*729}, ancilla: {abase+55}, c: {cbase+54}, syndrome: 0]:\n'
            + actual_prefix()
            + f'  @267840 ns c[{cbase}:{cbase+53}] -> decode_syndrome rounds=27\n'
            + f'  @279840 ns release_ancilla count=55 ancilla[{abase}:{abase+54}]\n')
    return header + body


def check():
    report = dict(scope='verbatim allocation and 27-round surgery prefix plus control cleanup',
                  prefix_sha256=hashlib.sha256(actual_prefix().encode()).hexdigest(),
                  positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-surgery-') as directory:
        def run(label, source):
            path = Path(directory) / (label + '.sysprog')
            path.write_text(source, encoding='utf-8')
            return execute(parse_source(path), max_ops=5000)

        for label, source, peak in [
                ('base', fixture(), 784),
                ('relocated', fixture(3, 2, 101, 77), 2242),
                ('faster_preparation_and_routing', fixture()
                 .replace('reset_ns: 400 ns', 'reset_ns: 200 ns')
                 .replace('request_ancilla=400', 'request_ancilla=200')
                 .replace('ancilla_bandwidth: 20 qubits/us', 'ancilla_bandwidth: 40 qubits/us')
                 .replace('route_latency_ns: 1500 ns', 'route_latency_ns: 750 ns')
                 .replace('transit=1500', 'transit=750')
                 .replace('qubit_routing_bandwidth: 12 qubits/us',
                          'qubit_routing_bandwidth: 24 qubits/us')
                 .replace('runtime_min: 81000 ns', 'runtime_min: 37125 ns'), 784),
                ('tight_supply', fixture().replace('qubits: 20000000 total', 'qubits: 784 total')
                 .replace('decoders: 12 total', 'decoders: 1 total')
                 .replace('max_parallel_gates: 96 total', 'max_parallel_gates: 1 total')
                 .replace('classical_data_bandwidth: 192 bits/us',
                          'classical_data_bandwidth: 5 bits/us'), 784)]:
            result = run(label, source)
            assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (
                1010, peak, 279840), result
            report['positive'][label] = {key: result[key] for key in
                ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks') if key in result}

        source = fixture()
        variants = {
            'routing_bandwidth': source.replace('qubit_routing_bandwidth: 12 qubits/us',
                                                 'qubit_routing_bandwidth: 11 qubits/us'),
            'ancilla_bandwidth': source.replace('ancilla_bandwidth: 20 qubits/us',
                                                 'ancilla_bandwidth: 19 qubits/us'),
            'classical_bandwidth': source.replace('classical_data_bandwidth: 192 bits/us',
                                                   'classical_data_bandwidth: 1 bits/us'),
            'decode_transfer_bandwidth': source.replace('classical_data_bandwidth: 192 bits/us',
                                                         'classical_data_bandwidth: 4 bits/us'),
            'decoder_count': source.replace('decoders: 12 total', 'decoders: 0 total'),
            'gate_count': source.replace('max_parallel_gates: 96 total',
                                          'max_parallel_gates: 0 total'),
            'qubit_capacity': source.replace('qubits: 20000000 total', 'qubits: 783 total'),
            'missing_route': source.replace(
                next(line for line in source.splitlines(True) if '@3280 ns  route ' in line), ''),
            'missing_allocation': source.replace(
                next(line for line in source.splitlines(True) if '@0 ns  request_ancilla ' in line), ''),
            'missing_release': source.replace(
                '  @279840 ns release_ancilla count=55 ancilla[0:54]\n', ''),
        }
        expected = dict(routing_bandwidth='SERVICE_CAPACITY', ancilla_bandwidth='SERVICE_CAPACITY',
                        classical_bandwidth='SERVICE_CAPACITY',
                        decode_transfer_bandwidth='SERVICE_CAPACITY',
                        decoder_count='SERVICE_CAPACITY', gate_count='SERVICE_CAPACITY',
                        qubit_capacity='QUBIT_CAPACITY', missing_route='ROUTE_REQUIRED',
                        missing_allocation='USE_BEFORE_ALLOCATION', missing_release='ANCILLA_LEAK')
        for label, machine, hold, old, new, code in [
                ('preparation_latency', 'reset_ns', 'request_ancilla', 400, 401, 'QUBIT_BUSY'),
                ('routing_latency', 'route_latency_ns', 'transit', 1500, 1501, 'QUBIT_BUSY'),
                ('gate1_latency', 'gate1q_ns', 'gate1q', 40, 41, 'QUBIT_BUSY'),
                ('gate2_latency', 'gate2q_ns', 'gate2q', 80, 81, 'QUBIT_BUSY'),
                ('measurement_latency', 'measure_ns', 'measure', 700, 701, 'RECORD_NOT_READY')]:
            variants[label] = source.replace(f'{machine}: {old} ns', f'{machine}: {new} ns')\
                                    .replace(f'{hold}={old}', f'{hold}={new}')
            expected[label] = code
        for label, text in variants.items():
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == expected[label], (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError(f'invalid surgery control accepted: {label}')
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
