"""Cross-check actual preparation/surgery feeding extraction, with control-only cleanup."""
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
from FormalRV.Examples.GE2021Readout.audit_surgery_source import actual_prefix


def active_loop():
    lines = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n').splitlines()
    start = next(i for i, line in enumerate(lines)
                 if line == '    for 0 <= rv_r < 27 every 353800 ns:')
    assert 'call surfaceRound(' in lines[start + 1]
    return '\n'.join(line[2:] for line in lines[start:start + 2]) + '\n'


def fixture(rounds=27, extra=0):
    source = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n')
    header = source.split('spec readout:', 1)[0]
    header = '\n'.join(line for line in header.splitlines()
                       if not line.startswith(('resource {', '# resource scheduler:')))
    gadgets = '\ngadget surfaceRound[' + source.split('\ngadget surfaceRound[', 1)[1]\
        .split('\ngadget readout[', 1)[0]
    values = dict(rv_pabase=0, i=0, dataBlocks=(729+extra+728)//729, rv_database=0,
                  pBase=0, numMults=0, wBase=0, rv_recbase=0, rv_synbase=0)
    boundary = 267840 + 353800 * rounds
    transfer = (728000 * rounds + 191) // 192
    finish = boundary + transfer + 24000
    header += ('\nspec program:\n'
               f'  resource {{ qubits_min: {729+extra} total, qubits: {1413+extra} total, '
               f'runtime_min: {351000*rounds} ns, runtime: {finish} ns }}\n'
               'params ' + ', '.join(values) + '\nwitness '
               + ', '.join(f'{key}={value}' for key, value in values.items()) + '\n')
    loop = active_loop().replace('rv_r < 27 ', f'rv_r < {rounds} ')
    body = (f'program[data: {729+extra}, ancilla: {55+728*rounds}, c: 54, '
            f'syndrome: {728*rounds}]:\n' + actual_prefix() + loop
            + f'  @{boundary} ns syndrome[0:{728*rounds-1}] -> decode_syndrome '
              f'rounds={rounds} input_ns={transfer} ns\n'
            + f'  @{boundary+transfer+12000} ns c[0:53] -> decode_syndrome rounds=27\n'
            + f'  @{finish} ns release_ancilla count=55 ancilla[0:54]\n')
    return header + gadgets + '\n' + body


def check():
    report = dict(scope='actual preparation and surgery followed by active extraction; '
                        'only loop count varies in short controls; standalone cleanup',
                  prefix_sha256=hashlib.sha256(actual_prefix().encode()).hexdigest(),
                  active_loop_sha256=hashlib.sha256(active_loop().encode()).hexdigest(),
                  positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-active-handoff-') as directory:
        def run(label, text):
            path = Path(directory) / (label + '.sysprog')
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=200000)

        for rounds, extra in [(1, 0), (2, 17), (27, 1458)]:
            label = f'rounds{rounds}_extra{extra}'
            result = run(label, fixture(rounds, extra))
            expected = (1011 + 6084*rounds, 1413+extra,
                        267840 + 353800*rounds + (728000*rounds+191)//192 + 24000)
            observed = tuple(result[key] for key in ('operations', 'peak_qubits', 'final_time_ns'))
            assert observed == expected, (label, observed, expected)
            report['positive'][label] = {key: result[key] for key in
                ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks')}

        base = fixture(1)
        variants = {
            'insufficient_resident_capacity': (base.replace('qubits: 20000000 total',
                                                            'qubits: 1412 total'), 'QUBIT_CAPACITY'),
            'caller_ancilla_collision': (base.replace('rv_r*728 + 55', 'rv_r*728 + 54'),
                                        'DOUBLE_ALLOCATION'),
            'gate_count': (base.replace('max_parallel_gates: 96 total',
                                        'max_parallel_gates: 11 total'), 'SERVICE_CAPACITY'),
            'routing_bandwidth': (base.replace('qubit_routing_bandwidth: 12 qubits/us',
                                               'qubit_routing_bandwidth: 11 qubits/us'),
                                  'SERVICE_CAPACITY'),
            'ancilla_bandwidth': (base.replace('ancilla_bandwidth: 20 qubits/us',
                                               'ancilla_bandwidth: 19 qubits/us'), 'SERVICE_CAPACITY'),
            'decoder_count': (base.replace('decoders: 12 total', 'decoders: 0 total'),
                              'SERVICE_CAPACITY'),
            'classical_bandwidth': (base.replace('classical_data_bandwidth: 192 bits/us',
                                                 'classical_data_bandwidth: 191 bits/us'),
                                    'SERVICE_CAPACITY'),
        }
        for label, (text, expected) in variants.items():
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == expected, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError(f'invalid handoff accepted: {label}')
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
