"""Independent VM controls for retained caller qubits, records, and historical peak.

The real extraction gadgets are copied verbatim from the compiled readout. These are
component controls, not a claim of a full readout or paper Lean certificate.
"""
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from ftq_vm.sysprog import VMError, execute, parse_source


def render(n=27, extra_data=0, old_workspace=0, data_base=0):
    assert 0 <= data_base <= extra_data
    source = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n')
    header, gadgets = source.split('\ngadget surfaceRound[', 1)
    gadgets, _ = gadgets.split('\ngadget readout[', 1)
    header = '\n'.join(line for line in header.splitlines()
                       if not line.startswith(('resource {', '# resource scheduler:')))
    header = header.split('spec readout:', 1)[0]
    finish = 267840 + 353800 * n + (728000 * n + 191) // 192 + 24000
    peak = extra_data + max(1358 + 55, 729 + old_workspace)
    header += ('spec program:\n'
               f'  resource {{ qubits_min: {729 + extra_data} total, qubits: {peak} total, '
               f'runtime_min: {351000*n} ns, runtime: {finish} ns }}\n')
    width = 55 + 728 * n
    prefix = ''
    start = 0
    if old_workspace:
        # Retired identities occupy a separate SSA frame and are never recycled.
        for i in range(0, old_workspace, 8):
            count = min(8, old_workspace - i)
            prefix += (f'  @{400*(i//8)} ns request_ancilla count={count} '
                       f'ancilla[{width+i}:{width+i+count-1}]\n')
        start = 400 * ((old_workspace + 7) // 8)
        prefix += (f'  @{start} ns release_ancilla count={old_workspace} '
                   f'ancilla[{width}:{width+old_workspace-1}]\n')
    for i in range(0, 55, 8):
        count = min(8, 55 - i)
        prefix += (f'  @{start+400*(i//8)} ns request_ancilla count={count} '
                   f'ancilla[{i}:{i+count-1}]\n')
    prefix += ('  for 0 <= j < 54 every 0 ns:\n'
               f'    @{start+2800} ns measure basis=Z ancilla[j+1] -> c[j]\n')
    body = (f'program[data: {729+extra_data}, ancilla: {width+old_workspace}, c: 54, syndrome: {728*n}]:\n'
            + prefix + f'  for 0 <= i < {n} every 353800 ns:\n'
            f'    @267840 ns call surfaceRound({data_base}, 55+728*i, 728*i)\n'
            f'  @{267840+353800*n} ns syndrome[0:{728*n-1}] -> decode_syndrome '
            f'rounds={n} input_ns={(728000*n+191)//192} ns\n'
            f'  @{finish-12000} ns c[0:53] -> decode_syndrome rounds=27\n'
            f'  @{finish} ns release_ancilla count=55 ancilla[0:54]\n')
    return header + '\ngadget surfaceRound[' + gadgets + '\n' + body


def check():
    report = dict(scope='independent extraction caller-frame controls',
                  full_readout_resource_proved=False, positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-caller-frame-') as directory:
        folder = Path(directory)

        def run(label, source):
            path = folder / (label + '.sysprog')
            path.write_text(source, encoding='utf-8')
            return execute(parse_source(path), max_ops=2000000)

        for n, extra, old, base in [(1, 0, 0, 0), (2, 0, 0, 0), (27, 0, 0, 0),
                                    (1, 100, 0, 0), (1, 200, 0, 100), (1, 0, 1500, 0)]:
            label = f'n{n}_other_data{extra}_earlier_workspace{old}_data_base{base}'
            result = run(label, render(n, extra, old, base))
            expected_peak = extra + max(1413, 729 + old)
            expected_finish = 267840 + 353800*n + (728000*n+191)//192 + 24000
            assert (result['peak_qubits'], result['final_time_ns']) == (expected_peak, expected_finish)
            report['positive'][label] = {key: result[key] for key in
                ('operations', 'peak_qubits', 'final_time_ns')}

        original = render(1)
        cases = {
            'caller_qubit_reallocated': original.replace('55+728*i', '54+728*i'),
            'retired_caller_identity_reused': render(1, old_workspace=1500).replace(
                '55+728*i', '783+728*i'),
            'caller_record_overwritten': original.replace(
                '  for 0 <= i < 1 every 353800 ns:',
                '  @4000 ns measure basis=Z ancilla[0] -> c[0]\n'
                '  for 0 <= i < 1 every 353800 ns:'),
            'forgotten_caller_qubits_in_spec': original.replace('qubits: 1413 total', 'qubits: 1412 total'),
            'insufficient_qubits': original.replace('qubits: 20000000 total', 'qubits: 1412 total', 1),
            'insufficient_ancilla_bandwidth': original.replace('ancilla_bandwidth: 20 qubits/us',
                                                              'ancilla_bandwidth: 19 qubits/us', 1),
            'insufficient_routing_bandwidth': original.replace('qubit_routing_bandwidth: 12 qubits/us',
                                                              'qubit_routing_bandwidth: 11 qubits/us', 1),
            'insufficient_classical_bandwidth': original.replace('classical_data_bandwidth: 192 bits/us',
                                                                'classical_data_bandwidth: 191 bits/us', 1),
            'no_decoder': original.replace('decoders: 12 total', 'decoders: 0 total', 1),
            'insufficient_gates': original.replace('max_parallel_gates: 96 total',
                                                   'max_parallel_gates: 11 total', 1),
        }
        expected_codes = {
            'caller_qubit_reallocated': 'DOUBLE_ALLOCATION',
            'retired_caller_identity_reused': 'SSA_REALLOCATION',
            'caller_record_overwritten': 'RECORD_OVERWRITE',
            'forgotten_caller_qubits_in_spec': 'PROGRAM_BUDGET',
            'insufficient_qubits': 'QUBIT_CAPACITY',
        }
        for label, source in cases.items():
            assert source != original
            try:
                run(label, source)
            except VMError as error:
                assert error.info['code'] == expected_codes.get(label, 'SERVICE_CAPACITY'), error.info
                report['rejected'][label] = error.info
            else:
                raise AssertionError('invalid frame accepted: ' + label)

        source = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n')
        single = source.replace('pieceLen=1', 'pieceLen=0').replace('dataBlocks=3', 'dataBlocks=1')
        assert single != source
        result = run('actual_single_readout', single)
        assert (result['peak_qubits'], result['final_time_ns']) == (1413, 9947515)
        report['actual_single_readout'] = {key: result[key] for key in
            ('operations', 'peak_qubits', 'final_time_ns', 'reserved_until_ns')}
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
