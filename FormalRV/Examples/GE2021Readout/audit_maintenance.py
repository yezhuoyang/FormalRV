"""Independent controls for extraction/atomic-decoder maintenance batches.

Extraction bodies are copied verbatim from the real readout. The controls use the tighter
already-proved leaf service profile so bandwidth changes test the decoder, rather than an
unrelated conservative extraction reservation. The real source and machine are not edited.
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


def render(batches=9, rounds=3, latency=12000, bandwidth=192, extra_data=729):
    assert batches > 0 and rounds > 0 and latency > 0
    source = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n')
    header, gadgets = source.split('\ngadget surfaceRound[', 1)
    gadgets, _ = gadgets.split('\ngadget readout[', 1)
    header = '\n'.join(line for line in header.splitlines()
                       if not line.startswith(('resource {', '# resource scheduler:')))
    header = header.split('spec readout:', 1)[0]
    header = header.replace('classical_data_bandwidth: 192 bits/us',
                            f'classical_data_bandwidth: {bandwidth} bits/us', 1)
    header = header.replace('decoder_latency_ns: 12000 ns', f'decoder_latency_ns: {latency} ns', 1)
    header = header.replace('decode_syndrome=12000', f'decode_syndrome={latency}', 1)
    header = header.replace('react=12000', f'react={latency}', 1)
    # These are the certified LeafServices reservations, not measured VM guesses.
    header = header.replace(
        'gates: 96 total, factories: 0 total, decoders: 12 total, '
        'classical_data_bandwidth: 192 bits/us, qubit_routing_bandwidth: 12 qubits/us, '
        'ancilla_bandwidth: 20 qubits/us',
        'gates: 12 total, factories: 0 total, decoders: 0 total, '
        'classical_data_bandwidth: 12 bits/us, qubit_routing_bandwidth: 12 qubits/us, '
        'ancilla_bandwidth: 18 qubits/us')
    period = 353800 * rounds + latency
    end = 9820440 + batches * period
    finish = end + latency
    peak = 1413 + extra_data
    bits = 728 * rounds
    header += ('spec program:\n'
               f'  resource {{ qubits_min: {729+extra_data} total, qubits: {peak} total, '
               f'runtime_min: {351000*rounds*batches} ns, runtime: {finish} ns }}\n')
    body = (f'program[data: {729+extra_data}, ancilla: {55+bits*batches}, c: 0, '
            f'syndrome: {54+bits*batches}]:\n')
    for i in range(0, 55, 8):
        count = min(8, 55-i)
        body += (f'  @{400*(i//8)} ns request_ancilla count={count} '
                 f'ancilla[{i}:{i+count-1}]\n')
    body += ('  for 0 <= h < 54 every 0 ns:\n'
             '    @2800 ns measure basis=Z ancilla[h] -> syndrome[h]\n'
             f'  for 0 <= batch < {batches} every {period} ns:\n'
             f'    for 0 <= r < {rounds} every 353800 ns:\n'
             f'      @9820440 ns call surfaceRound({extra_data}, 55+batch*{bits}+r*728, '
             f'54+batch*{bits}+r*728)\n'
             f'    @{9820440+353800*rounds} ns syndrome[54+batch*{bits}:'
             f'54+batch*{bits}+{bits-1}] -> decode_syndrome rounds={rounds}\n'
             f'  @{end} ns syndrome[0:53] -> decode_syndrome rounds=27\n'
             f'  @{finish} ns release_ancilla count=55 ancilla[0:54]\n')
    return header + '\ngadget surfaceRound[' + gadgets + '\n' + body


def check():
    report = dict(scope='maintenance batches with pending caller syndrome and live caller qubits',
                  full_readout_resource_proved=False, positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-maintenance-') as directory:
        folder = Path(directory)

        def run(label, text):
            path = folder / (label + '.sysprog')
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=2000000)

        for batches, rounds, latency, bandwidth in [
                (1, 1, 12000, 192), (1, 2, 12000, 192), (1, 3, 12000, 182),
                (2, 3, 12000, 192), (9, 3, 12000, 192), (1, 3, 13000, 168)]:
            label = f'b{batches}_r{rounds}_latency{latency}_bw{bandwidth}'
            result = run(label, render(batches, rounds, latency, bandwidth))
            expected = 9820440 + batches*(353800*rounds+latency) + latency
            assert (result['peak_qubits'], result['final_time_ns']) == (2142, expected)
            report['positive'][label] = {key: result[key] for key in
                ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks') if key in result}

        original = render(1)
        end = 9820440 + 1073400
        cases = {
            'four_rounds_exceed_window': (render(1, 4), 'SERVICE_CAPACITY'),
            'bandwidth181_too_small': (render(1, 3, 12000, 181), 'SERVICE_CAPACITY'),
            'latency11000_too_short': (render(1, 3, 11000, 192), 'SERVICE_CAPACITY'),
            'no_decoder_slot': (original.replace('decoders: 12 total', 'decoders: 0 total', 1),
                                'SERVICE_CAPACITY'),
            'pending_caller_records_not_decoded': (original.replace(
                f'  @{end} ns syndrome[0:53] -> decode_syndrome rounds=27\n', ''),
                'PENDING_SYNDROME'),
            'caller_record_collision': (original.replace('54+batch*2184+r*728',
                                                          '53+batch*2184+r*728'),
                                        'RECORD_OVERWRITE'),
        }
        for label, (text, code) in cases.items():
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == code, error.info
                report['rejected'][label] = error.info
            else:
                raise AssertionError('invalid maintenance accepted: ' + label)
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
