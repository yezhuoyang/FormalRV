"""Exercise the actual emitted helper interfaces without expanding the masked caller."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program, read_program_bytes


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def fixture(lines, name, ancilla=False):
    start = next(i for i, line in enumerate(lines) if line.startswith(f'gadget {name}['))
    stop = next(i for i in range(start + 1, len(lines))
                if lines[i].startswith(('gadget ', 'program[')))
    spec = next(i for i, line in enumerate(lines) if line == f'spec {name}:')
    header = [line for line in lines if line.startswith(('# schedule ', '# holds ', 'machine {'))]
    header += lines[spec:spec + 3]
    header += ['spec program:', '  resource { qubits_min: 729 total, qubits: 1457 total, '
               'runtime_min: 351000 ns, runtime: 700000 ns }']
    body = ['program[data: 729, ancilla: 728, c: 0, syndrome: 728]:',
            '  @0 ns  call surfaceRound(0, 0, 0)',
            '  @353800 ns  syndrome[0:727] -> decode_syndrome  rounds=1']
    if ancilla:
        body = ['program[data: 0, ancilla: 1457, c: 0, syndrome: 728]:',
                '  for 0 <= i < 729 every 400 ns:',
                '    @0 ns  request_ancilla  count=1  ancilla[i]',
                '  @291600 ns  call surfaceRoundLogicalAncilla(0, 729, 0)',
                '  @645400 ns  syndrome[0:727] -> decode_syndrome  rounds=1',
                '  @657400 ns  release_ancilla  count=729  ancilla[0:728]']
    return '\n'.join(header + [''] + lines[start:stop] + body) + '\n'


def main():
    source = HERE / 'cPrepMasked.sysprog'
    watched = [source, Path(__file__), *(ROOT / 'ftq_vm').glob('*.py')]
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    lines = read_program(source).replace('\r\n', '\n').splitlines()
    data = fixture(lines, 'surfaceRound')
    ancilla = fixture(lines, 'surfaceRoundLogicalAncilla', True)

    def repeated(count, streamed=False):
        prefix = data.rsplit('\nprogram[', 1)[0].replace('runtime: 700000 ns', 'runtime: 2000000 ns')
        decoder = ('  @reps*353800 ns  syndrome[0:reps*728 - 1] -> decode_syndrome  rounds=reps' +
                   ('  input_ns=(reps*728*1000 + 191)/192 ns' if streamed else ''))
        return (f'params reps\nwitness reps={count}\n' + prefix +
                '\nprogram[data: 729, ancilla: reps*728, c: 0, syndrome: reps*728]:\n'
                '  for 0 <= i < reps every 353800 ns:\n'
                '    @0 ns  call surfaceRound(0, i*728, i*728)\n' + decoder + '\n')

    results = []
    with tempfile.TemporaryDirectory(prefix='ge2021_helper_interfaces_') as folder:
        path = Path(folder) / 'helper.sysprog'

        def check(name, text, expected_error=None, finish=None):
            path.write_text(text, encoding='utf-8')
            try:
                result = execute(parse_source(path), max_ops=30000)
            except VMError as error:
                assert expected_error and error.info['code'] in expected_error, error.info
                results.append(dict(name=name, rejected=error.info['code']))
                return
            assert expected_error is None, (name, 'invalid interface was accepted')
            assert not result['missing_public_interfaces']
            assert result['final_time_ns'] == finish
            assert result['peak_qubits'] == 1358
            results.append(dict(name=name, operations=result['operations'],
                                peak_qubits=result['peak_qubits'], final_time_ns=finish))

        check('actual data helper', data, finish=365800)
        check('actual ancilla helper', ancilla, finish=657400)
        check('smaller private reservation', data.replace('private_qubits: 629 total',
              'private_qubits: 628 total'), expected_error={'GADGET_INTERFACE', 'GADGET_MEMORY'})
        check('missing borrowed qubit', data.replace('borrows: data[dbase:dbase + 728]',
              'borrows: data[dbase:dbase + 727]'), expected_error={'GADGET_INTERFACE'})
        check('missing pending syndrome', data.replace('pending: syndrome[cbase:cbase + 727]',
              'pending: syndrome[cbase:cbase + 726]'), expected_error={'GADGET_INTERFACE'})
        for field, value, unit in [('decoders', 12, 'total'),
                                   ('classical_data_bandwidth', 192, 'bits/us'),
                                   ('qubit_routing_bandwidth', 12, 'qubits/us'),
                                   ('ancilla_bandwidth', 20, 'qubits/us'),
                                   ('max_parallel_gates', 96, 'total')]:
            check('unavailable ' + field,
                  data.replace(f'{field}: {value} {unit}', f'{field}: 0 {unit}', 1),
                  expected_error={'SERVICE_CAPACITY'})
        check('decoder latency +1000 ns', data.replace('decode_syndrome=12000',
              'decode_syndrome=13000').replace('decoder_latency_ns: 12000 ns',
              'decoder_latency_ns: 13000 ns').replace('react=12000', 'react=13000'), finish=366800)
        check('three calls, one 2184-bit decoder request', repeated(3), finish=1073400)
        check('four calls exceed atomic decoder bandwidth', repeated(4),
              expected_error={'SERVICE_CAPACITY'})
        check('four calls, streamed 2912-bit decoder request', repeated(4, True), finish=1442367)
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in watched}
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  scope='Actual emitted extraction helpers and exact public boundaries; '
                        'not a whole masked-caller resource certificate',
                  compiled_source_sha256=digest(source), controls=results, inputs_sha256=before)
    (HERE / 'INTERFACE_CONTROLS.json').write_text(json.dumps(report, indent=2) + '\n',
                                                encoding='utf-8')
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
