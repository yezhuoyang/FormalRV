"""Independent execution of the connected active prefix and other-patch maintenance.

The final two decoders and release are control-only cleanup. The full case copies all
27 active rounds and both nine-batch maintenance loops from the compiled source.
"""
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from FormalRV.Examples.GE2021Readout.audit_active_handoff import fixture as active_fixture
from FormalRV.Examples.GE2021Readout.audit_maintenance_source import actual_loop


def fixture(batches=9, patches=2):
    text = active_fixture(27, 1458)
    header, program = text.split('\nprogram[', 1)
    _, body = program.split('\n', 1)
    prefix, cleanup = body.split('  @9820440 ns syndrome[0:', 1)
    cleanup = '  @9820440 ns syndrome[0:' + cleanup
    header = header.replace('params rv_pabase', 'params bits, gSep, pieceLen, rv_pabase')
    header = header.replace('witness rv_pabase',
                            'witness bits=1, gSep=1, pieceLen=1, rv_pabase')
    elapsed = 1073400*batches*patches
    finish = 9946815+elapsed
    # Recompute the schedule-independent routing work for each control's source.
    lower = (114696000+12636000*batches*patches)//12
    header = header.replace('runtime_min: 9477000 ns', f'runtime_min: {lower} ns')
    header = header.replace('runtime: 9946815 ns', f'runtime: {finish} ns')
    header, changed = re.subn(r'(spec surfaceRound:\n)  resource \{[^\n]+\}',
        r'\1  resource { qubits: 1358 total, runtime: 353800 ns, '
        'gates: 12 total, factories: 0 total, decoders: 0 total, '
        'classical_data_bandwidth: 12 bits/us, qubit_routing_bandwidth: 12 qubits/us, '
        'ancilla_bandwidth: 18 qubits/us, pending_syndrome_bits: 728 total }', header)
    assert changed == 1
    header = header.replace('qubits: 20000000 total', 'qubits: 2871 total')
    header = header.replace('factories: 28 total', 'factories: 0 total')
    header = header.replace('factories=28', 'factories=0')
    header = header.replace('max_parallel_gates: 96 total', 'max_parallel_gates: 12 total')
    header = header.replace('decoders: 12 total', 'decoders: 1 total')
    loop = actual_loop().replace('rv_maint_decode < 9 ', f'rv_maint_decode < {batches} ')
    body = prefix + f'  for 1 <= rv_maint_patch < {1+patches} every {1073400*batches} ns:\n'
    body += '\n'.join('  '+line for line in loop.splitlines())+'\n'
    cleanup = re.sub(r'@(\d+) ns', lambda m: f'@{int(m[1])+elapsed} ns', cleanup)
    return (header+'\nprogram[data: 2187, ancilla: 78679, c: 54, syndrome: 196938]:\n'
            +body+cleanup)


def check():
    report = dict(scope='connected active prefix and maintenance; zero syndrome frame; '
                        'control-only final cleanup', positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-maintenance-chain-') as directory:
        def run(label, text):
            path = Path(directory)/(label+'.sysprog')
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=600000)

        for label, batches, patches in [('one_batch', 1, 1), ('full_two_patches', 9, 2)]:
            result = run(label, fixture(batches, patches))
            expected = (165279+18253*batches*patches, 2871,
                        9946815+1073400*batches*patches)
            observed = tuple(result[key] for key in
                             ('operations', 'peak_qubits', 'final_time_ns'))
            assert observed == expected, (label, observed, expected)
            report['positive'][label] = {key: result[key] for key in
                ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks')}

        base = fixture(1, 1)
        # Corrupt a private workspace address to alias the retained surgery ancillas.
        old = ('rv_pabase + i*(dataBlocks*19656 + 19711) + rv_maint_patch*19656 + '
               '(rv_maint_decode*3 + rv_maint_round)*728 + 19711')
        assert base.count(old) == 1
        variants = {
            'retained_ancilla_collision': (
                base.replace(old, '(rv_maint_decode*3 + rv_maint_round)*728'),
                'DOUBLE_ALLOCATION'),
            'missing_maintenance_decoder': (
                '\n'.join(line for line in base.splitlines()
                          if not ('decode_syndrome' in line and 'rv_maint_decode' in line))+'\n',
                'PENDING_SYNDROME'),
            'decoder_slot_absent': (base.replace('decoders: 1 total', 'decoders: 0 total'),
                                    'SERVICE_CAPACITY'),
            'resident_qubit_shortfall': (base.replace('qubits: 2871 total',
                                                      'qubits: 2870 total'), 'QUBIT_CAPACITY'),
        }
        for label, (text, expected) in variants.items():
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == expected, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError(f'invalid connected maintenance accepted: {label}')
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
