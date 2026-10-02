"""Execute the verbatim nested maintenance loop at different caller scopes.

This is an independent VM control, not a whole-readout or whole-paper certificate.
It reuses only the established control header and the unchanged extraction gadgets.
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
from ftq_vm.sysprog import execute, parse_source
from FormalRV.Examples.GE2021Readout.audit_maintenance import render


def actual_loop():
    lines = read_program(HERE / 'readout.sysprog').replace('\r\n', '\n').splitlines()
    matches = [i for i, line in enumerate(lines)
               if line.startswith('        for 0 <= rv_maint_decode < 9 ')]
    assert len(matches) == 1, 'actual readout maintenance loop missing or ambiguous'
    start = matches[0]
    stop = start + 1
    while stop < len(lines) and lines[stop].startswith('          '):
        stop += 1
    result = '\n'.join(line[6:] for line in lines[start:stop]) + '\n'
    assert len(result.splitlines()) == 4
    return result


def fixture(values):
    header, _ = render().split('\nprogram[', 1)
    bindings = ('\nparams ' + ', '.join(values) + '\nwitness '
                + ', '.join(f'{k}={v}' for k, v in values.items()) + '\n')
    assert '\nparams ' not in header and '\nwitness ' not in header
    header = header.replace('\ngadget surfaceRound[', bindings + '\ngadget surfaceRound[', 1)
    count = ((values['bits'] + values['gSep'] - 1) // values['gSep']
             * (values['pieceLen'] * 2 + 1))
    data = values['dataBlocks'] * 729
    frame = (values['rv_pabase'] + values['i'] * (values['dataBlocks'] * 19656 + 19711)
             + values['rv_maint_patch'] * 19656 + 19711)
    records = (values['rv_synbase'] + count * 19710 + (count - 1) * 19710
               + values['i'] * ((count - 1) * 19710 + values['dataBlocks'] * 19656 + 19711)
               + values['i'] * 19710 + values['rv_maint_patch'] * 19656 + 39420)
    assert frame >= 55 and records >= 54
    # Rewrite the control program's budget, leaving gadget contracts unchanged.
    old = ('qubits_min: 1458 total, qubits: 2142 total, '
           'runtime_min: 9477000 ns, runtime: 19493040 ns')
    new = (f'qubits_min: {data} total, qubits: {data+684} total, '
           'runtime_min: 9477000 ns, runtime: 19493040 ns')
    assert header.count(old) == 1
    header = header.replace(old, new)
    body = f'\nprogram[data: {data}, ancilla: {frame+19656}, c: 0, syndrome: {records+19656}]:\n'
    for index in range(0, 55, 8):
        width = min(8, 55-index)
        body += (f'  @{400*(index//8)} ns request_ancilla count={width} '
                 f'ancilla[{index}:{index+width-1}]\n')
    body += ('  for 0 <= old < 54 every 0 ns:\n'
             '    @2800 ns measure basis=Z ancilla[old] -> syndrome[old]\n')
    body += actual_loop()
    body += ('  @19481040 ns syndrome[0:53] -> decode_syndrome rounds=27\n'
             '  @19493040 ns release_ancilla count=55 ancilla[0:54]\n')
    return header + body


def check():
    report = {'scope': 'verbatim parsed maintenance loop in distinct scalar caller frames',
              'loop_sha256': hashlib.sha256(actual_loop().encode()).hexdigest(), 'positive': {}}
    cases = [dict(bits=1, gSep=1, pieceLen=1, dataBlocks=2, i=0,
                  rv_maint_patch=1, rv_pabase=0, rv_synbase=0),
             dict(bits=5, gSep=2, pieceLen=2, dataBlocks=4, i=3,
                  rv_maint_patch=2, rv_pabase=77, rv_synbase=301)]
    with tempfile.TemporaryDirectory(prefix='ge2021-maintenance-source-') as directory:
        for index, values in enumerate(cases):
            path = Path(directory) / f'caller{index}.sysprog'
            path.write_text(fixture(values), encoding='utf-8')
            result = execute(parse_source(path), max_ops=200000)
            assert (result['operations'], result['peak_qubits'], result['final_time_ns']) == (
                164340, values['dataBlocks']*729+684, 19493040)
            report['positive'][f'caller{index}'] = {
                'bindings': values, **{key: result[key] for key in
                    ('operations', 'peak_qubits', 'final_time_ns', 'reserved_until_ns')}}
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
