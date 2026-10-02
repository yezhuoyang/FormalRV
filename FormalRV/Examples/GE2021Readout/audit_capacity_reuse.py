"""Audit proved refined contracts as opaque calls at varied machine capacities.

The source instructions are copied from the existing handoff fixture. Only resource clauses,
the enclosing call boundary and the machine capacities change. Cleanup remains control-only.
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
from FormalRV.Examples.GE2021Readout.audit_active_handoff import fixture


def source(rounds=27, extra=1458, wider=False):
    text = fixture(rounds, extra)
    # These smaller contracts are already proved in LeafServices/LeafReuse; the paper
    # snapshot still contains its original more generous authored service reservations.
    text, count = re.subn(r'(spec surfaceRound:\n)  resource \{[^\n]+\}',
        r'\1  resource { qubits: 1358 total, runtime: 353800 ns, '
        'gates: 12 total, factories: 0 total, decoders: 0 total, '
        'classical_data_bandwidth: 12 bits/us, qubit_routing_bandwidth: 12 qubits/us, '
        'ancilla_bandwidth: 18 qubits/us, pending_syndrome_bits: 728 total }', text)
    assert count == 1
    boundary = 267840 + 353800*rounds
    head, program = text.split('\nprogram[', 1)
    declaration, body = program.split('\n', 1)
    marker = f'  @{boundary} ns syndrome[0:'
    body, cleanup = body.split(marker, 1)
    profile = ('\nspec activePrefix:\n'
        f'  resource {{ qubits_min: 729 total, qubits: 1413 total, '
        f'runtime_min: 1 ns, runtime: {boundary} ns, '
        'gates: 12 total, factories: 0 total, decoders: 0 total, '
        'classical_data_bandwidth: 12 bits/us, qubit_routing_bandwidth: 12 qubits/us, '
        f'ancilla_bandwidth: 20 qubits/us, pending_syndrome_bits: {728*rounds} total, '
        'returned_ancilla_qubits: 55 total }\n')
    wrapper = f'\ngadget activePrefix[{declaration[:-1]}() spans {boundary} ns:\n' + body
    text = head + profile + wrapper + '\nprogram[' + declaration + '\n'
    text += '  @0 ns call activePrefix()\n' + marker + cleanup
    capacities = dict(qubits=5000 if wider else 1413+extra,
                      factories=40 if wider else 0, max_parallel_gates=192 if wider else 12,
                      decoders=24 if wider else 1,
                      classical_data_bandwidth=384 if wider else 192,
                      qubit_routing_bandwidth=24 if wider else 12,
                      ancilla_bandwidth=40 if wider else 20)
    line = next(line for line in text.splitlines() if line.startswith('machine {'))
    updated = line
    for key, value in capacities.items():
        updated, count = re.subn(r'\b' + key + r': \d+ ', f'{key}: {value} ', updated)
        assert count == 1, key
    routing = capacities['qubit_routing_bandwidth']
    lower = (972000 + 4212000*rounds + routing - 1) // routing
    text = re.sub(r'\bruntime_min: \d+ ns', f'runtime_min: {lower} ns', text)
    return text.replace(line, updated).replace('factories=28', f"factories={capacities['factories']}")


def check():
    report = dict(scope='refined proved profiles; opaque actual prefix; control-only cleanup',
                  fixed_primitive_latencies=True,
                  cleanup_extra_capacity='one decoder and 192 bits/us',
                  positive={}, rejected={})
    with tempfile.TemporaryDirectory(prefix='ge2021-capacity-reuse-') as directory:
        def run(label, text):
            path = Path(directory) / (label + '.sysprog')
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=200000)

        for label, rounds, extra, wider in [
                ('tight_small', 1, 0, False), ('wider_small', 1, 0, True),
                ('tight_actual_27', 27, 1458, False)]:
            result = run(label, source(rounds, extra, wider))
            expected = (1413+extra, 267840+353800*rounds+(728000*rounds+191)//192+24000)
            assert (result['peak_qubits'], result['final_time_ns']) == expected
            assert result['reserved_peak_qubits'] == 1413+extra
            report['positive'][label] = {key: result[key] for key in
                ('operations', 'peak_qubits', 'reserved_peak_qubits', 'final_time_ns',
                 'service_peaks', 'reserved_service_peaks')}

        base = source(1, 0)
        variants = {
            'parent_gate_contract': (re.sub(r'(spec activePrefix:\n[^\n]*?gates:) 12 ',
                                            r'\1 11 ', base),
                                    'GADGET_SERVICE_BUDGET'),
            'parent_ancilla_contract': (base.replace('ancilla_bandwidth: 20 qubits/us, '
                'pending_syndrome_bits:', 'ancilla_bandwidth: 19 qubits/us, pending_syndrome_bits:'),
                                       'GADGET_SERVICE_BUDGET'),
            'forgotten_ancilla_return': (base.replace('returned_ancilla_qubits: 55 total',
                                                     'returned_ancilla_qubits: 0 total'),
                                          'GADGET_RETURN'),
            'forgotten_syndrome_return': (base.replace('pending_syndrome_bits: 728 total',
                                                      'pending_syndrome_bits: 727 total'),
                                           'GADGET_RETURN'),
            'stale_lower_bound_after_capacity_change': (
                source(1, 0, True).replace('runtime_min: 216000 ns', 'runtime_min: 432000 ns'),
                'LOWER_BOUND_UNSUPPORTED'),
        }
        for label, (text, code) in variants.items():
            assert text != base, label
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == code, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError(f'invalid resource contract accepted: {label}')
    return report


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
