"""Hand-calculated queue counterexample and machine-sensitive retiming acceptance."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.decode_response import compare, responses
from ftq_vm.sysprog import VMError, execute, expand, parse_source, _check_lower_claims_on_trace
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/DecodeResponse'


def load(name):
    return parse_source(DEST / f'{name}.sysprog')


class DecodeResponseTests(unittest.TestCase):
    def test_checked_machine_sensitive_schedules(self):
        for name, finish in [('queued', 5000), ('parallel', 3000)]:
            with self.subTest(machine=name):
                result = compare(load(f'{name}_source'), load(f'{name}_checked'))
                self.assertEqual(result['scheduled_time_ns'], finish)
                self.assertEqual(result['maximum_response_ns'], 2000)
                self.assertEqual(result['peak_qubits'], 2)
                self.assertEqual(result['dependencies'], 2)

    def test_resource_valid_schedule_can_break_response_contract(self):
        unsafe = load('queued_unsafe')
        self.assertEqual(execute(unsafe)['final_time_ns'], 5000)
        ages = [age for age, _ in responses(expand(unsafe)[0]).values()]
        self.assertEqual(sorted(ages), [2000, 4000])
        with self.assertRaises(VMError) as caught:
            compare(load('queued_source'), unsafe)
        self.assertEqual(caught.exception.info['code'], 'RESPONSE_BOUND')

    def test_comparison_cannot_silently_change_the_machine(self):
        with self.assertRaises(VMError) as caught:
            compare(load('queued_source'), load('parallel_checked'))
        self.assertEqual(caught.exception.info['code'], 'RESPONSE_INPUTS')

    def test_used_machine_axes_and_latencies(self):
        text = read_program(DEST / 'parallel_checked.sysprog').replace('\r\n', '\n')
        changes = [('decoders: 2 total', 'decoders: 1 total'),
                   ('classical_data_bandwidth: 4 bits/us',
                    'classical_data_bandwidth: 1 bits/us'),
                   ('qubits: 2 total', 'qubits: 1 total')]
        for old, new in changes:
            with self.subTest(capacity=old), tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / 'invalid.sysprog'
                path.write_text(text.replace(old, new, 1), encoding='utf-8')
                with self.assertRaises(VMError):
                    execute(parse_source(path))
        for parameter, header, old in [('measure_ns', 'measure', 1000),
                                       ('decoder_latency_ns', 'decode_syndrome', 2000)]:
            with self.subTest(latency=parameter), tempfile.TemporaryDirectory() as folder:
                changed = text.replace(f'{parameter}: {old} ns', f'{parameter}: {old+1} ns')
                changed = changed.replace(f'{header}={old}', f'{header}={old+1}')
                if header == 'decode_syndrome':
                    changed = changed.replace('react=2000', 'react=2001')
                path = Path(folder) / 'invalid.sysprog'
                path.write_text(changed, encoding='utf-8')
                with self.assertRaises(VMError):
                    execute(parse_source(path))

    def test_each_decoder_occurrence_has_an_obligation(self):
        ops = expand(load('queued_source'))[0]
        # A second use of the same record must not overwrite the first obligation.
        repeated = ops + [ops[1]]
        self.assertEqual(len(responses(repeated)), 3)

    def test_missing_producer_and_reversed_time_are_rejected(self):
        from dataclasses import replace
        ops = expand(load('queued_source'))[0]
        for invalid in [[ops[1]], [ops[0], replace(ops[1], start=999)]]:
            with self.assertRaises(VMError):
                responses(invalid)

    def test_causal_service_floor_does_not_read_scheduled_starts(self):
        from dataclasses import replace
        source = load('queued_source')
        ops = expand(source)[0]
        spec = dict(qubits_min=2, qubits=2, runtime_min=5000, runtime=5000)
        for shift in [0, 10**12]:
            result = _check_lower_claims_on_trace(
                source, [replace(op, start=shift) for op in ops], 2, spec, 'test')
            self.assertEqual(result['time_ns'], 5000)
            self.assertEqual(result['service_release_ns']['decoders'], 1000)
        with self.assertRaises(VMError):
            _check_lower_claims_on_trace(source, ops, 2,
                                        dict(spec, runtime_min=5001, runtime=6000), 'test')

    def test_release_floor_includes_every_charged_job(self):
        from dataclasses import replace
        source = load('queued_source')
        ops = expand(source)[0]
        extra = replace(ops[1], reads=(), start=0)
        spec = dict(qubits_min=2, qubits=2, runtime_min=6000, runtime=6000)
        result = _check_lower_claims_on_trace(source, ops + [extra], 2, spec, 'test')
        self.assertEqual(result['service_release_ns']['decoders'], 0)
        self.assertEqual(result['time_ns'], 6000)

    def test_release_floor_uses_minimum_and_empty_work_costs_zero(self):
        from dataclasses import replace
        source = load('queued_source')
        ops = expand(source)[0]
        ops[0] = replace(ops[0], duration=500)
        ops[2] = replace(ops[2], duration=1500)
        spec = dict(qubits_min=2, qubits=2, runtime_min=4500, runtime=4500)
        result = _check_lower_claims_on_trace(source, ops, 2, spec, 'test')
        self.assertEqual(result['released_service_time_ns']['decoders'], 4500)
        empty = _check_lower_claims_on_trace(source, [], 2, dict(spec, runtime_min=0), 'test')
        self.assertEqual(empty['time_ns'], 0)


if __name__ == '__main__':
    unittest.main()
