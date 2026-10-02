"""Nested exported calls retain local resource contracts and fresh loop identities."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/PublicCalls'


class PublicCallTests(unittest.TestCase):
    def test_nested_calls_and_local_memory(self):
        for name, runtime, peak, starts in [
            ('parallel', 4000, 4, [0, 0]),
            ('decoder_limited', 8000, 2, [0, 4000]),
            ('slow_decoder', 5000, 4, [0, 0]),
        ]:
            with self.subTest(name=name):
                source = parse_source(ROOT / f'{name}.sysprog')
                result = execute(source)
                self.assertEqual(result['final_time_ns'], runtime)
                self.assertEqual(result['peak_qubits'], peak)
                self.assertEqual(result['reserved_peak_qubits'], peak)
                self.assertEqual(result['operations'], 28)
                wrappers = [c for c in result['calls'] if c['name'] == 'wrapper']
                self.assertEqual(sorted(c['start_ns'] for c in wrappers), starts)
                self.assertEqual(len(result['calls']), 6)
                self.assertTrue(all(c['reserved_peak_qubits'] == 2 for c in result['calls']))
                self.assertTrue(all(c['returned_ancilla_qubits'] == 0 for c in result['calls']))
                ops, _ = expand(source)
                expected = [('ancilla', i) for i in [0, 1, 2, 3, 10, 11, 12, 13]]
                for kind in ['request_ancilla', 'release_ancilla']:
                    self.assertEqual(sorted(q for o in ops if o.kind == kind for q in o.qubits),
                                     expected)

    def refused(self, before, after, expected):
        text = read_program(ROOT / 'parallel.sysprog').replace('\r\n', '\n')
        self.assertIn(before, text)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'mutation.sysprog'
            path.write_text(text.replace(before, after, 1), encoding='utf-8')
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertIn(caught.exception.info['code'], expected)

    def test_nested_frame_and_signature_mutations(self):
        self.refused('probe(rv_synbase + i*2, 99, rv_pabase + i*2)',
                     'probe(i*2, 99, rv_pabase + i*2)', ['SSA_RECORD', 'DEPENDENCY_ORDER'])
        self.refused('probe(rv_synbase + i*2, 99, rv_pabase + i*2)',
                     'probe(rv_synbase + i*2, 99, i*2)', ['DEPENDENCY_ORDER', 'SSA_ALLOCATION'])
        self.refused('probe(rv_synbase + i*2, 99, rv_pabase + i*2)',
                     'probe(rv_synbase + i*2, rv_pabase + i*2)', ['ARITY'])

    def test_released_names_remain_in_ssa_history(self):
        self.refused('rv_pabase + i*2)', 'rv_pabase)', ['SSA_REALLOCATION'])

    def test_wrapper_reserves_all_used_services(self):
        for before, after in [
            ('decoders: 2 total', 'decoders: 1 total'),
            ('classical_data_bandwidth: 40 bits/us', 'classical_data_bandwidth: 39 bits/us'),
            ('qubit_routing_bandwidth: 8 qubits/us', 'qubit_routing_bandwidth: 7 qubits/us'),
            ('ancilla_bandwidth: 4 qubits/us', 'ancilla_bandwidth: 3 qubits/us'),
        ]:
            with self.subTest(parameter=before):
                self.refused(before, after, ['SERVICE_CAPACITY'])

    def test_wrapper_profile_is_charged_even_above_child_demand(self):
        prefix = ('spec wrapper:\n  resource { qubits: 2 total, runtime: 4000 ns, gates: 1 total, '
                  'factories: 0 total, decoders: 1 total, classical_data_bandwidth: ')
        self.refused(prefix + '20 bits/us', prefix + '21 bits/us', ['CALL_SERVICE_CAPACITY'])


if __name__ == '__main__':
    unittest.main()
