"""Independent controls for the machine assumptions used by paper components."""
from copy import deepcopy
import unittest

from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.vm_audits.audit_paper_surface_components import COMPONENTS, audit


class PaperSurfaceComponentsTests(unittest.TestCase):
    def test_six_directly_compiled_components_match_hand_counts(self):
        report = audit()
        self.assertEqual([(r['peak_qubits'], r['final_time_ns']) for r in report['results']],
                         [(626, 1261000), (626, 2512000), (730, 2144000), (730, 4276000),
                          (50, 96400000), (50, 191800000)])
        self.assertEqual(report['full_paper_certificates'], 0)

    def test_each_used_capacity_is_binding_when_reduced(self):
        source = parse_source(COMPONENTS / 'Gidney2025Surface25/one.sysprog')
        for field, value in [('qubits', 625), ('max_parallel_gates', 0), ('decoders', 0),
                             ('classical_data_bandwidth', 62), ('qubit_routing_bandwidth', 4),
                             ('ancilla_bandwidth', 3)]:
            with self.subTest(field=field):
                changed = deepcopy(source)
                changed.machine[field] = value
                with self.assertRaises(VMError) as caught:
                    execute(changed)
                self.assertEqual(caught.exception.info['code'],
                                 'QUBIT_CAPACITY' if field == 'qubits' else 'SERVICE_CAPACITY')

    def test_longer_primitive_latencies_invalidate_the_existing_schedule(self):
        source = parse_source(COMPONENTS / 'Gidney2025Surface25/one.sysprog')
        for field in ['gate1q_ns', 'gate2q_ns', 'measure_ns', 'reset_ns',
                      'route_latency_ns', 'decoder_latency_ns']:
            with self.subTest(field=field):
                changed = deepcopy(source)
                changed.machine[field] += 1
                with self.assertRaises(VMError):
                    execute(changed)


if __name__ == '__main__':
    unittest.main()
