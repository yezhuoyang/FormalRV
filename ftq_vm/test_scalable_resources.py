from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import tempfile
import subprocess
import unittest

from ftq_vm.sysprog import parse_source, execute, _expand, VMError
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1]
COMPONENTS = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components'
FAST = COMPONENTS / 'Gidney2025Surface25Fast/one.sysprog'


def streams(source):
    operations, _ = _expand(source, 1000000)
    footprints = defaultdict(list)
    signatures = []
    for op in operations:
        signature = (op.kind, op.duration, tuple(op.qubits), tuple(op.work),
                     tuple(op.reads), tuple(op.writes), str(op.arg), op.adaptive)
        signatures.append(signature)
        for key in set(op.qubits) | set(op.work):
            footprints['quantum', key].append(signature)
        for key in set(op.reads) | set(op.writes):
            footprints['record', key].append(signature)
    return Counter(signatures), dict(footprints)


class ScalableResourcesTests(unittest.TestCase):
    def test_wide_ledger_retains_untouched_data(self):
        source = parse_source(ROOT / 'FormalRV/Examples/ScalableResourceBounds/wide_ledger.sysprog')
        result = execute(source)
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (411, 65))
        self.assertEqual(result['lower_bound_evidence']['service_time_ns']['max_parallel_gates'], 411)

    def test_wide_ledger_needs_capacity_for_untouched_data(self):
        source = parse_source(ROOT / 'FormalRV/Examples/ScalableResourceBounds/wide_ledger.sysprog')
        source.machine['qubits'] = 64
        with self.assertRaises(VMError) as caught:
            execute(source)
        self.assertEqual(caught.exception.info['code'], 'QUBIT_CAPACITY')

    def test_wide_ledger_time_floor_depends_on_gate_slots(self):
        source = parse_source(ROOT / 'FormalRV/Examples/ScalableResourceBounds/wide_ledger.sysprog')
        source.machine['max_parallel_gates'] = 2
        with self.assertRaises(VMError) as caught:
            execute(source)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_call_encapsulation_rejects_even_disjoint_internal_gate_times(self):
        source = read_program(ROOT / 'FormalRV/Examples/GadgetServices/disjoint.sysprog').replace('\r\n', '\n')
        self.assertIn('@500 ns  call pulse(1)', source)
        source = source.replace('@500 ns  call pulse(1)', '@500 ns  call pulse(0)')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'shared.sysprog'
            path.write_text(source)
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], 'CALL_OWNERSHIP')

    def run_loop_chunks(self, replacements=()):
        source = read_program(ROOT / 'FormalRV/Examples/ScalableResourceBounds/loop_chunks.sysprog').replace('\r\n', '\n')
        for before, after in replacements:
            self.assertIn(before, source)
            source = source.replace(before, after)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'loop.sysprog'
            path.write_text(source)
            return execute(parse_source(path))

    def test_loop_chunks_exact_time_and_gate_work_floor(self):
        result = self.run_loop_chunks()
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (8768, 1))
        self.assertEqual(result['lower_bound_evidence']['service_time_ns']['max_parallel_gates'], 8768)

    def test_longer_gate_exceeds_the_local_call_span(self):
        with self.assertRaises(VMError) as caught:
            self.run_loop_chunks((('gate1q_ns: 137 ns', 'gate1q_ns: 138 ns'),))
        self.assertEqual(caught.exception.info['code'], 'CALL_SPAN')

    def test_shorter_gate_does_not_support_the_old_work_floor(self):
        with self.assertRaises(VMError) as caught:
            self.run_loop_chunks((('gate1q_ns: 137 ns', 'gate1q_ns: 136 ns'),))
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_shorter_gate_with_rescheduled_calls_has_new_exact_bounds(self):
        result = self.run_loop_chunks((('gate1q_ns: 137 ns', 'gate1q_ns: 136 ns'),
                                      ('spans 137 ns', 'spans 136 ns'),
                                      ('every 137 ns', 'every 136 ns'), ('8768 ns', '8704 ns')))
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (8704, 1))
        self.assertEqual(result['lower_bound_evidence']['service_time_ns']['max_parallel_gates'], 8704)

    def test_small_parallel_routing_bundle_regression(self):
        from ftq_vm.test_qec_text_cli import EXE
        if not EXE.exists():
            self.skipTest('build qec_sys.exe first')
        base = ROOT / 'FormalRV/Examples/ScalableResourceBounds/parallel'
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / 'parallel.sysprog'
            command = subprocess.run([str(EXE), str(base.with_suffix('.qec')), '--machine',
                                      str(base.with_suffix('.machine')), '--system-spec',
                                      str(base.with_suffix('.sysspec')), '-o', str(target)],
                                     capture_output=True, text=True, timeout=90)
            self.assertEqual(command.returncode, 0, command.stderr)
            source = parse_source(target)
            result = execute(source)
            self.assertEqual((result['final_time_ns'], result['peak_qubits']), (16725, 17))
            baseline = parse_source(ROOT / 'FormalRV/Examples/ScalableResourceBounds/causal.sysprog')
            self.assertEqual(baseline.machine, source.machine)
            self.assertEqual(baseline.specs, source.specs)
            self.assertEqual(streams(baseline), streams(source))

    def test_overlapping_route_invalidates_the_entire_old_bundle(self):
        text = read_program(ROOT / 'FormalRV/Examples/ScalableResourceBounds/parallel.sysprog').replace('\r\n', '\n')
        gate = '  @1325 ns  CNOT  ancilla[abase], data[dbase + 2]'
        route = '  @1375 ns  route  ancilla[abase + 1], data[dbase:dbase + 1], data[dbase + 3:dbase + 4]'
        self.assertIn(gate + '\n' + route, text)
        text = text.replace(gate + '\n' + route, route.replace('@1375', '@1325') + '\n' + gate, 1)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'invalid.sysprog'
            path.write_text(text)
            with self.assertRaises(VMError) as caught:
                execute(parse_source(path))
        self.assertEqual(caught.exception.info['code'], 'ROUTE_REQUIRED')

    def test_parallel_component_is_admitted_and_faster(self):
        result = execute(parse_source(FAST))
        self.assertEqual((result['final_time_ns'], result['peak_qubits']), (212175, 1133))
        self.assertEqual(result['lower_bound_evidence']['service_time_ns']['qubit_routing_bandwidth'], 189000)

    def test_scheduling_preserves_all_operations_and_identity_orders(self):
        baseline = parse_source(COMPONENTS / 'Gidney2025Surface25/one.sysprog')
        self.assertEqual(streams(baseline), streams(parse_source(FAST)))

    def test_runtime_below_measured_finish_is_not_automatically_a_lower_bound(self):
        source = parse_source(ROOT / 'FormalRV/Examples/ScalableResourceBounds/causal.sysprog')
        source.specs['program']['runtime_min'] = 20000  # actual finish is 25700
        with self.assertRaises(VMError) as caught:
            execute(source)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_more_routing_capacity_invalidates_the_old_work_floor(self):
        source = parse_source(FAST)
        source.specs['program']['runtime_min'] = 189000
        source.machine['qubit_routing_bandwidth'] = 32
        with self.assertRaises(VMError) as caught:
            execute(source)
        self.assertEqual(caught.exception.info['code'], 'LOWER_BOUND_UNSUPPORTED')

    def test_missing_lower_half_is_rejected(self):
        source = parse_source(FAST)
        del source.specs['program']['qubits_min']
        with self.assertRaises(VMError) as caught:
            execute(source)
        self.assertEqual(caught.exception.info['code'], 'LOWER_SPEC')


if __name__ == '__main__':
    unittest.main()
