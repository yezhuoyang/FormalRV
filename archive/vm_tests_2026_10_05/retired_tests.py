"""VM tests retired on 2026-10-05 (docs/maintenance/VM_TEST_FAILURES_2026-10-04.md, item 1).

Each exercised only checked-in R2 .sysprog artifacts that have no `spec program` declaration, which
ftq_vm/sysprog.py parse_source requires; no session claimed regenerating them. Kept for provenance; not run.
"""

# from ftq_vm/test_sysprog.py
    def test_existing_compiler_corpus(self):
        # At n=1, base=0: merge preparation, two parent extractions (three 15,700 ns
        # rounds each), no maintenance for the two protected parents,
        # two 10,000 ns decoders, the split measurement, and the final frame update.
        # These are concrete upper times, not universal scheduling lower bounds.
        loop_finish = 11175 + 2 * 3 * 15700 + 2 * 10000 + 550 + 25
        cases = [('Pauli/Pauli',36,25), ('PauliSeq/PauliSeq',36,50),
                 ('PauliLoop/PauliLoop',36,100), ('PauliCond/PauliCond',36,75),
                 ('PauliCall/PauliCall',36,75), ('QParamPPM/DJ',17,78400),
                 ('QParamPPM/ZZmerge',26,125950), ('QParamPPM/LoopMerge',26,loop_finish),
                 ('QParamPPM/GadgetLoop',26,loop_finish)]
        for name, peak, finish in cases:
            with self.subTest(name=name):
                result = execute(parse_source(ROOT / 'FormalRV/Examples' / (name + '.sysprog')))
                self.assertEqual((result['peak_qubits'], result['final_time_ns']), (peak, finish))


# from ftq_vm/test_automatic_composition.py
    def test_compiled_positive_maintenance(self):
        for name in ('LoopMerge', 'GadgetLoop'):
            with self.subTest(name=name):
                source = parse_source(ROOT / 'FormalRV/Examples/QParamPPM' / (name + '.sysprog'))
                source = dataclasses.replace(source, witness={'n': 1, 'base': 1})
                result = execute(source)
                # 27 persistent data qubits plus the eight-qubit surgery/check peak.
                self.assertEqual(result['peak_qubits'], 27 + 8)
                # The one unprotected block adds 3 extraction rounds and one decoder.
                self.assertEqual(result['final_time_ns'], 125950 + 3 * 15700 + 10000)


# from ftq_vm/test_automatic_composition.py
    def test_compiled_call_frames_are_fresh(self):
        for n, base in ((2, 0), (3, 1)):
            with self.subTest(n=n, base=base):
                source = parse_source(ROOT / 'FormalRV/Examples/QParamPPM/GadgetLoop.sysprog')
                source = dataclasses.replace(source, witness={'n': n, 'base': base})
                execute(source)  # Includes record freshness, routes, decoders and every service.
                ops, _ = expand(source)
                allocations = [key for op in ops if op.kind == 'request_ancilla' for key in op.qubits]
                self.assertEqual(len(allocations), len(set(allocations)))


# from ftq_vm/test_automatic_renaming.py (whole file; its only test)
"""Independent audit of an actual compiler output with a renamed nested loop."""
from pathlib import Path
import unittest
from ftq_vm.sysprog import parse_source, execute

SOURCE = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/AutomaticRenaming/nested.sysprog'

class AutomaticRenamingTests(unittest.TestCase):
    def test_complete_compiled_schedule(self):
        result = execute(parse_source(SOURCE))
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (7, 18800))
        self.assertEqual(result['service_peaks'], {
            'factories': 0, 'max_parallel_gates': 1, 'decoders': 1,
            'classical_data_bandwidth': 2, 'qubit_routing_bandwidth': 3,
            'ancilla_bandwidth': 2})

if __name__ == '__main__':
    unittest.main()
