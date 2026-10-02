"""Independent checks of retirement, factory history, and physical-slot reuse."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import VMError, execute, expand, parse_source
from ftq_vm.test_split_binding import CASES, EXAMPLES
from ftq_vm.test_batch_machine_variants import CASES as BATCH_CASES, ROOT as BATCH_ROOT
from scripts.program_sources import read_program

SYSTEM_AUDIT = EXAMPLES.parent / 'SystemAudit'


def audit_retirement(source):
    result = execute(source)
    retired = set()
    opened = set()
    releases = []
    for op in sorted(expand(source)[0], key=lambda item: (item.start, item.uid)):
        touched = set(op.qubits) | set(op.work)
        assert not retired.intersection(touched), (op.uid, retired.intersection(touched))
        if op.kind == 'request_ancilla':
            opened.update(op.qubits)
        opened.update(op.work)
        if op.kind == 'release_ancilla':
            assert set(op.qubits) <= opened, (op.uid, 'release has no private allocation origin')
            retired.update(op.qubits)
            releases.append(dict(uid=op.uid, time_ns=op.start, keys=list(op.qubits)))
    return dict(resources=result, retired_names=len(retired), released=releases)


class RetirementTests(unittest.TestCase):
    def test_nested_retirement_across_machine_and_caller_scopes(self):
        for name, reset, gate, bandwidth in BATCH_CASES:
            original = read_program(BATCH_ROOT / f'quantified_nested_{name}.sysprog').replace('\r\n', '\n')
            for left, right, epoch in [(0, 0, 0), (0, 2, 37), (3, 2, 101), (257, 11, 19)]:
                with self.subTest(machine=name, counts=(left, right), epoch=epoch):
                    with tempfile.TemporaryDirectory() as directory:
                        path = Path(directory) / 'nested.sysprog'
                        text = original.replace('witness n=3, m=2, epoch=0',
                                                f'witness n={left}, m={right}, epoch={epoch}')
                        path.write_text(text, encoding='utf-8')
                        result = audit_retirement(parse_source(path))
                    count = left + right
                    self.assertEqual(result['retired_names'], count)
                    self.assertEqual(result['resources']['peak_qubits'], 2 if count else 1)
                    self.assertEqual(result['resources']['final_time_ns'],
                                     epoch + count * max(reset, gate))
                    self.assertEqual(result['resources']['service_peaks']['ancilla_bandwidth'],
                                     (1000 + reset - 1) // reset if count else 0)
                    self.assertLessEqual(result['resources']['service_peaks']['ancilla_bandwidth'],
                                         bandwidth)

    def test_actual_release_suffixes(self):
        cases = [(EXAMPLES / f'{name}.sysprog', 5, runtime, 4)
                 for name, runtime in CASES.items()]
        cases += [(SYSTEM_AUDIT / 'reuse.sysprog', 4, 2000, 8),
                  (SYSTEM_AUDIT / 'factory.sysprog', 4, 6000, 3)]
        for path, peak, runtime, names in cases:
            with self.subTest(program=path.stem):
                audit = audit_retirement(parse_source(path))
                self.assertEqual((audit['resources']['peak_qubits'],
                                  audit['resources']['final_time_ns']), (peak, runtime))
                self.assertEqual(audit['retired_names'], names)

    def test_factory_workspace_history_survives_release(self):
        original = read_program(SYSTEM_AUDIT / 'factory.sysprog').replace('\r\n', '\n')
        original = original.replace('runtime: 6000 ns', 'runtime: 7100 ns')
        original = original.replace('program[data: 1, ancilla: 3', 'program[data: 1, ancilla: 4')
        with tempfile.TemporaryDirectory() as directory:
            for index in (1, 3):
                with self.subTest(new_name=index):
                    text = original + (
                        f'  @6000 ns  request_ancilla  count=1  ancilla[{index}]\n'
                        f'  @7000 ns  H  ancilla[{index}]\n'
                        f'  @7100 ns  release_ancilla  count=1  ancilla[{index}]\n')
                    path = Path(directory) / 'workspace.sysprog'
                    path.write_text(text, encoding='utf-8')
                    source = parse_source(path)
                    if index == 1:
                        with self.assertRaises(VMError) as caught:
                            execute(source)
                        self.assertEqual(caught.exception.info['code'], 'SSA_REALLOCATION')
                    else:
                        audit = audit_retirement(source)
                        self.assertEqual(audit['resources']['peak_qubits'], 4)
                        self.assertEqual(audit['resources']['final_time_ns'], 7100)
                        self.assertEqual(audit['retired_names'], 4)

    def test_readiness_still_applies_to_reused_physical_capacity(self):
        original = read_program(SYSTEM_AUDIT / 'reuse.sysprog').replace('\r\n', '\n')
        for suffix, expected in [
            ('  @1999 ns  H  ancilla[4]\n', 'QUBIT_BUSY'),
            ('  @2000 ns  H  ancilla[0]\n', 'USE_BEFORE_ALLOCATION')]:
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'invalid.sysprog'
                final_release = '  @2000 ns  release_ancilla  count=4  ancilla[4:7]\n'
                self.assertIn(final_release, original)
                path.write_text(original.replace(final_release, suffix + final_release), encoding='utf-8')
                with self.assertRaises(VMError) as caught:
                    execute(parse_source(path))
                self.assertEqual(caught.exception.info['code'], expected)


if __name__ == '__main__':
    unittest.main()
