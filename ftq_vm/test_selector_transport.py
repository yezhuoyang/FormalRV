"""Audit real R2 selector text against its exported half-open QEC source bands."""
from pathlib import Path
import unittest

from ftq_vm.sysprog import VMError, parse_source, sites
from ftq_vm.test_guarded_instrument import ideal_control
from ftq_vm.test_channel_schedule import complex_input, max_error
from ftq_vm.test_maintenance_quantum import norm2, primitive
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/SelectorTransport'


def audit_selectors():
    source = parse_source(ROOT / 'actual.sysprog')
    qec_text = read_program(ROOT / 'actual.qec').replace('\r\n', '\n')
    assert '  when c[0,n), c[base,base + count):' in qec_text
    assert '    frame X[LogicData[0][0]]' in qec_text
    initial = complex_input(2)  # One data wire and one entangled reference.
    flipped = primitive(initial, 'X', [0])
    cases, largest_error = 0, 0
    for base in range(5):
        for count in range(5):
            for n in range(5):
                source.witness = dict(base=base, count=count, n=n)
                patterns = [lambda i: False, lambda i: True, lambda i: i % 2 == 0]
                patterns += [lambda i, selected=j: i == selected for j in range(9)]
                for pattern in patterns:
                    records = {('c', i): pattern(i) for i in range(9)}
                    # Independent source semantics uses its half-open endpoints, not
                    # target AST bands or the compiler's endpoint helper.
                    selected = (sum(records['c', i] for i in range(n)) % 2 == 1
                                and sum(records['c', i] for i in range(base, base+count)) % 2 == 1)
                    branches = ideal_control(source, initial, records)
                    assert len(branches) == 1
                    branch = branches[0]
                    error = max_error(branch.quantum, flipped if selected else initial)
                    assert error < 1e-12
                    assert branch.records == records
                    assert len(branch.events) == int(selected)
                    assert abs(norm2(branch.quantum)-1) < 1e-12
                    largest_error = max(error, largest_error)
                    cases += 1
    return dict(cases=cases, max_amplitude_error=largest_error)


class SelectorTransportTests(unittest.TestCase):
    def test_actual_compiled_guard_matches_source(self):
        self.assertEqual(audit_selectors(), dict(cases=1500, max_amplitude_error=0))

    def test_old_encoding_changes_an_actual_quantum_execution(self):
        source = parse_source(ROOT / 'actual.sysprog')
        source.witness = dict(base=0, count=1, n=0)
        initial = complex_input(2)
        records = {('c', 0): True}
        correct = ideal_control(source, initial, records)
        self.assertIn('c[1 - n:n - 1]', source.body[0].text)
        source.body[0].text = source.body[0].text.replace('c[1 - n:n - 1]', 'c[0:n - 1]')
        wrong = ideal_control(source, initial, records)
        self.assertEqual(len(correct[0].events), 0)
        self.assertEqual(len(wrong[0].events), 1)
        self.assertGreater(max_error(correct[0].quantum, wrong[0].quantum), 0.01)

    def test_empty_selector_permission_does_not_relax_ordinary_operands(self):
        with self.assertRaises(VMError) as caught:
            sites('c[1:0]', {}, 1, records=True)
        self.assertEqual(caught.exception.info['code'], 'EMPTY_RANGE')
        self.assertEqual(sites('c[1:0]', {}, 1, records=True, allow_empty=True), ())
        self.assertEqual(sites('c[0:1]', {}, 1, records=True, allow_empty=True),
                         (('c', 0), ('c', 1)))


if __name__ == '__main__':
    unittest.main()
