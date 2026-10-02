"""A cached execution must be invalidated when source or interpreter inputs change."""
from copy import deepcopy
import unittest

from audit import checked_vm_evidence


class VMCacheTests(unittest.TestCase):
    def setUp(self):
        self.inputs = {'ftq_vm/sysprog.py': 'interpreter-v1',
                       'ftq_vm/public_interface.py': 'interfaces-v1'}
        self.evidence = dict(format='FormalRV.vm-execution.v1',
                             result=dict(status='PASS', source_sha256='source-v1'),
                             vm_inputs_sha256=self.inputs)

    def test_unchanged(self):
        self.assertEqual(checked_vm_evidence(self.evidence, 'source-v1', self.inputs),
                         self.evidence['result'])

    def test_changed_source(self):
        with self.assertRaises(AssertionError):
            checked_vm_evidence(self.evidence, 'source-v2', self.inputs)

    def test_changed_vm_inputs(self):
        for changed in [dict(self.inputs, **{'ftq_vm/sysprog.py': 'interpreter-v2'}),
                        dict(self.inputs, **{'ftq_vm/new_service.py': 'new'}),
                        {'ftq_vm/sysprog.py': 'interpreter-v1'}]:
            with self.subTest(inputs=changed), self.assertRaises(AssertionError):
                checked_vm_evidence(self.evidence, 'source-v1', changed)

    def test_legacy_or_failed(self):
        failed = deepcopy(self.evidence)
        failed['result']['status'] = 'BLOCKED'
        for value in [self.evidence['result'], failed]:
            with self.subTest(evidence=value), self.assertRaises(AssertionError):
                checked_vm_evidence(value, 'source-v1', self.inputs)


if __name__ == '__main__':
    unittest.main()
