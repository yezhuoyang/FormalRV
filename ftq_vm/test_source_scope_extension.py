"""Independent lexical-scope audit for reuse of materialized gadget contracts."""
import unittest

from ftq_vm.sysprog import VMError
from ftq_vm import test_compact_routing as compact_audit
from ftq_vm import test_source_clock_transport as clock_audit
from scripts.program_sources import read_program


def add_globals(source, bindings):
    declaration = 'params ' + ', '.join(bindings)
    witness = 'witness ' + ', '.join(f'{name}={value}' for name, value in bindings.items())
    return source.replace('spec program:', declaration + '\n' + witness + '\nspec program:', 1)


class SourceScopeExtensionTests(unittest.TestCase):
    execute = clock_audit.SourceClockTransportTests.execute

    def test_nested_formals_override_new_global_binding(self):
        source = read_program(clock_audit.EXAMPLES / 'CallStorage/nested_return.sysprog').replace('\r\n', '\n')
        for value in (0, 1, 999, 10**12):
            with self.subTest(value=value):
                result = self.execute(add_globals(source, {'base': value}))
                self.assertEqual(result['final_time_ns'], 1100)
                self.assertEqual(result['peak_qubits'], 1)
                self.assertEqual(result['reserved_peak_qubits'], 1)
                self.assertEqual(len(result['calls']), 2)

    def test_compact_loops_ignore_an_outer_binding_of_the_loop_name(self):
        for name, period in [('fast', 1200), ('slow', 2000)]:
            source = read_program(compact_audit.ROOT / f'{name}.sysprog').replace('\r\n', '\n')
            for value in (0, 10**12):
                changed = source.replace('params  n', 'params n, i').replace(
                    'witness n=3', f'witness n=3, i={value}')
                with self.subTest(machine=name, outer_i=value):
                    result = self.execute(changed)
                    self.assertEqual(result['final_time_ns'], 3 * period)
                    self.assertEqual(result['peak_qubits'], 4)
                    self.assertEqual(result['operations'], 9)

    def test_unbound_span_is_not_a_default_zero_contract(self):
        source = read_program(clock_audit.EXAMPLES / 'CallStorage/nested_return.sysprog').replace('\r\n', '\n')
        changed = source.replace('(base) spans 1000 ns:', '(base) spans duration ns:', 1)
        with self.assertRaises(VMError) as caught:
            self.execute(changed)
        self.assertEqual(caught.exception.info['code'], 'UNBOUND_PARAMETER')
        supplied = self.execute(add_globals(changed, {'duration': 1000}))
        self.assertEqual(supplied['final_time_ns'], 1100)
        self.assertEqual(supplied['peak_qubits'], 1)

    def test_caller_loop_binding_does_not_leak_into_callee(self):
        source = read_program(clock_audit.EXAMPLES / 'CallStorage/nested_return.sysprog').replace('\r\n', '\n')
        changed = source.replace('request_ancilla  count=1  ancilla[base]',
                                 'request_ancilla  count=1  ancilla[i]', 1)
        changed = changed.replace('  @0 ns  call outer(0)',
                                  '  for 0 <= i < 1 every 1100 ns:\n    @0 ns  call outer(0)')
        with self.assertRaises(VMError) as caught:
            self.execute(changed)
        self.assertEqual(caught.exception.info['code'], 'UNBOUND_PARAMETER')


if __name__ == '__main__':
    unittest.main()
