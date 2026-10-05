"""Current R2 templates, with independently specified positive and negative controls."""
import unittest
from scripts.vm_audits.audit_current_paper_extraction import inspect, EXAMPLES, run_text
from scripts.program_sources import read_program


class CurrentPaperExtractionTests(unittest.TestCase):
    def test_machine_and_lifetime_sensitivity(self):
        _, report = inspect()
        cases = {case['case']: case for case in report['cases']}
        for name in ('one', 'two', 'borrowed', 'slow_one', 'slow_two', 'signed_one', 'signed_two'):
            self.assertEqual(cases[name]['status'], 'PASS')
        self.assertEqual(cases['reduced_qubits']['error']['code'], 'QUBIT_CAPACITY')
        for field in ('max_parallel_gates', 'decoders', 'ancilla_bandwidth',
                      'qubit_routing_bandwidth', 'classical_data_bandwidth'):
            self.assertEqual(cases[f'reduced_{field}']['error']['code'], 'SERVICE_CAPACITY')
            self.assertEqual(cases[f'reduced_{field}']['error']['resource'], field)
        self.assertEqual(cases['reused_private_frame']['error']['code'], 'SSA_REALLOCATION')
        self.assertEqual(cases['private_borrowed_alias']['error']['code'], 'DUPLICATE_OPERAND')
        self.assertEqual(cases['premature_decoder']['error']['code'], 'RECORD_NOT_READY')

    def test_resource_audit_does_not_certify_the_quantum_sign(self):
        text = read_program(EXAMPLES / 'Signed/one.sysprog').replace('\r\n', '\n')
        sign = '  @8175 ns  Z  ancilla[abase + 4]\n'
        self.assertEqual(text.count(sign), 2)
        # The first helper is used. Dropping its sign preserves resource/protocol admission,
        # but Signed.One.missing_sign_refused rejects the altered circuit in Lean.
        mutant = text.replace(sign, '', 1)
        result = run_text(mutant)
        self.assertEqual((result['peak_qubits'], result['final_time_ns']), (10, 25750))


if __name__ == '__main__':
    unittest.main()
