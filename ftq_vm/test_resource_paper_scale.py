import unittest
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from ftq_vm.paper_inputs import ROOT, inspect, profiles
from scripts.vm_audits.audit_resource_paper_scale import ESTIMATOR, ge2021_scale
from scripts.vm_audits.library_sources import require_library


def require_ge2021_paper():
    """`inspect` of the GE2021 profile reads the paper's main.tex."""
    require_library(profiles()['gidneyekera2021_rsa2048']['source'])


class PaperScaleTests(unittest.TestCase):
    def test_original_estimator_workload_at_rsa2048(self):
        require_library(ESTIMATOR)
        s = ge2021_scale()
        self.assertEqual((s['bits'], s['exponent_bits'], s['cm'], s['pieceLen']),
                         (2048, 3029, 38, 1062))
        self.assertEqual(s['readout_register_slots'], 4250)
        self.assertEqual(s['numMults'], 606)

    def test_all_old_paper_snapshots_fail_code_or_scale_gate(self):
        for p in profiles().values():
            with self.subTest(profile=p['id']):
                require_library(p['source'])
                result = inspect(p['id'], ROOT / p['legacy_qec'], ROOT / p['legacy_sysprog'])
                self.assertFalse(result['paper_comparison_allowed'])
                self.assertTrue(result['blockers'])
                if p['paper'] != 'CainXu2026':
                    self.assertTrue(result['workload_mismatches'])
                    self.assertTrue(any(not c.get('matching_declaration') for c in result['required_codes']))

    def test_correct_distance_does_not_hide_tiny_workload(self):
        require_ge2021_paper()
        result = inspect('gidneyekera2021_rsa2048',
                         ROOT / 'FormalRV/Examples/GE2021Readout/readout.qec',
                         ROOT / 'FormalRV/Examples/GE2021Readout/readout.sysprog')
        self.assertTrue(result['required_codes'][0]['matching_declaration'])
        self.assertEqual(result['workload_mismatches']['bits'], {'required': 2048, 'observed': 1})
        self.assertFalse(result['paper_comparison_allowed'])

    def test_changing_only_distance_header_does_not_admit_paper(self):
        require_ge2021_paper()
        p = profiles()['gidneyekera2021_rsa2048']
        text = 'codes:\n  Surface [[9,1,3]]:\n'
        with TemporaryDirectory() as directory:
            qec = Path(directory) / 'relabel.qec'
            qec.write_text(text.replace('Surface [[9,1,3]]:', 'Surface [[729,1,27]]:'), encoding='utf-8')
            result = inspect(p['id'], qec, ROOT / p['legacy_sysprog'])
        self.assertFalse(result['paper_comparison_allowed'])
        self.assertIn('bits', result['workload_mismatches'])

    def test_gate_has_positive_control_and_rejects_stale_receipt(self):
        # Synthetic gate-only input, deliberately not presented as a compiled
        # algorithm. Demonstrates that the validation predicate isn't constant false.
        require_ge2021_paper()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            qec, sysprog, compiler, receipt = (root / n for n in ['case.qec', 'case.sysprog', 'compiler', 'receipt.json'])
            qec.write_text('Surface [[729,1,27]]:\nSurface [[225,1,15]]:\n')
            sysprog.write_text('witness bits=2048, wExp=5, wMul=5, gSep=1024, cm=38, '
                              f'pieceLen=1062, numMults=606, ehM=1023, ehL=1003, ehD={1<<1025}, N={(1<<2047)+1}\n')
            compiler.write_bytes(b'gate fixture, not an executable or proof')
            receipt.write_text(json.dumps(dict(scope='full_program', compiler_executable=str(compiler),
                compiler_sha256=hashlib.sha256(compiler.read_bytes()).hexdigest(),
                qec_sha256=hashlib.sha256(qec.read_bytes()).hexdigest(),
                sysprog_sha256=hashlib.sha256(sysprog.read_bytes()).hexdigest())))
            good = inspect('gidneyekera2021_rsa2048', qec, sysprog, receipt)
            self.assertEqual(good['status'], 'INPUTS_MATCH')
            self.assertTrue(good['input_requirements_satisfied'])
            self.assertFalse(good['paper_comparison_allowed'])
            self.assertFalse(good['resource_admission_established'])
            self.assertNotIn('ehD', good['required_workload'])
            original = sysprog.read_text()
            provenance = json.loads(receipt.read_text())
            for old, new, diagnostic in [(f'N={(1<<2047)+1}', 'N=15', '2048-bit modulus'),
                                         ('cm=38', 'cm=1', 'workload cm'),
                                         ('numMults=606', 'numMults=2', 'workload numMults')]:
                sysprog.write_text(original.replace(old, new))
                provenance['sysprog_sha256'] = hashlib.sha256(sysprog.read_bytes()).hexdigest()
                receipt.write_text(json.dumps(provenance))
                wrong = inspect('gidneyekera2021_rsa2048', qec, sysprog, receipt)
                self.assertFalse(wrong['input_requirements_satisfied'])
                self.assertTrue(any(diagnostic in error for error in wrong['blockers']))
            sysprog.write_text(sysprog.read_text() + '# changed after compilation\n')
            bad = inspect('gidneyekera2021_rsa2048', qec, sysprog, receipt)
            self.assertFalse(bad['paper_comparison_allowed'])


if __name__ == '__main__':
    unittest.main()
