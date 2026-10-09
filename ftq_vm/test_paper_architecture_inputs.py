"""Paper-source and machine-interpretation controls, separate from resource admission."""
import json
import unittest

from scripts.vm_audits.audit_paper_architectures import PROFILES, ROOT, code_inventory, source_references
from scripts.vm_audits.library_sources import require_library
from scripts.vm_audits.paper_factory_reference import SOURCE as GE2021_ESTIMATOR, ge2021_factory
from scripts.program_sources import read_program


class PaperArchitectureInputsTests(unittest.TestCase):
    def test_retired_physical_surrogates_are_absent(self):
        for profile in json.loads(PROFILES.read_text(encoding='utf-8'))['profiles']:
            for key in ['legacy_qec', 'legacy_sysprog']:
                self.assertFalse((ROOT / profile[key]).exists())
            for name in profile['qec_candidates']:
                source = read_program(ROOT / name).lstrip('\ufeff')
                self.assertNotIn('#', source)
                self.assertFalse(any(c['parameters'].replace(' ', '') == '9,1,3'
                                     for c in code_inventory(source)))

    def test_every_profile_is_pinned_to_library_text(self):
        catalog = json.loads(PROFILES.read_text(encoding='utf-8'))
        self.assertEqual({p['paper'] for p in catalog['profiles']},
                         {'CainXu2026', 'Gidney2025', 'GidneyEkera2021'})
        require_library(*(profile['source'] for profile in catalog['profiles']))
        for profile in catalog['profiles']:
            text = (ROOT / profile['source']).read_text(encoding='utf-8')
            refs = source_references(profile, text)
            self.assertEqual(len(refs), len(profile['anchors']))
            with self.assertRaises(ValueError):
                source_references(profile, text.replace(profile['anchors'][0], 'REMOVED'))

    def test_surface_surrogate_is_not_the_selected_paper_code(self):
        text = 'codes:\n  Surface [[9,1,3]]:\n'
        codes = code_inventory(text)
        self.assertTrue(any(c['name'] == 'Surface' and c['parameters'].replace(' ', '') == '9,1,3'
                            for c in codes))
        self.assertFalse(any(c['parameters'].replace(' ', '') == '625,1,25' for c in codes))

    def test_ge2021_original_estimator_factory_geometry(self):
        require_library(GE2021_ESTIMATOR)
        result = ge2021_factory()
        self.assertEqual(result['independent_ccz_factories'], 28)
        self.assertEqual(result['single_factory_layout_in_logical_patches'], [13, 7])
        self.assertEqual(result['single_factory_footprint'], {'value': 142688, 'unit': 'total'})
        self.assertEqual(result['reference_factory_duration'], {'value': 135000, 'unit': 'ns'})

    def test_gidney2025_footprint_and_cainxu_batch_are_distinct_quantities(self):
        profiles = {p['id']: p for p in json.loads(PROFILES.read_text(encoding='utf-8'))['profiles']}
        gidney = profiles['gidney2025_rsa2048']
        self.assertEqual(gidney['factory_batch']['footprint']['value'], 3 * 4 * 2 * 26**2)
        self.assertEqual(1280 * 430 + 131 * 1352 + 7 * 18 * 1352, 897864)
        parallel = profiles['cainxu2026_rsa_p1160']
        self.assertEqual(parallel['factory_batch']['nominal_duration']['value'],
                         8 * 15 * 2 * parallel['reference_stabilizer_period']['value'])
        self.assertNotIn('factories', parallel)
        self.assertNotIn('max_parallel_gates', parallel)
        self.assertNotIn('decoders', parallel)


if __name__ == '__main__':
    unittest.main()
