"""Folded-source arithmetic tables match source definitions and short-adder decoding."""
from dataclasses import replace
import unittest
from scripts.generators.ge2021_tables import Parameters,source_window_value,build_truth,build_phase,verify_tables
from scripts.tests.qparamspec_component_expr import Definitions
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_ge2021_full_candidate import full_sources


class FoldedTables(unittest.TestCase):
    def test_folded_window_matches_authored_definition_and_whole_value(self):
        source,_=full_sources()
        defs=Definitions(source,['bit','geSourceWindow'])
        for sep,cm,wm in [(2,1,2),(3,2,3)]:
            p=Parameters(15,2,8,2*sep,2,wm,2*sep,sep,sep+cm,3,3,
                         exponent_bits=5,source_layout='folded-two-piece')
            p.validate()
            for low in range(2**p.piece_len):
                for high in range(2**p.piece_len):
                    folded_low_sum=(low>>sep)+(high%(2**cm))
                    high_new=(high//(2**cm))*2**cm+folded_low_sum%(2**cm)
                    carry=folded_low_sum//(2**cm)
                    virtual=low%(2**sep)+(high_new<<sep)+(carry<<(sep+p.piece_len))
                    reconstructed=0
                    for k in range(p.num_win_mul):
                        digit=virtual>>(k*wm)&(2**wm-1)
                        value=source_window_value(p,k,digit)
                        self.assertEqual(value,defs.call('geSourceWindow',p.bits,sep,p.piece_len,wm,k,digit))
                        reconstructed+=value
                    self.assertEqual(reconstructed,low+high*2**sep)

    def test_arithmetic_and_phase_transform_with_folded_layout(self):
        p=Parameters(15,2,8,4,1,2,4,2,3,3,5,source_layout='folded-two-piece')
        truth=build_truth(p);phase=build_phase(p,truth)
        result=verify_tables(p,truth,phase)
        self.assertEqual(result['truth_words'],2*5*3*8)
        self.assertGreater(result['phase_checks'],0)

    def test_paper_dimensions_and_invalid_geometries(self):
        p=Parameters(2**2048-159,3,pow(3,-1,2**2048-159),2048,5,5,2048,1024,1062,
                     2026,606,exponent_bits=3029,source_layout='folded-two-piece')
        p.validate()
        self.assertEqual((p.data_width,p.num_win_mul),(2087,418))
        self.assertEqual(source_window_value(p,417,31),2**2085+2**1062)
        self.assertNotEqual(source_window_value(replace(p,source_layout='physical-pieces'),417,31),
                            source_window_value(p,417,31))
        for broken in (replace(p,bits=2047),replace(p,piece_len=1024),replace(p,source_layout='unknown')):
            with self.assertRaises(ValueError): broken.validate()


if __name__=='__main__': unittest.main()
