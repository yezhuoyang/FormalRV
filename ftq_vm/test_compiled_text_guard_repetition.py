"""Larger sampled paths for the direct compiled guarded loop; not exhaustive branch proof."""
from pathlib import Path
import tempfile
import unittest

from ftq_vm.sysprog import _execute, _check_lower_claims_on_trace, parse_source
from scripts.program_sources import read_program

ROOT = Path(__file__).resolve().parents[1] / 'FormalRV/Examples/CompiledTextGuards'


class CompiledTextGuardRepetitionTests(unittest.TestCase):
    def run_path(self, profile, count, pattern):
        measurement, decoder, frame, bandwidth = (
            (500, 1200, 400, 10) if profile == 'fast' else (1100, 2500, 1200, 3))
        upper = 2 * measurement + decoder + (2 + 2 * count) * frame
        authored_upper = 2 * measurement + decoder + 6 * frame
        text = (read_program(ROOT / f'{profile}.sysprog').replace('\r\n', '\n')
                .replace('witness n=2', f'witness n={count}')
                .replace(f'runtime: {authored_upper} ns', f'runtime: {upper} ns'))
        choices = []

        def choose(*_):
            index = len(choices)
            decision = (pattern == 'taken' or (pattern == 'alternating' and index % 2 == 0))
            choices.append(decision)
            return decision

        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'guarded.sysprog'
            path.write_text(text, encoding='utf-8')
            result = _execute(parse_source(path), 200000, choose,
                              _lower_claim_checker=_check_lower_claims_on_trace)
        self.assertEqual(len(choices), count + 1)
        self.assertEqual(result['operations'], 5 + count + sum(choices))
        self.assertEqual(result['peak_qubits'], 1)
        self.assertEqual(result['final_time_ns'], upper if choices[-1] else upper - frame)
        # Mandatory source traffic: two writes, two decoder reads, three initial selector
        # bits, one selector bit per iteration. Optional conditional frames add one bit.
        self.assertGreaterEqual(result['lower_bound_evidence']['time_ns'], decoder)
        self.assertGreaterEqual(result['lower_bound_evidence']['time_ns'] * bandwidth,
                                (7 + count) * 1000)

    def test_skipped_paths(self):
        for profile in ('fast', 'slow'):
            for count in (0, 8, 31, 257, 1024):
                with self.subTest(profile=profile, count=count):
                    self.run_path(profile, count, 'skipped')

    def test_taken_paths(self):
        for profile in ('fast', 'slow'):
            for count in (0, 8, 31, 257, 1024):
                with self.subTest(profile=profile, count=count):
                    self.run_path(profile, count, 'taken')

    def test_alternating_paths(self):
        for profile in ('fast', 'slow'):
            for count in (0, 8, 31, 257, 1024):
                with self.subTest(profile=profile, count=count):
                    self.run_path(profile, count, 'alternating')

    def test_more_than_100000_executed_instructions(self):
        for profile in ('fast', 'slow'):
            with self.subTest(profile=profile):
                self.run_path(profile, 50000, 'taken')


if __name__ == '__main__':
    unittest.main()
