"""Freshness regressions; no real Lean artifacts are modified."""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace
from contextlib import redirect_stdout
import io
import json

from system_resource_audit import ProofInputs
from system_resource_build import build_plan, refresh


class DependencyFreshness(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.root = Path(self.folder.name)

    def module(self, name, imports, source_time, artifact_time):
        rel = Path('FormalRV', name)
        source = (self.root / rel).with_suffix('.lean')
        artifact = (self.root / '.lake/build/lib/lean' / rel).with_suffix('.olean')
        source.parent.mkdir(parents=True, exist_ok=True)
        artifact.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(''.join(f'import FormalRV.{item}\n' for item in imports))
        artifact.write_bytes(b'freshness fixture, not a Lean proof')
        for path, tick in [(source, source_time), (artifact, artifact_time)]:
            os.utime(path, ns=(tick * 1_000_000_000, tick * 1_000_000_000))

    def test_parent_built_before_rebuilt_child_is_rejected(self):
        self.module('Child', [], 10, 30)
        self.module('Parent', ['Child'], 10, 20)
        with self.assertRaisesRegex(AssertionError, 'stale proof artifact.*Parent'):
            ProofInputs(self.root).dependency('FormalRV.Parent')

    def test_changed_child_source_is_rejected(self):
        self.module('Child', [], 30, 20)
        self.module('Parent', ['Child'], 10, 40)
        with self.assertRaisesRegex(AssertionError, 'stale proof artifact.*Child'):
            ProofInputs(self.root).dependency('FormalRV.Parent')

    def test_topological_build_is_accepted(self):
        self.module('Child', [], 10, 20)
        self.module('Parent', ['Child'], 10, 30)
        self.assertEqual(ProofInputs(self.root).dependency('FormalRV.Parent'), 30_000_000_000)

    def test_partial_success_log_cannot_omit_later_failed_obligations(self):
        self.module('Parent', [], 10, 20)
        log = self.root / 'proof.log'
        log.write_text('verifier ACCEPTS `FormalRV.Parent.first`\n')
        with self.assertRaisesRegex(AssertionError, 'incomplete proof build log'):
            ProofInputs(self.root).checked('FormalRV.Parent', log)

    def test_success_log_from_an_older_artifact_is_rejected(self):
        self.module('Parent', [], 10, 30)
        log = self.root / 'proof.log'
        log.write_text('verifier ACCEPTS `FormalRV.Parent.ok`\nExitCode=0\n')
        os.utime(log, ns=(20_000_000_000, 20_000_000_000))
        with self.assertRaisesRegex(AssertionError, 'stale proof build log'):
            ProofInputs(self.root).checked('FormalRV.Parent', log)

    def test_stale_intermediate_cannot_be_hidden_by_new_root(self):
        self.module('Child', [], 10, 30)
        self.module('Middle', ['Child'], 10, 20)
        self.module('Parent', ['Middle'], 10, 40)
        with self.assertRaisesRegex(AssertionError, 'stale proof artifact.*Middle'):
            ProofInputs(self.root).dependency('FormalRV.Parent')

    def test_dirty_child_rebuilds_parent_even_when_old_artifact_predates_parent(self):
        self.module('Child', [], 30, 20)
        self.module('Parent', ['Child'], 10, 40)
        self.assertEqual([item[0] for item in build_plan(self.root, ['FormalRV.Parent'])],
                         ['FormalRV.Child', 'FormalRV.Parent'])

    def test_shared_dependency_is_built_once_before_both_parents(self):
        self.module('Child', [], 30, 20)
        self.module('Left', ['Child'], 10, 40)
        self.module('Right', ['Child'], 10, 40)
        self.assertEqual([item[0] for item in build_plan(self.root,
                         ['FormalRV.Left', 'FormalRV.Right'])],
                         ['FormalRV.Child', 'FormalRV.Left', 'FormalRV.Right'])

    def test_fresh_topological_build_needs_no_work(self):
        self.module('Child', [], 10, 20)
        self.module('Parent', ['Child'], 10, 30)
        self.assertEqual(build_plan(self.root, ['FormalRV.Parent']), [])

    def test_missing_root_log_is_regenerated_without_rebuilding_fresh_child(self):
        self.module('Child', [], 10, 20)
        self.module('Parent', ['Child'], 10, 30)
        self.assertEqual([item[0] for item in build_plan(self.root,
                         {'FormalRV.Parent': 'missing.log'})], ['FormalRV.Parent'])

    def test_complete_current_root_log_allows_reuse(self):
        self.module('Parent', [], 10, 20)
        (self.root / 'proof.log').write_text('verifier ACCEPTS `FormalRV.Parent.ok`\nExitCode=0\n')
        self.assertEqual(build_plan(self.root, {'FormalRV.Parent': 'proof.log'}), [])

    def test_changed_sysprog_invalidates_reader_and_its_caller(self):
        self.module('Input', [], 10, 20)
        self.module('Parent', ['Input'], 10, 30)
        program = self.root / 'program.sysprog'
        program.write_text('changed machine or contract')
        os.utime(program, ns=(40_000_000_000, 40_000_000_000))
        sources = {'FormalRV.Input': ['program.sysprog']}
        self.assertEqual([item[0] for item in build_plan(self.root,
                         ['FormalRV.Parent'], sources)], ['FormalRV.Input', 'FormalRV.Parent'])
        with self.assertRaisesRegex(AssertionError, 'stale proof artifact.*Input'):
            ProofInputs(self.root, sources).dependency('FormalRV.Parent')

    def test_parallel_build_resolves_environment_once_and_waits_for_children(self):
        self.module('Child', [], 30, 20)
        self.module('Left', ['Child'], 10, 40)
        self.module('Right', ['Child'], 10, 40)
        completed, environment_calls = [], []

        def compiler(args, **options):
            if args[0] == 'lake':
                environment_calls.append(args)
                return SimpleNamespace(returncode=0, stdout=json.dumps({'PATH': 'fixture'}), stderr='')
            name = Path(args[-1]).stem
            if name != 'Child':
                self.assertIn('Child', completed)
            self.assertEqual(options['env']['LEAN_NUM_THREADS'], '1')
            artifact = Path(args[args.index('-o') + 1])
            artifact.write_bytes(b'build scheduling fixture, not a Lean proof')
            completed.append(name)
            return SimpleNamespace(returncode=0)

        with patch('system_resource_build.subprocess.run', side_effect=compiler), \
                patch('system_resource_build.shutil.which', return_value='fixture-lean'), \
                redirect_stdout(io.StringIO()):
            self.assertEqual(refresh(self.root, {'FormalRV.Left': 'left.log',
                             'FormalRV.Right': 'right.log'}, jobs=2), 3)
        self.assertEqual(len(environment_calls), 1)
        self.assertEqual(completed[0], 'Child')
        self.assertCountEqual(completed, ['Child', 'Left', 'Right'])

    def test_source_changed_during_successful_compilation_has_no_success_log(self):
        self.module('Parent', [], 30, 20)

        def compiler(args, **options):
            if args[0] == 'lake':
                return SimpleNamespace(returncode=0, stdout=json.dumps({'PATH': 'fixture'}), stderr='')
            Path(args[-1]).write_text('-- concurrent edit after the compiler read this file\n')
            Path(args[args.index('-o') + 1]).write_bytes(b'old-input build fixture')
            return SimpleNamespace(returncode=0)

        with patch('system_resource_build.subprocess.run', side_effect=compiler), \
                patch('system_resource_build.shutil.which', return_value='fixture-lean'), \
                redirect_stdout(io.StringIO()), \
                self.assertRaisesRegex(AssertionError, 'inputs changed during compilation'):
            refresh(self.root, {'FormalRV.Parent': 'proof.log'})
        self.assertNotIn('ExitCode=0', (self.root / 'proof.log').read_text())
        self.assertEqual([item[0] for item in build_plan(self.root,
                         {'FormalRV.Parent': 'proof.log'})], ['FormalRV.Parent'])


if __name__ == '__main__':
    unittest.main()
