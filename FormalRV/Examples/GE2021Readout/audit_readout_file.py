"""Check readout physical resources, source returns and whole-call exclusion."""
from datetime import datetime, timezone
import io
import json
from pathlib import Path
import sys
import time
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import is_stage_folder
from scripts.system_resource_audit import ProofInputs, digest


def main():
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    physical_path = HERE/'READOUT_EXECUTION_AUDIT.json'
    physical = json.loads(physical_path.read_text(encoding='utf-8'))
    assert physical['status'] == 'PASS' and physical['whole_physical_execution_proved']
    # Refuse stale proof or VM evidence, including artifacts and the manifest itself.
    for name, expected in physical['watched_sha256'].items():
        assert digest(ROOT/name) == expected, ('stale physical audit', name)
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    for module in ['FormalRV.QParamSpecSys.Normalization.RegisterBoundsComposition',
                   'FormalRV.QParamSpecSys.SourceAssembly.LocalCallCompletion',
                   'FormalRV.QParamSpecSys.SourceAssembly.PrimitiveOwnershipBounds',
                   'FormalRV.QParamSpecSys.SourceAssembly.BoundedOwnership',
                   'FormalRV.QParamSpecSys.SourceChecks.OwnershipCall',
                   'FormalRV.Examples.GE2021Readout.ReadoutDeclarations',
                   'FormalRV.Examples.GE2021Readout.ReadoutFile',
                   'FormalRV.Examples.GE2021Readout.ExtractionCompletion',
                   'FormalRV.Examples.GE2021Readout.ReadoutReturns',
                   'FormalRV.Examples.GE2021Readout.ExtractionOwnership',
                   'FormalRV.Examples.GE2021Readout.CallerOwnership',
                   'FormalRV.Examples.GE2021Readout.ReadoutOwnership']:
        inputs.checked(module, ROOT/logs[module])
    inputs.bind_text('FormalRV.Examples.GE2021Readout.Input.resource_source_text',
                     HERE/'readout.sysprog')
    inputs.watched.update([Path(__file__), manifest, data_manifest, physical_path])
    inputs.watched.update(ROOT/name for name in physical['watched_sha256'])
    for directory in ['CallCompletion', 'CallBoundary']:
        inputs.watched.update(path for path in (HERE.parent/directory).glob('*') if path.is_file() or is_stage_folder(path))
    before = inputs.snapshot()
    # These include too-small deadlines, empty/nested calls, premature output use,
    # shared borrowed inputs, and leaked or under-counted factory workspace.
    suite = unittest.defaultTestLoader.loadTestsFromNames([
        'ftq_vm.test_call_completion', 'ftq_vm.test_call_boundary'])
    test_log = io.StringIO()
    controls = unittest.TextTestRunner(stream=test_log, verbosity=2).run(suite)
    assert controls.wasSuccessful(), test_log.getvalue()
    started = time.perf_counter()
    checks = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021ReadoutFileImport.lean')
    seconds = round(time.perf_counter()-started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit input changed during the audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='canonical physical resources, call returns and whole-call exclusion at the printed witness',
        canonical_program_resource_certificate_proved=True,
        source_call_returns_proved=True, source_whole_call_exclusion_proved=True,
        source_opaque_call_admission_proved=False, complete_paper_resource_certificates=0,
        source_return_ns=116787945, physical_completion_is_not_source_deadline=True,
        vm_boundary_tests=controls.testsRun,
        clean_check_invocations=checks, fresh_proof_import_seconds=seconds,
        physical_audit_sha256=digest(physical_path), proofs=inputs.modules,
        watched_sha256=after)
    (HERE/'READOUT_FILE_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'clean_check_invocations',
        'fresh_proof_import_seconds']}, indent=2))


if __name__ == '__main__':
    main()
