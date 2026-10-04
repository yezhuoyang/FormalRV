"""Audit source expansion separately from resource admission; recheck exported proofs."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
sys.path.insert(0, str(ROOT))
from FormalRV.Examples.AncillaPreparation.audit_proofs import checked
from ftq_vm.lean_modules import module_path
from FormalRV.Examples.GE2021Preparation.audit_consistency import digest, snapshot, require_unchanged


def main():
    modules = {}
    names = []
    watched = [DEST / 'input.sysprog', DEST / 'input.machine', DEST / 'RESOURCE_AUDIT.json',
               Path(__file__), DEST / 'audit_consistency.py',
               ROOT / 'FormalRV/QParamSpecSys/Commands/SharedSource.lean',
               ROOT / 'FormalRV/QParamSpecSys/Certificate/ResourceReflection.lean',
               ROOT / 'FormalRV/QParamSpecSys/Materialize/PrimitiveSourceImport.lean',
               ROOT / 'FormalRV/Examples/GE2021Preparation/TraceData.lean',
               ROOT / '.lake/build/lib/lean/FormalRV/Examples/GE2021Preparation/TraceData.olean',
               ROOT / 'scripts/lean_worker_frontend.lean']
    stable = snapshot(watched)
    for module, log_name, count in [
        (module_path('FormalRV.QParamSpecSys', 'PrimitiveSourceList'),
         'PrimitiveSourceList-build.log', 4),
        (module_path('FormalRV.QParamSpecSys', 'OperationListChecks'),
         'OperationListChecks-build.log', 3),
        ('FormalRV/Examples/GE2021Preparation/Input', 'ge2021-input-restore.log', 2),
        ('FormalRV/Examples/GE2021Preparation/ImportControls', 'ge2021-import-controls-final.log', 4),
        ('FormalRV/Examples/GE2021Preparation/PrimitiveImportControls',
         'PrimitiveImportControls-build.log', 6),
        ('FormalRV/Examples/GE2021Preparation/LinkedInput', 'ge2021-linked-input.log', 2),
        ('FormalRV/Examples/GE2021Preparation/LocalChecks', 'ge2021-local-checks.log', 1),
        ('FormalRV/Examples/GE2021Preparation/Trace', 'ge2021-list-trace.log', 2),
    ]:
        source = ROOT / f'{module}.lean'
        artifact = ROOT / '.lake/build/lib/lean' / f'{module}.olean'
        log = SCRATCH / log_name
        declarations = checked(log)
        assert len(declarations) == count, (module, declarations)
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns, module
        assert all(len(line) <= 100 for line in source.read_text(encoding='utf-8').splitlines())
        modules[module] = dict(source_sha256=digest(source), artifact_sha256=digest(artifact),
                               log_sha256=digest(log), clean_checks=count)
        stable.update({source: modules[module]['source_sha256'],
                       artifact: modules[module]['artifact_sha256'],
                       log: modules[module]['log_sha256']})
        names.extend(declarations)
    log = (SCRATCH / 'ge2021-input-restore.log').read_text(encoding='utf-8-sig')
    assert 'PASS: complete shared preparation source, 166868 instructions' in log
    imported = SCRATCH / 'GE2021SourceImport.lean'
    linked_log = (SCRATCH / 'ge2021-linked-input.log').read_text(encoding='utf-8-sig')
    assert 'every field of 166868 instructions matched the parsed file' in linked_log
    assert len(names) == len(set(names)) == 24
    imported.write_text('import FormalRV.Examples.GE2021Preparation.Trace\n'
                        'import FormalRV.Examples.GE2021Preparation.PrimitiveImportControls\n'
                        'import FormalRV.Examples.GE2021Preparation.ImportControls\n\n' +
                        '\n'.join('#verify_clean ' + name for name in names) + '\n',
                        encoding='utf-8')
    import_log = SCRATCH / 'ge2021-source-independent-import.log'
    with import_log.open('w', encoding='utf-8') as output:
        result = subprocess.run(
            ['lake', 'env', 'lean', '--tstack=262144', '-M10000', '--run',
             'scripts/lean_worker_frontend.lean', str(imported.relative_to(ROOT)),
             str(imported.with_suffix('.olean').relative_to(ROOT))],
            cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS='1'),
            stdout=output, stderr=subprocess.STDOUT, timeout=1200)
        output.write(f'\nExitCode={result.returncode}\n')
    assert result.returncode == 0, import_log
    assert checked(import_log) == names
    vm = json.loads((DEST / 'RESOURCE_AUDIT.json').read_text(encoding='utf-8'))
    assert vm['status'] == 'PASS' and vm['machine_baseline_unchanged']
    for path, expected in vm['source_sha256'].items():
        assert digest(ROOT / path) == expected, path
    dependencies = [ROOT / 'FormalRV/QParamSpecSys/Commands/SharedSource.lean',
                    ROOT / 'FormalRV/QParamSpecSys/Certificate/ResourceReflection.lean',
                    ROOT / 'FormalRV/QParamSpecSys/Materialize/PrimitiveSourceImport.lean',
                    ROOT / 'FormalRV/Examples/GE2021Preparation/TraceData.lean',
                    ROOT / 'scripts/lean_worker_frontend.lean']
    rejected = SCRATCH / 'operation-checks-reject-false.log'
    rejection = rejected.read_text(encoding='utf-8-sig')
    assert '(kernel) declaration type mismatch' in rejection
    assert rejection.rstrip().endswith('ExitCode=1')
    assert not (SCRATCH / 'OperationChecksRejectFalse.olean').exists()
    rejected_tail = SCRATCH / 'operation-checks-reject-tail.log'
    tail_rejection = rejected_tail.read_text(encoding='utf-8-sig')
    assert '(kernel) declaration type mismatch' in tail_rejection
    assert 'candidates.trace_chunk_2' in tail_rejection
    assert tail_rejection.rstrip().endswith('ExitCode=1')
    assert not (SCRATCH / 'OperationChecksRejectTail.olean').exists()
    fidelity = (ROOT / 'FormalRV/Examples/GE2021Preparation/Input.lean').read_text(encoding='utf-8')
    fidelity = fidelity[fidelity.index('#eval do'):fidelity.index('\n#verify_clean machine_bound')]
    fidelity = fidelity.replace('input.sysprog', 'budget.sysprog').replace('166868', '9')
    fidelity_controls = {}
    for name, code in [('InputFidelityControl', 0), ('InputFidelityRejectHeader', 1)]:
        source = SCRATCH / f'{name}.lean'
        log_path = SCRATCH / f'{name}.log'
        assert source.read_text(encoding='utf-8').endswith(fidelity), source
        control_log = log_path.read_text(encoding='utf-8-sig')
        assert control_log.rstrip().endswith(f'ExitCode={code}'), log_path
        if code:
            assert 'shared preparation file metadata differs' in control_log
        else:
            assert 'PASS: complete shared preparation source, 9 instructions' in control_log
        fidelity_controls[name] = dict(source_sha256=digest(source), log_sha256=digest(log_path))
    require_unchanged(stable)
    report = dict(status='COMPLETE_SOURCE_EXPANSION_PROVED_RESOURCE_ADMISSION_OPEN',
                  checked_at=datetime.now(timezone.utc).isoformat(), modules=modules,
                  dependencies_sha256={str(p.relative_to(ROOT)): digest(p) for p in dependencies},
                  input_sysprog_sha256=digest(DEST / 'input.sysprog'),
                  driver_sha256=digest(Path(__file__)),
                  import_source_sha256=digest(imported), import_log_sha256=digest(import_log),
                  resource_audit_sha256=digest(DEST / 'RESOURCE_AUDIT.json'),
                  source_instructions=166868, clean_declarations=24, clean_check_invocations=48,
                  importer_negative_controls=3,
                  false_chunk_property_rejected=True, rejection_log_sha256=digest(rejected),
                  false_final_chunk_rejected=True,
                  tail_rejection_log_sha256=digest(rejected_tail),
                  large_preparation_lean_resource_certificate=False,
                  complete_paper_resource_theorems=0,
                  inputs_unchanged_during_verification=True,
                  consistency_checker_sha256=digest(DEST / 'audit_consistency.py'),
                  fidelity_controls=fidelity_controls,
                  scope='Exact primitive source expansion, machine binding and authored budget; '
                        'source linkage is not resource admission or quantum correctness.')
    (DEST / 'SOURCE_IMPORT_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n',
                                                 encoding='utf-8')
    print('PASS: complete source expansion, 48 clean checks including a separate import; '
          'large resource admission remains open.')


if __name__ == '__main__':
    main()
