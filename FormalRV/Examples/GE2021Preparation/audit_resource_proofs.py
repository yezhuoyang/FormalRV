"""Reimport resource proofs independently; distinguish observations from complete admission."""
import argparse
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
    parser = argparse.ArgumentParser()
    parser.add_argument('--services', action='store_true', help='Require the large service proofs too.')
    parser.add_argument('--local-admission', action='store_true',
                        help='Require full-trace support, factory and declaration checks too.')
    args = parser.parse_args()
    candidate_files = [DEST / 'WorkCandidates.lean', DEST / 'ServiceCandidates.lean',
                       DEST / 'generate_work_candidates.py', DEST / 'generate_service_candidates.py']
    candidate_files += sorted((DEST / 'ServiceProfiles').glob('*.json'))
    watched = [DEST / name for name in ['input.sysprog', 'input.machine', 'SOURCE_IMPORT_AUDIT.json',
               'RESOURCE_AUDIT.json', 'CHUNK_VM_AUDIT.json', 'chunk_linear.sysprog',
               'chunk_overlap.sysprog', 'chunk_linear.profiles.json', 'chunk_overlap.profiles.json',
               'audit_consistency.py']]
    stable = snapshot(watched + candidate_files + [Path(__file__)])
    entries = [(module_path('FormalRV.QParamSpecSys', 'OperationListFold'),
                'OperationListFold-build.log', 5),
               (module_path('FormalRV.QParamSpecSys', 'ServiceSweepChunks'),
                'ServiceSweepChunks-build.log', 7)]
    entries += [(f'FormalRV/Examples/GE2021Preparation/{module}', log, count) for module, log, count in [
        ('FoldControls', 'ge2021-fold-controls.log', 6),
        ('ChunkInputs', 'ge2021-chunk-inputs.log', 18),
        ('ChunkBounds', 'ge2021-chunk-bounds.log', 7),
        ('SweepControls', 'ge2021-sweep-controls.log', 7),
        ('ReleaseFloor', 'ge2021-release-floor.log', 3),
        ('Work', 'ge2021-work.log', 1),
        ('Timing', 'ge2021-timing.log', 3),
        ('LowerBounds', 'ge2021-lower-bounds.log', 3),
        ('SchedulingGap', 'ge2021-scheduling-gap.log', 2),
    ]]
    if args.services:
        for axis in ['Gates', 'Factories', 'Decoders', 'Classical', 'Routing', 'Ancilla']:
            entries.append((f'FormalRV/Examples/GE2021Preparation/Service{axis}',
                            f'ge2021-service-{axis.lower()}.log', 1))
        entries.append(('FormalRV/Examples/GE2021Preparation/Services', 'ge2021-services.log', 2))
    if args.local_admission:
        entries.append(('FormalRV/Examples/GE2021Preparation/LocalAdmission',
                        'ge2021-local-admission.log', 8))
    modules, names, export_notices = {}, [], {}
    for module, log_name, count in entries:
        source = ROOT / f'{module}.lean'
        artifact = ROOT / '.lake/build/lib/lean' / f'{module}.olean'
        log = SCRATCH / log_name
        declarations = checked(log)
        assert len(declarations) == count, (module, declarations)
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns, module
        assert all(len(line) <= 100 for line in source.read_text(encoding='utf-8').splitlines()), module
        log_text = log.read_text(encoding='utf-8-sig')
        if 'PANIC' in log_text:
            # Lean's optional premise-suggestion statistics have a separate, hard-coded
            # heartbeat limit on export. Never accept a different panic under this exception.
            panics = [line for line in log_text.splitlines() if 'PANIC' in line]
            assert all('Lean.LibrarySuggestions.SymbolFrequency' in line and
                       'maximum number of heartbeats' in line for line in panics), panics
            export_notices[module] = 'Premise-suggestion statistics timed out; fresh import required.'
        names.extend(declarations)
        modules[module] = dict(source_sha256=digest(source), artifact_sha256=digest(artifact),
                               log_sha256=digest(log), clean_declarations=count)
        stable.update({source: modules[module]['source_sha256'],
                       artifact: modules[module]['artifact_sha256'],
                       log: modules[module]['log_sha256']})
    expected_count = 62 + 8 * int(args.services) + 8 * int(args.local_admission)
    assert len(names) == len(set(names)) == expected_count
    source_audit = json.loads((DEST / 'SOURCE_IMPORT_AUDIT.json').read_text(encoding='utf-8'))
    assert source_audit['input_sysprog_sha256'] == digest(DEST / 'input.sysprog')
    assert source_audit['status'] == 'COMPLETE_SOURCE_EXPANSION_PROVED_RESOURCE_ADMISSION_OPEN'
    for module, record in source_audit['modules'].items():
        assert digest(ROOT / f'{module}.lean') == record['source_sha256'], module
        artifact = ROOT / '.lake/build/lib/lean' / f'{module}.olean'
        assert digest(artifact) == record['artifact_sha256'], module
        stable[ROOT / f'{module}.lean'] = record['source_sha256']
        stable[artifact] = record['artifact_sha256']
    vm = json.loads((DEST / 'RESOURCE_AUDIT.json').read_text(encoding='utf-8'))
    assert vm['status'] == 'PASS' and vm['machine_baseline_unchanged']
    for path, expected in vm['source_sha256'].items():
        assert digest(ROOT / path) == expected, path
        stable[ROOT / path] = expected
    chunks = json.loads((DEST / 'CHUNK_VM_AUDIT.json').read_text(encoding='utf-8'))
    assert chunks['status'] == 'PASS'
    for name, observation in chunks['observations'].items():
        assert digest(DEST / f'{name}.sysprog') == observation['sha256']
        assert digest(DEST / f'{name}.profiles.json') == observation['profile_sha256']
    controls = {}
    for module, log_name in [
        ('OperationFoldRejectFalse', 'operation-fold-reject-false.log'),
        ('OperationFoldRejectCandidate', 'operation-fold-reject-candidate.log'),
        ('ServiceChunksRejectBoundary', 'service-chunks-reject-boundary.log'),
        ('ServiceChunksRejectCursor', 'service-chunks-reject-cursor.log'),
        ('ServiceChunksRejectProfile', 'service-chunks-reject-profile.log'),
        ('LocalAdmissionRejectBounds', 'local-admission-reject-bounds.log'),
    ]:
        log = SCRATCH / log_name
        text = log.read_text(encoding='utf-8-sig')
        assert text.rstrip().endswith('ExitCode=1') and '(kernel) declaration type mismatch' in text
        assert not (SCRATCH / f'{module}.olean').exists(), module
        controls[module] = dict(source_sha256=digest(SCRATCH / f'{module}.lean'),
                                log_sha256=digest(log))
    imported = SCRATCH / 'GE2021ResourceProofImport.lean'
    imports = [module.replace('/', '.') for module, _, _ in entries]
    imported.write_text('\n'.join('import ' + name for name in imports) + '\n\n' +
                        '\n'.join('#verify_clean ' + name for name in names) + '\n', encoding='utf-8')
    import_log = SCRATCH / 'ge2021-resource-independent-import.log'
    with import_log.open('w', encoding='utf-8') as output:
        result = subprocess.run(['lake', 'env', 'lean', '--tstack=262144', '-M10000', '--run',
                                 'scripts/lean_worker_frontend.lean', str(imported.relative_to(ROOT)),
                                 str(imported.with_suffix('.olean').relative_to(ROOT))],
                                cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS='1'),
                                stdout=output, stderr=subprocess.STDOUT, timeout=1200)
        output.write(f'\nExitCode={result.returncode}\n')
    assert result.returncode == 0 and checked(import_log) == names, import_log
    assert 'PANIC' not in import_log.read_text(encoding='utf-8-sig'), import_log
    require_unchanged(stable)
    report = dict(status='RESOURCE_COMPONENT_PROOFS_CHECKED_COMPLETE_ADMISSION_OPEN',
                  checked_at=datetime.now(timezone.utc).isoformat(), modules=modules,
                  clean_declarations=len(names), clean_check_invocations=2 * len(names),
                  export_metadata_notices=export_notices, rejected_controls=controls,
                  input_sysprog_sha256=digest(DEST / 'input.sysprog'),
                  source_import_audit_sha256=digest(DEST / 'SOURCE_IMPORT_AUDIT.json'),
                  independent_import_sha256=digest(imported), import_log_sha256=digest(import_log),
                  candidates_sha256={str(p.relative_to(ROOT)): digest(p) for p in candidate_files},
                  resource_vm_audit_sha256=digest(DEST / 'RESOURCE_AUDIT.json'),
                  chunk_vm_audit_sha256=digest(DEST / 'CHUNK_VM_AUDIT.json'),
                  driver_sha256=digest(Path(__file__)),
                  inputs_unchanged_during_verification=True,
                  consistency_checker_sha256=digest(DEST / 'audit_consistency.py'),
                  large_preparation=dict(instructions=166868, qubit_lower_bound=729,
                                         time_lower_bound_ns=9743500, completion_ns=9813580,
                                         exact_service_work_proved=True,
                                         service_capacities_proved=args.services,
                                         local_admission_checks_proved=args.local_admission,
                                         completion_minus_work_floor_ns=70080,
                                         completion_ratio_upper_numerator=10072,
                                         completion_ratio_upper_denominator=10000,
                                         admitted_witness_proved=False,
                                         lifetime_and_protocol_certificate=False),
                  complete_small_text_certificates=2, complete_paper_resource_theorems=0,
                  scope='Canonical resource observations and schedule-independent lower bounds; '
                        'no complete large-program admission or paper theorem is claimed.')
    (DEST / 'RESOURCE_PROOF_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {2 * len(names)} clean checks including independent import; '
          'large complete admission remains open.')


if __name__ == '__main__':
    main()
