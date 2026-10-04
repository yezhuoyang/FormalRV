"""Audit the compositional family proofs and an independent Lean import."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.lean_modules import module_path
DEST = Path(__file__).resolve().parent
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
MODULES = [
    (module_path('FormalRV.QParamSpecSys', 'ClosedFamilyResources'), 'closed-family-resources', 2),
    (module_path('FormalRV.QParamSpecSys', 'StreamingBatchTotals'), 'streaming-batch-totals', 4),
    ('FormalRV/Examples/StreamingMaintenance/LocalBatches', 'streaming-local-batches', 7),
    ('FormalRV/Examples/StreamingMaintenance/FamilyResources', 'streaming-family-resources', 10),
    ('FormalRV/Examples/StreamingMaintenance/FamilyBounds', 'streaming-family-bounds', 10),
    ('FormalRV/Examples/StreamingMaintenance/FamilySSA', 'streaming-family-ssa', 5),
    (module_path('FormalRV.QParamSpecSys', 'PayloadNormalization'), 'payload-normalization', 21),
    (module_path('FormalRV.QParamSpecSys', 'EvaluatedTrace'), 'evaluated-trace', 12),
    ('FormalRV/Examples/StreamingMaintenance/SourceExpansion', 'streaming-source-expansion', 7),
    ('FormalRV/Examples/StreamingMaintenance/SourceAgreement', 'streaming-source-agreement', 3),
    ('FormalRV/Examples/StreamingMaintenance/SourceResources', 'streaming-source-resources', 8)]
IMPORT = SCRATCH / 'StreamingFamilyImport.lean'


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def checked(path):
    text = path.read_text(encoding='utf-8-sig')
    assert text.rstrip().endswith('ExitCode=0'), path
    assert 'REJECTS' not in text and 'sorryAx' not in text, path
    return re.findall(r'verifier ACCEPTS `([^`]+)`', text)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--prepare', action='store_true')
    args = parser.parse_args()
    names, artifacts = [], {}
    for module, label, expected in MODULES:
        source = ROOT / (module + '.lean')
        artifact = ROOT / '.lake/build/lib/lean' / (module + '.olean')
        log = SCRATCH / (label + '.log')
        declarations = checked(log)
        assert len(declarations) == expected, (module, len(declarations), expected)
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns, module
        text = source.read_text(encoding='utf-8')
        assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', text), module
        assert all(len(line) <= 100 for line in text.splitlines()), module
        names.extend(declarations)
        artifacts[module] = dict(source_sha256=digest(source), artifact_sha256=digest(artifact),
                                 log_sha256=digest(log), clean_checks=expected)
    assert len(names) == len(set(names))
    if args.prepare:
        text = '\n'.join('import ' + module.replace('/', '.') for module, _, _ in MODULES)
        text += '\n\n' + '\n'.join('#verify_clean ' + name for name in names) + '\n'
        IMPORT.write_text(text, encoding='utf-8')
        print('Prepared', len(names), 'independent clean checks.')
        return
    independent = checked(SCRATCH / 'streaming-family-import.log')
    assert independent == names
    assert IMPORT.with_suffix('.olean').stat().st_mtime_ns >= IMPORT.stat().st_mtime_ns
    vm = json.loads((DEST / 'FAMILY_VM_AUDIT.json').read_text(encoding='utf-8'))
    baseline = json.loads((DEST / 'VM_AUDIT.json').read_text(encoding='utf-8'))
    for report in (vm, baseline):
        assert report['status'] == 'PASS'
        for path, expected in report['source_sha256'].items():
            assert digest(ROOT / path) == expected, path
    assert len(vm['instances']) == 106
    assert len(baseline['instances']) == 93 and len(baseline['rejection_controls']) == 16
    result = dict(
        checked_at=datetime.now(timezone.utc).isoformat(),
        status='ALL_COUNT_PARSED_SOURCE_RESOURCES_BOUNDS_AND_SSA',
        artifacts=artifacts, distinct_checked_declarations=len(names),
        clean_check_invocations=len(names) + len(independent),
        independent_import_checks=len(independent),
        import_source_sha256=digest(IMPORT), import_artifact_sha256=digest(IMPORT.with_suffix('.olean')),
        vm_sha256=digest(DEST / 'FAMILY_VM_AUDIT.json'),
        compiler_vm_sha256=digest(DEST / 'VM_AUDIT.json'),
        sources={str(p.relative_to(ROOT)): digest(p) for p in (Path(__file__), DEST / 'README.md')},
        scope=dict(local_batches_from_actual_compiler_outputs=6,
                   all_count_canonical_physical_resource_composition=True,
                   all_six_canonical_machine_service_axes=True,
                   actual_machine_header_binding=True,
                   written_parametric_upper_and_lower_bounds=True,
                   all_count_historical_ssa_for_composed_trace=True,
                   billion_round_instantiation_without_expanding_trace=True,
                   full_parsed_nested_source_expansion_for_all_counts=True,
                   evaluated_whole_instruction_agreement_for_all_counts=True,
                   all_count_parsed_source_resource_bounds_and_ssa=True,
                   actual_declared_data_width_and_gadget_table=True,
                   continuous_whole_program_maintenance_coverage=False,
                   arbitrary_scheduler_deadline_preservation=False,
                   universal_executable_compiler_quantum_correctness=False,
                   complete_paper_resource_proofs=0))
    target = DEST / 'FAMILY_PROOF_AUDIT.json'
    target.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    aggregate_path = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/SCALABILITY_AUDIT.json'
    before = aggregate_path.read_bytes()
    aggregate = json.loads(before)
    aggregate['streaming_maintenance_family'] = dict(
        artifact=str(target.relative_to(ROOT)), sha256=digest(target), status=result['status'],
        independent_clean_checks=len(independent), total_clean_checks=result['clean_check_invocations'],
        full_expansion_vm_comparisons=len(vm['instances']),
        largest_vm_instruction_count=max(x['instructions'] for x in vm['instances']),
        full_parsed_nested_source_proof=True, universal_compiler_correctness=False)
    assert aggregate_path.read_bytes() == before, 'another process updated the audit aggregate'
    aggregate_path.write_text(json.dumps(aggregate, indent=2) + '\n', encoding='utf-8')
    print('PASS:', result['clean_check_invocations'], 'clean checks;', len(vm['instances']),
          'full expansion comparisons;', len(baseline['rejection_controls']), 'rejected controls.')


if __name__ == '__main__':
    main()
