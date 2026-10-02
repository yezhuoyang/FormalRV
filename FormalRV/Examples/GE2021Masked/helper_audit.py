"""Bind scoped helper-proof reuse to the separately audited complete masked caller."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import ProofInputs, digest


def main():
    started = time.monotonic()
    catalog = HERE / 'helper_inputs.json'
    manifest = HERE / 'helper_proofs.json'
    previous = HERE / 'HELPER_PROOF_AUDIT.json'
    proof = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')),
                        previous if previous.exists() else
                        HERE.parent / 'GE2021PreparationShared/EXECUTION_AUDIT.json')
    for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
        proof.checked(module, ROOT / log)
    evidence_paths = [HERE / name for name in ['COMPILATION_AUDIT.json',
        'INTERFACE_CONTROLS.json', 'HELPER_BINDINGS.json', 'PREPARATION_BINDING.json']]
    compiled, controls, bindings, preparations = [json.loads(path.read_text(encoding='utf-8'))
                                                 for path in evidence_paths]
    actual_hash = digest(HERE / 'cPrepMasked.sysprog')
    for evidence in [compiled, controls, bindings, preparations]:
        assert evidence['status'] == 'PASS'
        assert evidence['compiled_source_sha256'] == actual_hash
        for name, expected in evidence.get('inputs_sha256', {}).items():
            assert digest(ROOT / name) == expected, ('stale evidence', name)
            proof.watched.add(ROOT / name)
    saved_helpers = HERE.parent / 'GE2021PreparationShared/input.sysprog'
    assert bindings['saved_source_sha256'] == digest(saved_helpers)
    proof.watched.add(saved_helpers)
    assert len(preparations['preparations']) == 3
    assert all(item['completion_ns'] - item['entry_ns'] == 11396320
               for item in preparations['preparations'])
    assert compiled['vm']['missing_public_interfaces'] == ['cPrepMasked']
    assert compiled['dynamic_calls'] == 730
    proof.watched.update([Path(__file__), catalog, manifest, *evidence_paths,
                          HERE / 'helper_bindings.py', HERE / 'interface_controls.py',
                          HERE / 'preparation_binding.py'])
    before = proof.snapshot()
    clean = proof.independent_import(ROOT / 'compiler/_scratch/resource-review/masked-helper-import.lean')
    assert before == proof.snapshot(), 'helper proof inputs changed during import'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Exact scoped import of both extraction helpers; reused complete ancilla-helper '
              'public resource certificate at arbitrary disjoint bases, entry times and '
              'caller-local argument expressions. '
              'The separate full VM audit validates the enclosing source at one active bit.',
        full_GE2021_resource_theorem=False, complete_cPrepMasked_lean_certificate=False,
        complete_ancilla_helper_public_certificate=True,
        arbitrary_caller_local_arguments=True,
        preparation_comparison_scope='Three finite-witness execution comparisons; '
                                     'not parametric Lean source-binding proofs',
        matched_preparation_regions=3,
        compiled_source_sha256=actual_hash, clean_checks=clean, proofs=proof.modules,
        inputs_sha256=before, elapsed_seconds=round(time.monotonic() - started, 3))
    (HERE / 'HELPER_PROOF_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n',
                                                encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'clean_checks', 'elapsed_seconds']}))


if __name__ == '__main__':
    main()
