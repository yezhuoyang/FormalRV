"""Rebuild and independently import the small text-linked program-budget certificate."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from FormalRV.Examples.AncillaPreparation.audit_proofs import build, checked, digest


def main():
    scratch = ROOT / 'compiler/_scratch/resource-review'
    scratch.mkdir(parents=True, exist_ok=True)
    source = DEST / 'Budget.lean'
    artifact = ROOT / '.lake/build/lib/lean/FormalRV/Examples/GE2021Preparation/Budget.olean'
    log = scratch / 'ge2021-preparation-budget-proof.log'
    build(source, artifact, log)
    names = checked(log)
    assert len(set(names)) == len(names) == 11
    imported = scratch / 'GE2021BudgetImport.lean'
    imported.write_text('import FormalRV.Examples.GE2021Preparation.Budget\n\n' +
                        '\n'.join('#verify_clean ' + name for name in names) + '\n',
                        encoding='utf-8')
    import_log = scratch / 'ge2021-preparation-budget-import.log'
    build(imported, imported.with_suffix('.olean'), import_log)
    assert checked(import_log) == names
    vm = json.loads((DEST / 'VM_AUDIT.json').read_text(encoding='utf-8'))
    assert vm['status'] == 'PASS' and vm['large_lean_resource_certificate'] is False
    for path, expected in vm['source_sha256'].items():
        assert digest(ROOT / path) == expected, path
    report = dict(status='SMALL_BUDGET_PROGRAM_PROVED', checked_at=datetime.now(timezone.utc).isoformat(),
                  source_sha256=digest(source), artifact_sha256=digest(artifact),
                  proof_log_sha256=digest(log), independent_import_sha256=digest(imported),
                  independent_log_sha256=digest(import_log), driver_sha256=digest(Path(__file__)),
                  vm_audit_sha256=digest(DEST / 'VM_AUDIT.json'), clean_check_invocations=22,
                  upper=dict(qubits=1, time_ns=1320), lower=dict(qubits=1, time_ns=400),
                  large_preparation_lean_certificate=False, complete_paper_resource_theorems=0)
    (DEST / 'LEAN_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: 22 clean checks for the actual small program-budget output; '
          'large preparation resource certificate remains open.')


if __name__ == '__main__':
    main()
