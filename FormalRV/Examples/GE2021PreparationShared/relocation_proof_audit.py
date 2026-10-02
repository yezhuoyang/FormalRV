"""Join fresh kernel checks with an unchanged, completed independent VM audit.

This gate avoids replaying all negative simulations when only a Lean proof changes.
Every input frozen by the VM audit must still match, including its audit driver.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import ProofInputs, digest


def main(reuse_audit):
    started = time.monotonic()
    output = HERE / 'RELOCATION_AUDIT.json'
    report = {'status': 'RUNNING', 'full_GE2021_resource_theorem': False,
        'parametric_wrapper_expansion_proved': False}
    try:
        vm_path = HERE / 'RELOCATION_VM_AUDIT.json'
        vm = json.loads(vm_path.read_text(encoding='utf-8'))
        assert vm['status'] == 'PASS' and len(vm['negative_controls']) == 11
        assert not vm['full_GE2021_resource_theorem']
        assert not vm['parametric_wrapper_expansion_proved']
        assert not vm['relocated_implementation_contract_proved']
        for path, expected in vm['inputs_sha256'].items():
            assert digest(ROOT / path) == expected, ('stale VM audit', path)
        catalog, manifest = HERE / 'relocation_inputs.json', HERE / 'relocation_proofs.json'
        proofs = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')), reuse_audit)
        for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
            proofs.checked(module, ROOT / log)
        required = {
            'RetainedRelocation.memory', 'RetainedRelocation.protocol',
            'RetainedRelocation.routing', 'RetainedRelocation.ssa',
            'RetainedRelocation.machine_admission', 'RetainedRelocation.every_schedule',
            'RetainedRelocation.realized_bounds', 'RetainedRelocation.routing_capacity_floor',
            'RelocationInput.exact_body', 'RelocationInput.public_interface',
        }
        names = {name for values in proofs.modules.values() for name in values}
        assert {'FormalRV.Examples.GE2021PreparationShared.' + name for name in required} <= names
        for module, filename in (('Input', 'input.sysprog'), ('RetainedInput', 'retained.sysprog'),
                                 ('RelocationInput', 'relocated.sysprog')):
            proofs.bind_text(f'FormalRV.Examples.GE2021PreparationShared.{module}.resource_source_text',
                             f'FormalRV/Examples/GE2021PreparationShared/{filename}')
        proofs.watched.update(ROOT / path for path in vm['inputs_sha256'])
        proofs.watched.update([Path(__file__), vm_path, catalog, manifest])
        before = proofs.snapshot()
        clean = proofs.independent_import(ROOT / 'compiler/_scratch/resource-review/relocation-import.lean')
        assert before == proofs.snapshot(), 'audit inputs changed during kernel checking'
        report = dict(vm)
        report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
            relocated_implementation_contract_proved=True,
            vm_audit_reused='RELOCATION_VM_AUDIT.json (all input hashes unchanged)',
            clean_checks=clean, checked_declarations=len(names), proofs=proofs.modules,
            inputs_sha256=before, elapsed_seconds=round(time.monotonic()-started, 3))
        print(f'PASS: {len(names)} declarations, {clean} clean checks, unchanged VM audit', flush=True)
    except BaseException as error:
        report.update(status='FAIL', error=str(error))
        raise
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reuse-audit', type=Path)
    main(parser.parse_args().reuse_audit)
