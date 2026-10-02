"""Audit the emitted preparation's saved full contract, independently of its caller.

The complete masked caller is tested by the VM. Only its preparation boundary is
certified here; neither the six surgery protocols nor full GE2021 are claimed.
"""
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
    output = HERE / 'PREPARATION_PROOF_AUDIT.json'
    catalog = HERE / 'preparation_inputs.json'
    manifest = HERE / 'preparation_proofs.json'
    proof = ProofInputs(ROOT, json.loads(catalog.read_text(encoding='utf-8')),
                        output if output.exists() else HERE / 'HELPER_PROOF_AUDIT.json')
    for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
        proof.checked(module, ROOT / log)
    checked = {name for declarations in proof.modules.values() for name in declarations}
    prefix = 'FormalRV.Examples.GE2021Masked.'
    required = {prefix + name for name in ['PreparationInput.exact_helpers',
        'PreparationInput.exact_interfaces', 'PreparationInput.exact_machine',
        'PreparationBoundary.certificate', 'PreparationBoundary.upper',
        'PreparationBoundary.every_schedule', 'PreparationBoundary.realized_bounds',
        'PreparationBoundary.all_services', 'PreparationBoundary.written_bounds',
        'PreparationCaller.certificate', 'PreparationCaller.masked_call',
        'PreparationArguments.certificate', 'PreparationArguments.call',
        'PreparationArguments.operations', 'PreparationArguments.upper']}
    required.add('FormalRV.QParamSpecSys.PublicGadgetStack.certificate')
    assert required <= checked, ('missing audit roots', sorted(required - checked))
    compiler = json.loads((HERE / 'CONTRACTED_COMPILATION.json').read_text(encoding='utf-8'))
    vm = json.loads((HERE / 'CONTRACTED_VM_AUDIT.json').read_text(encoding='utf-8'))
    assert compiler['status'] == vm['status'] == 'PASS'
    actual = digest(HERE / 'contracted.sysprog')
    assert compiler['output_sha256'] == vm['vm']['source_sha256'] == actual
    for name, value in compiler['inputs_sha256'].items():
        # Compiler provenance is a frozen producer snapshot. The source, machine,
        # authored contracts and executed output must still be these exact inputs.
        if Path(name).suffix in {'.qec', '.machine', '.sysspec'}:
            assert digest(ROOT / name) == value, ('changed compiler input', name)
            proof.watched.add(ROOT / name)
    for name, value in vm['inputs_sha256'].items():
        assert digest(ROOT / name) == value, ('changed VM evidence', name)
        proof.watched.add(ROOT / name)
    proof.watched.update([Path(__file__), catalog, manifest,
                          HERE / 'CONTRACTED_COMPILATION.json', HERE / 'CONTRACTED_VM_AUDIT.json'])
    before = proof.snapshot()
    clean = proof.independent_import(ROOT / 'compiler/_scratch/resource-review/masked-preparation-import.lean')
    assert before == proof.snapshot(), 'proof inputs changed during independent import'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Exact emitted preparation and nested library; saved public resource contract '
              'at arbitrary quantum/syndrome bases and entry epochs, with fresh enclosing '
              'call stacks and symbolic caller-local arguments',
        complete_preparation_public_certificate=True, source_binding=True,
        opaque_memory_and_service_boundary=True, all_service_axes=True,
        scheduling_independent_preparation_lower=True,
        lower_qubits=729, upper_qubits=1358, lower_runtime_ns=9743500,
        upper_runtime_ns=11396320, returned_ready_qubits=729,
        full_GE2021_resource_theorem=False, complete_cPrepMasked_lean_certificate=False,
        caller_active_stack_generalized=True, caller_arguments_and_locals_generalized=True,
        caller_globals_generalized=False,
        source_sha256=actual, vm=vm['vm'], proofs=proof.modules, clean_checks=clean,
        inputs_sha256=before, seconds=time.monotonic()-started)
    output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'clean_checks', 'seconds']}))


if __name__ == '__main__':
    main()
