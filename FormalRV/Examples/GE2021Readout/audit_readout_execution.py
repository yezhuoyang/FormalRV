"""Audit the source-linked physical certificate of the complete small readout.

The complete opaque-call certificate and the RSA-2048 paper theorem are separate.
Saved VM evidence is reusable only when its source, interpreter and generator match.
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
from ftq_vm.lean_modules import module_name
from ftq_vm.sysprog import execute, parse_source
from scripts.system_resource_audit import ProofInputs, digest


def vm_inputs():
    return [HERE/'readout.sysprog', Path(__file__), *(ROOT/'ftq_vm').glob('*.py')]


def observe():
    before = {str(path.relative_to(ROOT)): digest(path) for path in vm_inputs()}
    started = time.perf_counter()
    result = execute(parse_source(HERE/'readout.sysprog'), max_ops=1600000)
    assert result['status'] == 'PASS'
    assert tuple(result[k] for k in ('operations', 'peak_qubits', 'final_time_ns')) == (
        1481505, 2871, 107127345)
    assert result['reserved_peak_qubits'] == 2871
    assert result['reserved_until_ns'] == 116787945
    assert result['service_peaks'] == dict(factories=0, max_parallel_gates=12, decoders=1,
        classical_data_bandwidth=192, qubit_routing_bandwidth=12, ancilla_bandwidth=20)
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in vm_inputs()}
    return dict(status='PASS', seconds=round(time.perf_counter()-started, 3),
                result=result, watched_sha256=before)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vm-only', type=Path, metavar='OUTPUT')
    parser.add_argument('--saved-vm', type=Path)
    args = parser.parse_args()
    assert not (args.vm_only and args.saved_vm)
    if args.vm_only:
        observation = observe()
        args.vm_only.write_text(json.dumps(observation, indent=2)+'\n', encoding='utf-8')
        print(json.dumps(dict(status='PASS', vm_seconds=observation['seconds'])))
        return
    observed = observe() if args.saved_vm is None else json.loads(
        args.saved_vm.read_text(encoding='utf-8'))
    assert observed['status'] == 'PASS'
    for path in vm_inputs():
        assert observed['watched_sha256'][str(path.relative_to(ROOT))] == digest(path), path
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    modules = [module_name('FormalRV.QParamSpecSys', name) for name in [
        'ReadyReleaseExecution', 'ExecutionLoopInvariant', 'ProtocolRecordClosure',
        'StaticResourceContract']] + ['FormalRV.Examples.GE2021Readout.'+name for name in [
        'CallerFinalizationLifetime', 'CallerRecordBounds', 'CallerFinalizationProtocol',
        'CallerClosedIteration', 'CallerLoopRecords', 'ReadoutExecution', 'ReadoutStatic',
        'ReadoutResources']]
    for module in modules:
        inputs.checked(module, ROOT/logs[module])
    for declaration, path in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', HERE/'readout.sysprog'),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent/'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent/'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, path)
    # Retain the independent machine-axis refusal controls, checking every generating input.
    service_path = HERE/'READOUT_SERVICES_AUDIT.json'
    services = json.loads(service_path.read_text(encoding='utf-8'))
    assert services['status'] == 'PASS'
    service_inputs = [HERE/'readout.sysprog', HERE/'audit_readout_services.py',
                      *(ROOT/'ftq_vm').glob('*.py')]
    for path in service_inputs:
        assert services['watched_sha256'][str(path.relative_to(ROOT))] == digest(path), path
    assert set(services['rejected']) == {'gate_slots_11', 'decoder_slots_0',
        'classical_bandwidth_191', 'routing_bandwidth_11', 'ancilla_bandwidth_19',
        'physical_qubits_2870'}
    inputs.watched.update([*vm_inputs(), *service_inputs, service_path, manifest, data_manifest])
    if args.saved_vm:
        inputs.watched.add(args.saved_vm.resolve())
    before = inputs.snapshot()
    started = time.perf_counter()
    checks = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021ReadoutExecutionImport.lean')
    seconds = round(time.perf_counter()-started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit input changed during the audit'
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='source-linked whole small-readout physical resource certificate',
        whole_physical_execution_proved=True, source_opaque_call_admission_proved=False,
        complete_paper_resource_certificates=0, upper_qubits=2871, lower_qubits=2187,
        upper_runtime_ns=107127345, lower_runtime_ns=85536000,
        call_reservation_ns=116787945, primitive_latencies_fixed=True,
        capacity_changes_reuse_execution=True, clean_check_invocations=checks,
        fresh_proof_import_seconds=seconds, vm_seconds=observed['seconds'],
        reused_vm=args.saved_vm is not None, vm_result=observed['result'],
        machine_axis_refusals=services['rejected'], proofs=inputs.modules, watched_sha256=after)
    (HERE/'READOUT_EXECUTION_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n',
                                                 encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'clean_check_invocations',
        'fresh_proof_import_seconds', 'vm_seconds']}, indent=2))


if __name__ == '__main__':
    main()
