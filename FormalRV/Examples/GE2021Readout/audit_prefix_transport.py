"""Audit all three actual prefix frames and retained record histories.

The real prefix loops and extraction gadget are copied unchanged. A short control suffix
decodes their output and releases their 55 returned ancillas; maintenance is outside this
fixture. These component checks are not a full readout or Shor resource certificate.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from ftq_vm.sysprog import VMError, execute, parse_source
from FormalRV.Examples.GE2021Readout.audit_readout_services import refined


def fixture():
    source = refined(read_program(HERE/'readout.sysprog').replace('\r\n', '\n'))
    head, program = source.split('\nprogram[', 1)
    head, readout = head.split('\ngadget readout[', 1)
    lines = readout.splitlines()
    boundary = next(i for i, line in enumerate(lines) if '<= rv_maint_patch <' in line)
    prefix = '\n'.join(lines[:boundary]) + '\n'
    # 19,656 bits / 192 bits/us = 102,375 ns, then 12,000 ns decoder latency.
    # The 54 classical records fit in the next 12,000 ns decoder interval.
    suffix = (
        '    @9820440 ns syndrome[rv_synbase+i*19656:rv_synbase+i*19656+19655] '
        '-> decode_syndrome rounds=27 input_ns=102375 ns\n'
        '    @9934815 ns c[rv_recbase+i*54:rv_recbase+i*54+53] '
        '-> decode_syndrome rounds=27\n'
        '    @9946815 ns release_ancilla count=55 '
        'ancilla[rv_pabase+i*(dataBlocks*19656+19711):'
        'rv_pabase+i*(dataBlocks*19656+19711)+54]\n')
    return head+'\ngadget readout['+prefix+suffix+'\nprogram['+program


def check():
    report = dict(positive={}, rejected={}, full_readout_resource_proved=False)
    with tempfile.TemporaryDirectory(prefix='ge2021-prefix-transport-') as directory:
        def run(label, content):
            path = Path(directory)/(label+'.sysprog')
            path.write_text(content, encoding='utf-8')
            return execute(parse_source(path), max_ops=600000)

        base = fixture()
        result = run('three_actual_frames', base)
        observed = tuple(result[k] for k in ('operations', 'peak_qubits', 'final_time_ns'))
        assert observed == (495837, 2871, 87805445), observed
        report['positive']['three_actual_frames'] = {k: result[k] for k in
            ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks', 'reserved_until_ns')}
        # Alias only the caller record frame, keeping separate physical allocations.
        classical_alias = base.replace('rv_recbase + i*54', 'rv_recbase')
        syndrome_alias = base.replace('rv_synbase + i*19656 + rv_r*728',
                                      'rv_synbase + rv_r*728')
        live_alias = base.replace('rv_r*728 + 55, rv_synbase', 'rv_r*728 + 54, rv_synbase')
        assert all(text != base for text in (classical_alias, syndrome_alias, live_alias))
        for label, text, expected in [
            ('prior_classical_overwritten', classical_alias, 'RECORD_OVERWRITE'),
            ('prior_syndrome_overwritten', syndrome_alias, 'RECORD_OVERWRITE'),
            ('live_surgery_ancilla_reallocated', live_alias, 'DOUBLE_ALLOCATION'),
        ]:
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == expected, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError('invalid caller frame accepted: '+label)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proofs', action='store_true')
    parser.add_argument('--saved-vm-controls', type=Path)
    args = parser.parse_args()
    if not args.proofs:
        assert args.saved_vm_controls is None
        print(json.dumps(check(), indent=2))
        return
    from scripts.system_resource_audit import ProofInputs, digest
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    modules = ['FormalRV.QParamSpecSys.CallExecution.ReadyCallTransport'] + [
        'FormalRV.Examples.GE2021Readout.'+name for name in [
            'CallerPrefixNormalization', 'CallerPrefixExecution', 'CallerPrefixInstances']]
    for module in modules:
        inputs.checked(module, ROOT/logs[module])
    for declaration, path in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', HERE/'readout.sysprog'),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent/'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent/'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, path)
    vm_paths = [Path(__file__), HERE/'readout.sysprog', HERE/'audit_readout_services.py',
                *(ROOT/'ftq_vm').glob('*.py')]
    inputs.watched.update([*vm_paths, manifest, data_manifest])
    if args.saved_vm_controls:
        inputs.watched.add(args.saved_vm_controls.resolve())
    before = inputs.snapshot()
    if args.saved_vm_controls:
        saved = json.loads(args.saved_vm_controls.read_text(encoding='utf-8'))
        assert saved['status'] == 'PASS'
        assert saved['vm_input_sha256'] == {str(p.relative_to(ROOT)): digest(p) for p in vm_paths}
        report = saved['vm_controls']
    else:
        started = time.perf_counter()
        report = check()
        seconds = round(time.perf_counter()-started, 3)
        snapshot = dict(status='PASS', vm_controls=report, elapsed_seconds=seconds,
                        vm_input_sha256={str(p.relative_to(ROOT)): digest(p) for p in vm_paths})
        (ROOT/'compiler/_scratch/resource-review/prefix-transport-vm.json').write_text(
            json.dumps(snapshot, indent=2)+'\n', encoding='utf-8')
    started = time.perf_counter()
    count = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021PrefixTransportImport.lean')
    seconds = round(time.perf_counter()-started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit inputs changed during the audit'
    report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='actual prefix relocation, returned allocations and exact retained record history',
        complete_paper_resource_certificates=0, clean_check_invocations=count,
        fresh_proof_import_seconds=seconds, proofs=inputs.modules, watched_sha256=after)
    (HERE/'PREFIX_TRANSPORT_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n',
                                                 encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'clean_check_invocations',
        'fresh_proof_import_seconds']}, indent=2))


if __name__ == '__main__':
    main()
