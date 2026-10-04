"""Audit actual maintenance frames with live caller ancillas and pending caller records.

The emitted maintenance loops and extraction gadget are unchanged. Preparation and a
short control suffix create/close one pending caller record per iteration. This fixture
tests a component interface; it is not the full readout or Shor program certificate.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import re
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
    surgery = next(i for i, line in enumerate(lines) if '<= rv_s <' in line)
    maintenance = next(i for i, line in enumerate(lines) if '<= rv_maint_patch <' in line)
    finalization = next(i for i, line in enumerate(lines) if 'input_ns=102375 ns' in line)
    prefix = '\n'.join(lines[:surgery])+'\n'
    prefix += ('    @3240 ns measure basis=Z '
               'ancilla[rv_pabase+i*(dataBlocks*19656+19711)] '
               '-> syndrome[rv_synbase+i]\n')
    body = '\n'.join(lines[maintenance:finalization])+'\n'
    clock = lines[finalization].split(' ns ', 1)[0]
    suffix = (clock+' ns syndrome[rv_synbase+i] -> decode_syndrome rounds=1\n' +
              clock+' +12000 ns release_ancilla count=55 '
              'ancilla[rv_pabase+i*(dataBlocks*19656+19711):'
              'rv_pabase+i*(dataBlocks*19656+19711)+54]\n')
    return head+'\ngadget readout['+prefix+body+suffix+'\nprogram['+program


def check():
    report = dict(positive={}, rejected={}, full_readout_resource_proved=False)
    with tempfile.TemporaryDirectory(prefix='ge2021-maintenance-transport-') as directory:
        def run(label, text):
            path = Path(directory)/(label+'.sysprog')
            path.write_text(text, encoding='utf-8')
            return execute(parse_source(path), max_ops=1000000)

        base = fixture()
        print('VM: actual maintenance in all three caller frames', flush=True)
        result = run('three_actual_frames', base)
        observed = tuple(result[k] for k in ('operations', 'peak_qubits', 'final_time_ns'))
        # Each iteration: 2*27*6084 extraction instructions, 18 decoders,
        # 9 preparation instructions and 3 control instructions.
        assert observed == (985698, 2871, 107012270), observed
        assert result['reserved_until_ns'] == 116787945
        report['positive']['three_actual_frames'] = {k: result[k] for k in
            ('operations', 'peak_qubits', 'final_time_ns', 'service_peaks', 'reserved_until_ns')}
        first, count = re.subn(r'(?m)^  for 0 <= i < .*? every (.*):$',
                              r'  for 0 <= i < 1 every \1:', base)
        assert count == 1
        pending = re.sub(r'(?m)^    @.*syndrome\[rv_synbase\+i\] -> decode_syndrome rounds=1\n',
                         '', first)
        alias = first.replace(
            'rv_maint_patch*19656 + (rv_maint_decode*3 + rv_maint_round)*728 + 19711',
            '(rv_maint_decode*3 + rv_maint_round)*728')
        assert pending != first and alias != first
        for label, text, expected in [
            ('caller_syndrome_left_pending', pending, 'PENDING_SYNDROME'),
            ('live_caller_ancilla_reallocated', alias, 'DOUBLE_ALLOCATION'),
        ]:
            print('VM refusal: '+label, flush=True)
            try:
                run(label, text)
            except VMError as error:
                assert error.info['code'] == expected, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError('invalid maintenance interface accepted: '+label)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proofs', action='store_true')
    parser.add_argument('--saved-vm-controls', type=Path)
    args = parser.parse_args()
    from scripts.system_resource_audit import ProofInputs, digest
    vm_paths = [Path(__file__), HERE/'readout.sysprog', HERE/'audit_readout_services.py',
                *(ROOT/'ftq_vm').glob('*.py')]
    hashes = {str(p.relative_to(ROOT)): digest(p) for p in vm_paths}
    started = time.perf_counter()
    if args.saved_vm_controls:
        saved = json.loads(args.saved_vm_controls.read_text(encoding='utf-8'))
        assert saved['status'] == 'PASS' and saved['vm_input_sha256'] == hashes
        report = saved['vm_controls']
    else:
        report = check()
        saved = dict(status='PASS', vm_controls=report, vm_input_sha256=hashes,
                     elapsed_seconds=round(time.perf_counter()-started, 3))
        (ROOT/'compiler/_scratch/resource-review/maintenance-transport-vm.json').write_text(
            json.dumps(saved, indent=2)+'\n', encoding='utf-8')
    if not args.proofs:
        print(json.dumps(saved, indent=2))
        return
    manifest, data_manifest = HERE/'proofs.json', HERE/'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    modules = ['FormalRV.QParamSpecSys.CallExecution.ReadyPortTiming']+[
        'FormalRV.Examples.GE2021Readout.'+name for name in [
            'CallerMaintenanceGeometry', 'ResidentMaintenanceAt',
            'CallerMaintenanceExecution', 'CallerMaintenanceChain']]
    for module in modules:
        inputs.checked(module, ROOT/logs[module])
    for declaration, path in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', HERE/'readout.sysprog'),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent/'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent/'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, path)
    inputs.watched.update([*vm_paths, manifest, data_manifest])
    if args.saved_vm_controls:
        inputs.watched.add(args.saved_vm_controls.resolve())
    before = inputs.snapshot()
    assert hashes == {str(p.relative_to(ROOT)): digest(p) for p in vm_paths}
    started = time.perf_counter()
    checks = inputs.independent_import(
        ROOT/'compiler/_scratch/resource-review/GE2021MaintenanceTransportImport.lean')
    seconds = round(time.perf_counter()-started, 3)
    after = inputs.snapshot()
    assert before == after, 'proof or audit inputs changed during audit'
    report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='actual prefix/maintenance composition; retained ports and record history',
        complete_paper_resource_certificates=0, clean_check_invocations=checks,
        fresh_proof_import_seconds=seconds, proofs=inputs.modules, watched_sha256=after)
    (HERE/'MAINTENANCE_TRANSPORT_AUDIT.json').write_text(
        json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'clean_check_invocations',
        'fresh_proof_import_seconds']}, indent=2))


if __name__ == '__main__':
    main()
