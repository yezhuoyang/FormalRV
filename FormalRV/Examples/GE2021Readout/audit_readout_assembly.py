"""Audit the actual readout caller, its loop geometry, and the source-linked lower bound.

This does not claim a full Lean upper resource certificate or a complete Shor proof.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.sysprog import VMError, execute, parse_source


def check(saved_vm=None):
    path = HERE / 'readout.sysprog'
    text = read_program(path).replace('\r\n', '\n')
    # Reuse is only for a VM run made separately during the same review. Match the exact
    # source bytes; the normal standalone audit always executes the complete file itself.
    result = execute(parse_source(path), max_ops=1600000) if saved_vm is None else saved_vm
    digest = hashlib.sha256(read_program_bytes(path)).hexdigest()
    assert result['status'] == 'PASS' and result['source_sha256'] == digest
    assert tuple(result[k] for k in ('operations', 'peak_qubits', 'final_time_ns',
                                     'reserved_until_ns')) == (
        1481505, 2871, 107127345, 116787945)
    # Manual work calculation: 3 readout bits * 3 patches * 27 extraction rounds.
    # Each extraction has 4,212,000 qubit/ns per us of routing work. Other work is omitted.
    work = 3 * 3 * 27 * 4212000
    assert work == 1023516000
    floor = (work + 12 - 1) // 12
    assert floor == 85293000 and floor <= result['final_time_ns']
    report = dict(positive={k: result[k] for k in ('operations', 'peak_qubits',
        'final_time_ns', 'reserved_until_ns', 'reserved_peak_qubits', 'service_peaks')},
        source_sha256=digest, extraction_routing_work=work,
        fixed_routing_lower_ns=floor, rejected={})

    # Restrict only the outer loop to its first trip for the refusal controls. Its source
    # arguments still include the real rv_synbase=59130; no local zero frame is substituted.
    first, changed = re.subn(r'(?m)^  for 0 <= i < .*? every (.*):$',
                             r'  for 0 <= i < 1 every \1:', text)
    assert changed == 1
    wrong_records = []
    for line in first.splitlines():
        if 'input_ns=102375 ns' in line:
            line, changed = re.subn(r'syndrome\[.*?\]', 'syndrome[0:19655]', line)
            assert changed == 1
        wrong_records.append(line)
    variants = {
        'wrong_caller_syndrome_base': ('\n'.join(wrong_records)+'\n', 'RECORD_NOT_READY'),
        'classical_bandwidth_191': (first.replace('classical_data_bandwidth: 192 bits/us',
            'classical_data_bandwidth: 191 bits/us'), 'SERVICE_CAPACITY'),
        'routing_latency_1501': (first.replace('transit=1500 ', 'transit=1501 ')
            .replace('route_latency_ns: 1500 ns', 'route_latency_ns: 1501 ns'), 'QUBIT_BUSY'),
    }
    with tempfile.TemporaryDirectory(prefix='ge2021-caller-audit-') as directory:
        for label, (source, expected) in variants.items():
            trial = Path(directory) / (label+'.sysprog')
            trial.write_text(source, encoding='utf-8')
            try:
                execute(parse_source(trial), max_ops=600000)
            except VMError as error:
                assert error.info['code'] == expected, (label, error.info)
                report['rejected'][label] = error.info
            else:
                raise AssertionError('invalid caller accepted: '+label)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proofs', action='store_true')
    parser.add_argument('--saved-vm', type=Path)
    args = parser.parse_args()
    saved = None if args.saved_vm is None else json.loads(args.saved_vm.read_text(encoding='utf-8'))
    if not args.proofs:
        print(json.dumps(check(saved), indent=2))
        return
    from scripts.system_resource_audit import ProofInputs
    manifest, data_manifest = HERE / 'proofs.json', HERE / 'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, json.loads(data_manifest.read_text(encoding='utf-8')))
    modules = ['FormalRV.QParamSpecSys.Materialize.SourceLoopFamily',
               'FormalRV.QParamSpecSys.Materialize.SourceSequenceAssembly',
               'FormalRV.QParamSpecSys.Normalization.InstantiationNormalization',
               'FormalRV.QParamSpecSys.Normalization.InstantiationTiming'] + [
        'FormalRV.Examples.GE2021Readout.' + name for name in ['CallerSource',
            'CallerFinalization', 'ReadoutAssembly', 'CallerMaintenanceSchedule',
            'CallerPreparation', 'ReadoutLower', 'ReadoutCompletion']]
    for module in modules:
        inputs.checked(module, ROOT / logs[module])
    for declaration, source in [
        ('FormalRV.Examples.GE2021Readout.Input.resource_source_text', HERE / 'readout.sysprog'),
        ('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
         HERE.parent / 'GE2021Round/round.sysprog'),
        ('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
         HERE.parent / 'GE2021Round/repetition.sysprog')]:
        inputs.bind_text(declaration, source)
    inputs.watched.update([Path(__file__), manifest, data_manifest])
    inputs.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    if args.saved_vm:
        inputs.watched.add(args.saved_vm.resolve())
    before = inputs.snapshot()
    print('Checking the full readout and three focused caller refusal controls.', flush=True)
    report = check(saved)
    print('Independently importing source assembly and lower-bound proofs.', flush=True)
    report['clean_check_invocations'] = inputs.independent_import(
        ROOT / 'compiler/_scratch/resource-review/GE2021ReadoutAssemblyImport.lean')
    after = inputs.snapshot()
    assert before == after, 'proof or audit inputs changed during the audit'
    report.update(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='complete readout source, emitted completion and schedule-independent routing lower bound',
        full_readout_source_proved=True, full_readout_upper_resource_proved=False,
        full_readout_emitted_completion_proved=True, completion_upper_ns=107127345,
        complete_paper_resource_certificates=0, proofs=inputs.modules, watched_sha256=after)
    (HERE / 'READOUT_ASSEMBLY_AUDIT.json').write_text(json.dumps(report, indent=2)+'\n',
                                                   encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['status', 'scope', 'fixed_routing_lower_ns',
        'full_readout_upper_resource_proved', 'clean_check_invocations']}, indent=2))


if __name__ == '__main__':
    main()
