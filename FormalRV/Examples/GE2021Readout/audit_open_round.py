"""Check open syndrome returns and mandatory caller decoding on a small complete program."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from scripts.system_resource_audit import ProofInputs
from ftq_vm.sysprog import execute, parse_source, VMError


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', action='store_true')
    args = parser.parse_args()
    manifest, data_manifest = HERE / 'open_round_proofs.json', HERE / 'open_round_inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    data = json.loads(data_manifest.read_text(encoding='utf-8'))
    if args.build:
        from scripts.system_resource_build import refresh
        refresh(ROOT, logs, source_inputs=data)
    inputs = ProofInputs(ROOT, data)
    for module, log in logs.items():
        inputs.checked(module, ROOT / log)
    source = HERE / 'open_round_control.sysprog'
    inputs.bind_text('FormalRV.Examples.GE2021Readout.OpenRoundControl.resource_source_text', source)
    inputs.watched.update([Path(__file__), manifest, data_manifest,
                           ROOT / 'scripts/system_resource_build.py'])
    inputs.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    before = inputs.snapshot()
    observation = execute(parse_source(source))
    assert (observation['operations'], observation['peak_qubits'], observation['final_time_ns']) == (11, 2, 97)
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='two nonoverlapping open-return calls followed by one batch decoder',
        proofs=inputs.modules, lower_qubits=1, lower_ns=17, upper_qubits=2, upper_ns=97,
        vm={key: observation[key] for key in ['operations', 'peak_qubits', 'final_time_ns']}, rejected={})
    text = read_program(source).replace('\r\n', '\n')
    decoder = '  @80 ns  syndrome[0:1] -> decode_syndrome  rounds=2\n'
    assert text.count(decoder) == 1
    # Enlarge every resource that two reservations could share, so the overlap control
    # isolates encapsulation: physical qubit uses themselves do not overlap.
    overlap = text
    for old, new in [
        ('every 40 ns:', 'every 39 ns:'),
        ('qubits: 2 total, factories:', 'qubits: 3 total, factories:'),
        ('qubits_min: 1 total, qubits: 2 total', 'qubits_min: 1 total, qubits: 3 total'),
        ('max_parallel_gates: 1 total', 'max_parallel_gates: 2 total'),
        ('qubit_routing_bandwidth: 200 qubits/us', 'qubit_routing_bandwidth: 400 qubits/us'),
        ('ancilla_bandwidth: 100 qubits/us', 'ancilla_bandwidth: 200 qubits/us'),
    ]:
        assert overlap.count(old) == 1
        overlap = overlap.replace(old, new, 1)
    variants = [
        ('missing_decoder', text.replace(decoder, ''), 'PENDING_SYNDROME'),
        ('early_decoder', text.replace('@80 ns  syndrome', '@75 ns  syndrome'), 'RECORD_NOT_READY'),
        ('overlapping_borrow', overlap, 'CALL_OWNERSHIP'),
    ]
    with tempfile.TemporaryDirectory() as temporary:
        for name, changed, expected in variants:
            path = Path(temporary) / (name + '.sysprog')
            path.write_text(changed, encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                assert error.info['code'] == expected, error.info
                report['rejected'][name] = error.info
            else:
                raise AssertionError('invalid open-return program admitted: ' + name)
    report['clean_check_invocations'] = inputs.independent_import(
        ROOT / 'compiler/_scratch/resource-review/OpenRoundControlImport.lean')
    after = inputs.snapshot()
    assert before == after, 'proof inputs changed during audit'
    report['watched_sha256'] = after
    (HERE / 'OPEN_ROUND_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'scope', 'vm', 'rejected',
        'clean_check_invocations']}, indent=2))


if __name__ == '__main__':
    main()
