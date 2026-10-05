"""Audit the directly compiled paper-distance components, not the full algorithms."""
import hashlib
import json
from pathlib import Path

from ftq_vm.sysprog import execute, parse_source
from scripts.program_sources import read_program_bytes

ROOT = Path(__file__).resolve().parents[1]
COMPONENTS = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components'
CASES = [('Gidney2025Surface25', 25), ('GE2021Surface27', 27), ('CainXu2026Surface7', 7)]


def hand_bound(distance, rounds, machine):
    checks = distance**2 - 1
    # One reset, route and measurement per check; one H per X check.
    # Sum of check weights for the rotated planar code is 4*d*(d-1).
    single = (checks * (machine['reset_ns'] + machine['route_latency_ns'] +
                        machine['measure_ns']) + checks // 2 * machine['gate1q_ns'] +
              4 * distance * (distance - 1) * machine['gate2q_ns'])
    return distance**2 + 1, rounds * single + machine['decoder_latency_ns'], single


def audit():
    results = []
    for directory, distance in CASES:
        for name, rounds in [('one', 1), ('two', 2)]:
            base = COMPONENTS / directory / name
            source = parse_source(base.with_suffix('.sysprog'))
            result = execute(source)
            peak, time, single = hand_bound(distance, rounds, source.machine)
            assert (result['peak_qubits'], result['final_time_ns']) == (peak, time)
            assert result['reserved_peak_qubits'] == peak
            result['path'] = str(base.relative_to(ROOT).with_suffix('.sysprog'))
            result['inputs_sha256'] = {suffix: hashlib.sha256(read_program_bytes(base.with_suffix(suffix))).hexdigest()
                                       for suffix in ['.qec', '.machine', '.sysspec']}
            result['distance'] = distance
            result['scheduler_notes'] = [line for line in read_program_bytes(base.with_suffix('.sysprog')).decode('utf-8').splitlines()
                                         if line.startswith('# resource scheduler:')]
            result['rounds'] = rounds
            result['hand_peak_qubits'] = peak
            result['hand_time_ns'] = time
            result['extraction_round_ns'] = single
            result['paper_reference_period_ns'] = 1000000 if distance == 7 else 1000
            result['scope'] = ('single surface data block; for Cain-Xu this is the cultivation code, '
                               'not its LP/BB memory/processor; primitive inputs are engineering assumptions')
            results.append(result)
    return {'status': 'COMPONENTS_PASS', 'full_paper_certificates': 0, 'results': results}


if __name__ == '__main__':
    report = audit()
    target = COMPONENTS / 'VM_AUDIT.json'
    target.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    for item in report['results']:
        print(f"PASS {item['path']}: {item['final_time_ns']} ns, {item['peak_qubits']} qubits")
