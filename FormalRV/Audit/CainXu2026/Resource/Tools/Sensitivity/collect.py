"""Transcribe the Cain-Xu machine-parameter study's native records into the figure-data JSON.

The study (2026-10-14 to 2026-10-22) changed one input of the counterfactual machine at a time, compiled
the one-zone `.qec` with the staged compiler of 7d81cf63 and the record recipe's options, and judged every
listing with the resource VM in full validation (`--validate-resources`) by the program's 18 pieces
(`cx_plan.py`), as the verdict of record was judged. Its work directory holds one folder per setting:
`setting.json`, `point.machine`, `point.sysspec`, `compile.run.json`, `compile.err`, `listing.md5`, `opts.txt`
(the `<service>-headroom` options the VM's refusals set), `vm_fullpieces.json` and `fullpieces/<piece>.json`.

The output has the Gidney 2025 study's format (`baseline`, `groups`, `axes`, each axis's `points`), so its
renderers draw it. Nothing is estimated: a point carries its compiler's or VM's own numbers and messages.

    python collect.py WORK_DIR OUT.json
"""
from pathlib import Path
import hashlib
import io
import json
import sys

NS_PER_DAY = 86_400 * 10**9
GROUPS = [
    ('Capacities', ['qubits', 'max_parallel_gates', 'factories', 'decoders']),
    ('Transport', ['classical_data_bandwidth', 'qubit_routing_bandwidth', 'ancilla_bandwidth']),
    ('Primitive timing', ['gate1q_ns', 'gate2q_ns', 'measure_ns', 'reset_ns', 'route_latency_ns',
                          'pauli_frame_update_ns']),
    ('Decoding and magic-state supply', ['decoder_latency_ns', 'magic_state_latency_ns']),
]
AXES = {
    'qubits': ('Physical-qubit capacity', 'qubits', None),
    'max_parallel_gates': ('Parallel gate slots', 'gates', None),
    'factories': ('Magic-state factories', 'factories',
                  'the serial schedule holds one magic-state request (|CCZ> or |Y+>) at a time'),
    'decoders': ('Decoder workers', 'decoders', None),
    'classical_data_bandwidth': ('Classical data bandwidth', 'bits/us', None),
    'qubit_routing_bandwidth': ('Qubit-routing bandwidth', 'qubits/us', None),
    'ancilla_bandwidth': ('Ancilla preparation bandwidth', 'qubits/us', None),
    'gate1q_ns': ('Single-qubit gate duration', 'ns', None),
    'gate2q_ns': ('Two-qubit gate duration', 'ns', None),
    'measure_ns': ('Measurement duration', 'ns', None),
    'reset_ns': ('Reset duration', 'ns', None),
    'route_latency_ns': ('Routing latency', 'ns', None),
    'pauli_frame_update_ns': ('Pauli-frame update latency', 'ns', None),
    'decoder_latency_ns': ('Decoder latency', 'ns', None),
    'magic_state_latency_ns': ('Magic-state latency (machine field)', 'ns',
                               'the factory contracts keep their own latencies'),
}


def md5_lf(path):
    return hashlib.md5(path.read_bytes().replace(b'\r', b'')).hexdigest()


def load(path):
    return json.loads(path.read_text(encoding='utf-8')) if path.exists() else None


def machine_line(path):
    return next(l.strip() for l in path.read_text(encoding='utf-8').splitlines() if l.startswith('machine'))


def refusal(err):
    lines = [l for l in err.read_text(encoding='utf-8', errors='replace').splitlines()
             if 'refused' in l or l.startswith('error')] if err.exists() else []
    return lines[-1].strip() if lines else None


def pieces(d):
    out = []
    for f in sorted((d / 'fullpieces').glob('*.json')):
        v = load(f)
        if v and 'status' in v:
            out.append(v)
    return out


def point(d, base_ns):
    s = load(d / 'setting.json')
    p = {'setting': d.name, 'field': s['field'], 'value': s['value'], 'multiplier': s['value'] / s['base'],
         'machine': machine_line(d / 'point.machine'), 'machine_md5': md5_lf(d / 'point.machine'),
         'sysspec_md5': md5_lf(d / 'point.sysspec'), 'spec_ceilings_replaced': s.get('spec_ceilings_replaced')}
    run = load(d / 'compile.run.json')
    if run is None:
        p['outcome'] = 'not_run'
        return p
    p.update({'compile_exit': run['exit_code'], 'compile_elapsed_s': run['elapsed_seconds'],
              'compile_peak_working_set_mb': run.get('peak_working_set_mb')})
    opts = (d / 'opts.txt').read_text(encoding='utf-8').strip() if (d / 'opts.txt').exists() else ''
    if opts:
        p['headroom'] = opts
    # The run wrapper's exit code is that of its shell: a refusal is the compiler's own line and no listing.
    reason = refusal(d / 'compile.err')
    if run['exit_code'] != 0 or not (d / 'listing.md5').exists() or (reason or '').startswith('staged compilation refused'):
        p['outcome'] = 'compiler_refusal'
        p['reason'] = reason
        return p
    p['listing_md5'] = (d / 'listing.md5').read_text(encoding='utf-8').split()[0]
    v = load(d / 'vm_fullpieces.json')
    if v is None:
        p['outcome'] = 'not_run'
        return p
    vrun = load(d / 'vm_fullpieces.run.json') or {}
    p['vm_mode'] = 'validate by pieces'
    p['vm_elapsed_s'] = vrun.get('elapsed_seconds')
    if v['status'] != 'RESOURCE_VALIDATED':
        p.update({'outcome': 'vm_refusal', 'code': v.get('code'), 'reason': v.get('message')})
        return p
    ns = int(v['runtime_upper_bound_ns'])
    ps = pieces(d)
    p.update({'outcome': 'vm_resource_validated', 'runtime_ns': ns, 'runtime_days': ns / NS_PER_DAY,
              'change_pct': 100.0 * (ns - base_ns) / base_ns, 'peak_qubits': v['peak_qubits_upper_bound'],
              'service_reservations': v['service_reservations'], 'cpu_seconds': v.get('cpu_seconds'),
              'pieces': len(ps),
              'record_rewritten_before_read': max(x['protocol_findings']['record_rewritten_before_read']['count']
                                                  for x in ps) if ps else None})
    return p


def main():
    work, out = Path(sys.argv[1]), Path(sys.argv[2])
    cx = work / 'CX'
    b = load(cx / 'baseline' / 'vm_fullpieces.json')
    base_ns = int(b['runtime_upper_bound_ns'])
    base_machine = cx / 'baseline' / 'point.machine'
    fields = dict((l.split(':')[0].strip(), l.split(':')[1].split()[0])
                  for l in machine_line(base_machine)[len('machine {'):-1].split(','))
    baseline = {'runtime_ns': base_ns, 'runtime_days': base_ns / NS_PER_DAY,
                'display': f'{base_ns / (NS_PER_DAY * 365.25):,.0f} yr',
                'peak_qubits': b['peak_qubits_upper_bound'], 'status': b['status'],
                'listing_md5': (cx / 'baseline' / 'listing.md5').read_text(encoding='utf-8').split()[0],
                'listing_of_record_md5': '04a557456948af76f963143f6c6958fa',
                'service_reservations': b['service_reservations'], 'cpu_seconds': b.get('cpu_seconds'),
                'machine': machine_line(base_machine), 'machine_md5': md5_lf(base_machine),
                'sysspec_md5': md5_lf(cx / 'baseline' / 'point.sysspec')}
    points = [point(d, base_ns) for d in sorted(cx.iterdir())
              if d.is_dir() and d.name != 'baseline' and (d / 'setting.json').exists()]
    axes = []
    for _, ids in GROUPS:
        for aid in ids:
            title, unit, coupling = AXES[aid]
            bval = int(fields[aid])
            pts = [p for p in points if p['field'] == aid]
            pts.append({'baseline': True, 'value': bval, 'multiplier': 1.0, 'outcome': 'vm_resource_validated',
                        'runtime_ns': base_ns, 'runtime_days': base_ns / NS_PER_DAY, 'change_pct': 0.0,
                        'peak_qubits': baseline['peak_qubits']})
            axes.append({'id': aid, 'field': aid, 'title': title, 'unit': unit, 'baseline_value': bval,
                         'coupling': coupling, 'points': sorted(pts, key=lambda p: p['value'])})
    counts = {}
    for p in points:
        counts[p['outcome']] = counts.get(p['outcome'], 0) + 1
    data = {
        'kind': 'recorded-native-compilation-sweep',
        'schema_version': 5,
        'study': 'Cain-Xu 2026 reconstruction, one machine input at a time, staged compiler with admission control',
        'qualification': ('Native compiler and VM outputs for generated schedules, not hardware measurements. Every '
                          'time is an upper bound for one attempt of the printed serial LP24 schedule, not the '
                          "paper's parallel backend and not an optimal runtime. Success probability and time to "
                          'recovery are not recomputed. Refusals carry their native message and have no runtime.'),
        'provenance': {
            'repository': 'https://github.com/yezhuoyang/FormalRV',
            'compiler_commit': '7d81cf63e8bb6d295f46d4257c3d12878a66cd80 (origin/port-layout)',
            'compiler_exe_md5': 'cfcf111ce5b521674b7efd5b6e049bfc',
            'vm_exe_md5': 'a95c67290d4f952764934554a192b712',
            'qec': 'the one-zone CainXu2026.qec (md5 7c6f8b0ad6b35afc553664e28be2eb41), the stage of the verdict of record',
            'options': ('pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,'
                        'trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,'
                        'adaptive-pitch,independent-trips,fan-ladders,presence-split,dyadic-clocks,min-arms,'
                        'reserve-maintenance,factory-holds,distance-loops,call-ranges; --maintenance background'),
            'inputs': 'the committed paper point (Resource/System/Full/CainXu2026.paper_point.inputs)',
            'vm_flags': ('--json --validate-resources --provenance --machine point.machine --inputs <paper point> '
                         '--statement K [--inner J]; FORMALRV_VM_ACTUAL_SERVICES=1 '
                         'FORMALRV_VM_STRUCTURE_LIMIT=4000000000'),
            'host': 'Windows 11, Intel i9-13900F, 32 GB',
            'scripts': 'FormalRV/Audit/CainXu2026/Resource/Tools/Sensitivity',
        },
        'evidence_definitions': {
            'vm_resource_validated': ('RESOURCE_VALIDATED: full resource validation (--validate-resources) of every '
                                      'one of the 18 pieces, including compositional allocation and exclusive qubit use; '
                                      "the time bound is the last statement's."),
            'compiler_refusal': 'The staged compiler refused the machine (its message is kept).',
            'vm_refusal': 'The compiler emitted a schedule and the VM refused a piece (code and message kept).',
            'not_run': 'Not compiled or not judged yet.',
        },
        'baseline': baseline,
        'groups': [{'title': t, 'axes': ids} for t, ids in GROUPS],
        'axes': axes,
        'outcome_counts': counts,
    }
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(data, indent=1, ensure_ascii=False) + '\n', encoding='utf-8', newline='\n')
    print(out, counts)


if __name__ == '__main__':
    main()
