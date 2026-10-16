#!/usr/bin/env python3
"""Transcribe the sweep's native records (sweep.py's work directory) into the figure-data JSON.

Only native outputs are copied (runtimes, peaks, reservations, refusal messages, hashes); nothing
is interpolated or estimated. The provenance commit is the checkout's HEAD at collection time:
collect from the commit whose executables ran the sweep. Usage: collect.py OUT.json
"""
import hashlib, json, os, platform, subprocess, sys
from pathlib import Path

import sweep

TITLES = {
    'qubits': ('Physical-qubit capacity', 'qubits'),
    'max_parallel_gates': ('Parallel gate slots', 'gates'),
    'factories': ('Magic-state factories', 'factories'),
    'decoders': ('Decoder workers', 'decoders'),
    'classical_data_bandwidth': ('Classical data bandwidth', 'bits/us'),
    'qubit_routing_bandwidth': ('Qubit-routing bandwidth', 'qubits/us'),
    'ancilla_bandwidth': ('Ancilla preparation bandwidth', 'qubits/us'),
    'gate1q_ns': ('Single-qubit gate duration', 'ns'),
    'gate2q_ns': ('Two-qubit gate duration', 'ns'),
    'measure_ns': ('Measurement duration', 'ns'),
    'reset_ns': ('Reset duration', 'ns'),
    'route_latency_ns': ('Routing latency', 'ns'),
    'pauli_frame_update_ns': ('Pauli-frame update latency', 'ns'),
    'magic_state_latency_ns': ('Magic-state hold window (machine field only)', 'ns'),
    'magic_state_latency_coupled': ('CCZ factory latency (machine window and contracts)', 'ns'),
    'decoder_window_rounds': ('Decoder window', 'rounds'),
    'decoder_bandwidth_coupled': ('Per-decoder bandwidth (consistent machine)', 'bits/us'),
    'decoder_latency_coupled': ('Decoder latency overhead (consistent machine)', 'ns'),
    'decoder_bandwidth': ('Per-decoder bandwidth field only', 'bits/us'),
    'decoder_latency_ns': ('Scalar decoder latency field only', 'ns'),
    'decoder_model_overhead': ('Latency-function overhead only', 'ns'),
    'decoder_model_slope': ('Latency-function size coefficient only', 'ns/624 bits'),
    'classical_memory': ('Classical-memory capacity (reference: baseline peak)', 'bits'),
}
GROUPS = [
    ('Capacities', ['qubits', 'max_parallel_gates', 'factories', 'decoders']),
    ('Transport', ['classical_data_bandwidth', 'qubit_routing_bandwidth', 'ancilla_bandwidth']),
    ('Primitive timing', ['gate1q_ns', 'gate2q_ns', 'measure_ns', 'reset_ns', 'route_latency_ns',
                          'pauli_frame_update_ns']),
    ('Decoding and magic-state supply', ['decoder_window_rounds', 'decoder_bandwidth_coupled',
                                         'decoder_latency_coupled', 'magic_state_latency_coupled']),
    ('One field of a consistent pair', ['decoder_bandwidth', 'decoder_latency_ns', 'decoder_model_overhead',
                                        'decoder_model_slope', 'magic_state_latency_ns']),
    ('Optional capacity', ['classical_memory']),
]
COUPLING = {
    'decoder_bandwidth_coupled': 'decoder_bandwidth and the denominator of decoder_latency_model change together',
    'decoder_latency_coupled': 'decoder_latency_ns and the constant term of decoder_latency_model change together',
    'decoder_bandwidth': 'decoder_latency_model keeps 1000*n/624',
    'decoder_latency_ns': 'decoder_latency_model keeps its 10000-ns term',
    'decoder_model_overhead': 'decoder_latency_ns stays 10000',
    'decoder_model_slope': 'decoder_bandwidth stays 624',
    'magic_state_latency_coupled': ('magic_state_latency_ns and the latency of spec factory_ccz and '
                                    'spec factory_autoccz change together; spec factory (|Y+>, |T>) keeps 23,000 ns'),
    'magic_state_latency_ns': 'the factory contracts keep 150,000 ns; the hold must cover them',
    'classical_memory': ('the baseline machine declares no capacity; the reference value is the baseline '
                         "listing's reported live-bit peak, and the baseline point stands for the undeclared capacity"),
}
NS_PER_DAY = 86_400_000_000_000
PAPER_SHOT_H, PAPER_TOTAL_D, PAIRS = 12.07, 4.96, 9
Q_SRC_MINUS_E = 0.1249999


def success_budget(L):
    """Lambda of FormalRV/Audit/Gidney2025/Semantic/Compilation/StochasticSuccess.lean (g25Caps), from a
    verdict's `location` block: hot d=25 block-rounds and the other allocated qubit-time in chunks of
    625 qubits x 1075 ns at 1e-15; cold block-rounds at 194e-15; CCZ-type states at 1e-12; |T> at 1e-7;
    |Y+> requests at 25e-15. Fractions for the q/(1-q) sum; the published rates are the Lean file's."""
    from fractions import Fraction as Fr
    hot = L['block_rounds@Surface']
    cold = L['block_rounds@YokedSurface2D_d11_w16_ws']
    other = L['qubit_ns_all'] - 625 * L['block_ns@Surface'] - 34969 * L['block_ns@YokedSurface2D_d11_w16_ws']
    chunks = -(-other // (625 * 1075))
    oc = L['opcode_counts']
    ccz = oc.get('magic |CCZ>', 0) + oc.get('magic |AutoCCZ>', 0)
    t = oc.get('magic |T>', 0)
    yplus = oc.get('magic |Y+>') or oc.get('S', 0)
    caps = [(hot + chunks, Fr(1, 10**15)), (cold, Fr(194, 10**15)), (ccz, Fr(1, 10**12)), (t, Fr(1, 10**7)),
            (yplus, Fr(25, 10**15))]
    lam = float(sum(n * q / (1 - q) for n, q in caps))
    import math
    p = math.exp(-lam) * Q_SRC_MINUS_E
    return {'lambda': lam, 'p_useful_pair_lower': p, 'runs_per_pair_upper': 1 / p,
            'counts': {'hot_block_rounds': hot, 'other_chunks': chunks, 'cold_block_rounds': cold,
                       'ccz_states': ccz, 't_states': t, 'yplus_requests': yplus}}


def with_success(rec, d, mode):
    try:
        L = json.loads((d / f'vm_{mode}.json').read_text())['location']
    except Exception:
        return
    s = success_budget(L)
    rec['success'] = s
    rec['expected_total_days'] = PAIRS * s['runs_per_pair_upper'] * rec['runtime_ns'] / NS_PER_DAY


def sha1(p):
    return hashlib.sha1(Path(p).read_bytes()).hexdigest()


def point_record(d, base_ns):
    c = json.loads((d / 'compile.json').read_text())
    rec = {'machine_md5': c['machine_md5'], 'sysspec_md5': c['sysspec_md5'],
           'compile_exit': c['run']['exit'], 'compile_elapsed_s': c['run']['elapsed_s'],
           'compile_maxrss_bytes': c['run']['maxrss_bytes'],
           'admission_control': c.get('admission_control', [])}
    if not c['ok']:
        rec.update(outcome='compiler_refusal' if c.get('outcome') != 'infrastructure_stop' else 'infrastructure_stop',
                   reason=c.get('reason'))
        return rec
    rec['listing_md5'] = c['listing_md5']
    ev = sweep.best(d)
    vb = d / 'vm_bounds.result.json'
    if vb.exists():
        b = json.loads(vb.read_text())
        rec['bounds_only'] = {'status': b.get('status') or b.get('outcome'), 'runtime_ns': b.get('runtime_ns'),
                              'code': b.get('code'), 'elapsed_s': b['run']['elapsed_s']}
    if ev is None:
        rec['outcome'] = 'pending'
        return rec
    rec['outcome'] = ev['outcome']
    rec['vm_mode'] = ev.get('mode')
    if ev.get('headroom_dir'):
        hd = Path(ev['headroom_dir'])
        hc = json.loads((hd / 'compile.json').read_text())
        rec['headroom'] = ev['headroom']
        rec['headroom_options'] = hc['extra_options']
        rec['first_listing_md5'] = rec['listing_md5']
        rec['listing_md5'] = hc['listing_md5']
        rec['evidence_dir'] = str(hd.relative_to(sweep.R))
        rec['first_verdict'] = {'code': rec.get('bounds_only', {}).get('code'),
                                'reason': json.loads((d / 'vm_bounds.result.json').read_text()).get('reason')}
        d = hd
    rec['vm_elapsed_s'] = ev['run']['elapsed_s']
    rec['vm_maxrss_bytes'] = ev['run']['maxrss_bytes']
    if ev.get('runtime_ns'):
        rec['runtime_ns'] = ev['runtime_ns']
        rec['runtime_days'] = ev['runtime_ns'] / NS_PER_DAY
        rec['change_pct'] = (ev['runtime_ns'] / base_ns - 1) * 100
        rec['peak_qubits'] = ev['peak_qubits']
        rec['service_reservations'] = ev['service_reservations']
        rec['classical_memory_peak_bits'] = ev.get('classical_memory_peak_bits')
        rec['record_rewritten_before_read'] = ev.get('record_rewritten_before_read')
        rec['maintenance_decode'] = ev.get('maintenance_decode')
        with_success(rec, d, ev.get('mode'))
    else:
        rec['code'] = ev.get('code')
        rec['reason'] = ev.get('reason')
    return rec


def main(out):
    R = sweep.R
    bd = R / 'baseline'
    bv = json.loads((bd / 'vm_validate.result.json').read_text())
    bb = json.loads((bd / 'vm_bounds.result.json').read_text())
    bc = json.loads((bd / 'compile.json').read_text())
    base_ns = bv['runtime_ns']
    git = lambda *a: subprocess.run(['git', '-C', str(sweep.W)] + list(a), capture_output=True, text=True).stdout.strip()
    data = {
        'kind': 'recorded-native-compilation-sweep',
        'schema_version': 5,
        'study': 'Gidney 2025 reconstruction, one machine input at a time, flexible staged compiler',
        'qualification': ('Native compiler and VM outputs for generated schedules, not hardware measurements. '
                          'Every time is an upper bound for one attempt of the printed schedule, not an optimal '
                          'runtime. Success probability and time to recovery are not recomputed. Refusals carry '
                          'their native message and have no runtime.'),
        'provenance': {
            'repository': 'https://github.com/yezhuoyang/FormalRV',
            'branch': 'refactor/vanilla-shor-program-layer',
            'commit': git('rev-parse', 'HEAD'),
            'commit_subject': git('log', '-1', '--format=%s'),
            'compiler': 'compiler/bin/qec_sys_staged.ml (dune --release)',
            'compiler_exe_sha1': sha1(sweep.COMPILER),
            'vm': 'ftq_vm/ocaml/resource_vm.ml (dune --release)',
            'vm_exe_sha1': sha1(sweep.VM),
            'nexpr_canon': 'lake build nexpr_canon of FormalRV/Tools/NExprCanon.lean (imports only Core/Symbolic/{NExpr,Poly})',
            'host': f'{platform.platform()}, {os.cpu_count()} cores',
            'cold_qec': 'FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/Gidney2025.qec (joined)',
            'cold_qec_md5': bc['cold_qec_md5'],
            'base_machine': 'FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows/local_q1054k.machine',
            'base_machine_md5': bc['machine_md5'],
            'base_sysspec': 'FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws/gadgets.sysspec',
            'base_sysspec_md5': bc['sysspec_md5'],
            'instance': 'FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs',
            'instance_md5': bc['inputs_md5'],
            'options': sweep.OPTS,
            'compile_env': sweep.COMPILE_ENV,
            'vm_env': sweep.VM_ENV,
            'compile_command': 'qec_sys_staged.exe cold.qec --machine point.machine --system-spec point.sysspec '
                               '--maintenance background --point rsa2048.inputs -o point.sysprog --opt OPTIONS',
            'vm_commands': {'bounds': 'resource_vm.exe point.sysprog --json --bounds-only --memory-tails --provenance '
                                      '--machine point.machine --inputs rsa2048.inputs',
                            'validate': 'resource_vm.exe point.sysprog --json --validate-resources --memory-tails '
                                        '--provenance --machine point.machine --inputs rsa2048.inputs'},
            'spec_rule': ('The six authored service ceilings of gadgets.sysspec (gates, factories, decoders, '
                          'classical_data_bandwidth, qubit_routing_bandwidth, ancilla_bandwidth) equal the tested '
                          'machine capacity; program qubit and time budgets are unchanged (rule of the 2026-10-13 screen).'),
        },
        'evidence_definitions': {
            'vm_resource_validated': 'RESOURCE_VALIDATED: full resource validation (--validate-resources --memory-tails), '
                                     'including compositional allocation and exclusive qubit use.',
            'vm_conditional_bound': 'RESOURCE_BOUND (--bounds-only --memory-tails): quantitative admission of every '
                                    'machine capacity, conditional on valid operand ownership and allocation identities.',
            'compiler_refusal': 'The staged compiler refused the machine (its message is kept).',
            'vm_refusal': 'The compiler emitted a schedule and the VM refused it (code and message kept).',
        },
        'baseline': {
            'runtime_ns': base_ns, 'runtime_days': base_ns / NS_PER_DAY, 'peak_qubits': bv['peak_qubits'],
            'status': bv['status'], 'bounds_only_runtime_ns': bb['runtime_ns'],
            'listing_md5': bc['listing_md5'], 'listing_of_record_md5': 'fe52f317ef5e38e8f81b59ffe7b97edd',
            'service_reservations': bv['service_reservations'],
            'classical_memory_peak_bits': bv['classical_memory_peak_bits'],
            'record_rewritten_before_read': bv['record_rewritten_before_read'],
            'compile_elapsed_s': bc['run']['elapsed_s'], 'vm_validate_elapsed_s': bv['run']['elapsed_s'],
            'machine': sweep.BASE_MACHINE.read_text().split('\n')[0],
        },
        'groups': [{'title': t, 'axes': a} for t, a in GROUPS],
        'axes': [],
    }
    bs = success_budget(json.loads((bd / 'vm_validate.json').read_text())['location'])
    base_total = PAIRS * bs['runs_per_pair_upper'] * base_ns / NS_PER_DAY
    data['baseline']['success'] = bs
    data['baseline']['expected_total_days'] = base_total
    rr = json.loads((sweep.W / 'FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_reset_read/'
                     'vm_local_q1048k_33982b32.json').read_text())
    rs = success_budget(rr['location'])
    rr_days = rr['runtime_upper_bound_ns'] / NS_PER_DAY
    rr_total = PAIRS * rs['runs_per_pair_upper'] * rr_days
    data['table2_g25'] = {
        'note': ('Table II column for Gidney 2025 with the paper method (published rates, Lean g25Caps rules, '
                 'q_src - E >= 0.1249999, nine useful pairs). "printed" = current manuscript; "historical" = '
                 'the 10.60-day reset_read verdict recomputed unrounded; "head" = the listing of record '
                 'recompiled and validated here.'),
        'paper': {'time_per_run_h': PAPER_SHOT_H, 'qubits': 897864, 'success': 0.921, 'shots': 9.86,
                  'total_days': PAPER_TOTAL_D},
        'printed': {'time_per_run_days': 10.60, 'qubits': 1047739, 'success': 0.052, 'runs_per_pair': 19.3,
                    'shots': 174, 'total_days': 1840, 'gap': 372},
        'historical': {'time_per_run_days': rr_days, 'qubits': rr['peak_qubits_upper_bound'],
                       'lambda': rs['lambda'], 'success': rs['p_useful_pair_lower'],
                       'runs_per_pair': rs['runs_per_pair_upper'], 'shots': PAIRS * rs['runs_per_pair_upper'],
                       'total_days': rr_total, 'per_run_gap': rr_days * 24 / PAPER_SHOT_H,
                       'gap': rr_total / PAPER_TOTAL_D},
        'head': {'time_per_run_days': base_ns / NS_PER_DAY, 'qubits': bv['peak_qubits'], 'machine_qubits': 1054000,
                 'lambda': bs['lambda'], 'success': bs['p_useful_pair_lower'],
                 'runs_per_pair': bs['runs_per_pair_upper'], 'shots': PAIRS * bs['runs_per_pair_upper'],
                 'total_days': base_total, 'per_run_gap': base_ns / NS_PER_DAY * 24 / PAPER_SHOT_H,
                 'qubit_ratio': bv['peak_qubits'] / 897864, 'success_gap': 0.921 / bs['p_useful_pair_lower'],
                 'gap': base_total / PAPER_TOTAL_D,
                 'hot_storage_charge': bs['counts']['hot_block_rounds'] * 1e-15},
    }
    for axis, (field, base, grid) in sweep.AXES.items():
        title, unit = TITLES[axis]
        pts = [dict(value=base, multiplier=1.0, baseline=True, outcome=bv['outcome'], runtime_ns=base_ns,
                    runtime_days=base_ns / NS_PER_DAY, change_pct=0.0, peak_qubits=bv['peak_qubits'],
                    listing_md5=bc['listing_md5'], success=bs, expected_total_days=base_total)]
        for x in grid:
            d = sweep.point_dir(axis, x)
            if not (d / 'compile.json').exists():
                pts.append(dict(value=x, multiplier=x / base, outcome='not_run'))
                continue
            r = point_record(d, base_ns)
            r.update(value=x, multiplier=x / base)
            pts.append(r)
        pts.sort(key=lambda p: p['value'])
        data['axes'].append({'id': axis, 'field': field, 'title': title, 'unit': unit, 'baseline_value': base,
                             'coupling': COUPLING.get(axis), 'points': pts})
    cnt = {}
    for a in data['axes']:
        for p in a['points']:
            if not p.get('baseline'):
                cnt[p['outcome']] = cnt.get(p['outcome'], 0) + 1
    data['outcome_counts'] = cnt
    Path(out).write_text(json.dumps(data, indent=1))
    print(json.dumps(cnt))


if __name__ == '__main__':
    main(sys.argv[1])
