"""Run a generator against a VM binary.

usage (repository root):
  python -m ftq_vm.differential.campaign --vm VM.exe --generator records --count 300 --seed 1 --out DIR
      [--configs default,measured,default+cm,measured+cm] [--jobs 2] [--switch NAME=VALUE ...] [--oracle-switch NAME=VALUE ...]

For every case and configuration it runs the loop form, the flat_calls form and the flat_inline
form on the VM, checks P1 and P2 of the loop form against both written-out forms, and compares
the VM's flat_inline figures with the independent sweep. `--oracle-switch` adds a fourth oracle:
the loop form with that environment switch set (for example FORMALRV_VM_TRIP_BY_TRIP=1); for it only
P1 is a violation.
Listings of every violating case are written to DIR. Exit code 1 when there is a violation.
"""
import argparse
import json
import random
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from .compare import check
from .generators import GENERATORS
from .runner import CONFIGS, run, validated, verdict
from .sweep import sweep

RECORD_CODES = ('RECORD_NOT_READY', 'RECORD_UNDECODED', 'LOOP_RECORD_NOT_READY', 'RECORD_WRITER', 'DECODE_INPUT',
                'UNDECODED_RECORD', 'RECORD_BEFORE_WRITE', 'DECODE_BEFORE_RECORD', 'UNWRITTEN_RECORD')


def one(case, exe, configs, switches, oracle_switches):
    texts = {'loop': case.loop(), 'flat_calls': case.flat_calls(), 'flat_inline': case.flat_inline()}
    inputs = case.inputs()
    sw = sweep(case.events(inline=True), case.machine, case.data)
    rows = []
    for config in configs:
        rep = {form: run(exe, text, config, inputs, switches) for form, text in texts.items()}
        row = {'config': config, 'verdicts': {f: verdict(r) for f, r in rep.items()}, 'violations': [], 'stats': {}}
        for oracle in ('flat_calls', 'flat_inline'):
            c = check(rep['loop'], rep[oracle], calls_kept=(oracle == 'flat_calls'))
            row['violations'] += ['%s: %s' % (oracle, v) for v in c['violations']]
            row['stats'][oracle] = {k: c[k] for k in ('equal', 'loose', 'loop_refused_alone', 'both_refused')}
        if oracle_switches:
            o = run(exe, texts['loop'], config, inputs, dict(switches or {}, **oracle_switches))
            c = check(rep['loop'], o)
            row['verdicts']['switch'] = verdict(o)
            # A switched-off mechanism gives the same verdict, but its figures are bounds of their own
            # (trip by trip, two neighbouring trips' record bits can be counted together): P1 only.
            row['violations'] += ['switch: %s' % v for v in c['violations'] if v.startswith('P1')]
            row['below_switch'] = [v for v in c['violations'] if v.startswith('P2')]
            row['stats']['switch'] = {k: c[k] for k in ('equal', 'loose', 'loop_refused_alone', 'both_refused')}
        # the independent sweep against the VM's own written-out reading
        fi = rep['flat_inline']
        s = {'record_findings': len(sw['record_findings']), 'qubit_conflicts': len(sw['qubit_conflicts']), 'unsupported': len(sw['unsupported'])}
        if validated(fi) and not sw['unsupported']:
            below = []
            if fi['peak_qubits_upper_bound'] < sw['peak_qubits']:
                below.append('peak qubits %d < sweep %d' % (fi['peak_qubits_upper_bound'], sw['peak_qubits']))
            if int(fi['runtime_upper_bound_ns']) < sw['runtime_ns']:
                below.append('runtime %s < sweep %d' % (fi['runtime_upper_bound_ns'], sw['runtime_ns']))
            for k, v in sw['services'].items():
                if fi['service_reservations'].get(k, 0) < v:
                    below.append('%s %d < sweep %d' % (k, fi['service_reservations'].get(k, 0), v))
            s['vm_flat_below_sweep'] = below
            s['vm_flat_equals_sweep'] = (fi['peak_qubits_upper_bound'] == sw['peak_qubits'] and int(fi['runtime_upper_bound_ns']) == sw['runtime_ns']
                                         and all(fi['service_reservations'].get(k, 0) == v for k, v in sw['services'].items()))
            s['vm_flat_validates_sweep_objects'] = bool(sw['record_findings'] or sw['qubit_conflicts'])
        row['sweep'] = s
        rows.append(row)
    return rows


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--vm', required=True)
    ap.add_argument('--generator', required=True, choices=sorted(GENERATORS))
    ap.add_argument('--count', type=int, default=100)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--out', required=True)
    ap.add_argument('--configs', default=','.join(c[0] for c in CONFIGS))
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--switch', action='append', default=[])
    ap.add_argument('--oracle-switch', action='append', default=[])
    a = ap.parse_args(argv)
    configs = a.configs.split(',')
    switches = dict(x.split('=', 1) for x in a.switch)
    oracle_switches = dict(x.split('=', 1) for x in a.oracle_switch)
    rnd = random.Random(a.seed)
    cases = []
    for case in GENERATORS[a.generator](rnd):
        cases.append(case)
        if len(cases) >= a.count:
            break
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(a.jobs) as pool:
        results = list(pool.map(lambda c: one(c, a.vm, configs, switches, oracle_switches), cases))
    stats = Counter()
    bad = 0
    report = []
    for i, (case, rows) in enumerate(zip(cases, results)):
        report.append({'case': i, 'name': case.name, 'meta': case.meta, 'rows': rows})
        for row in rows:
            v = row['verdicts']
            stats['runs'] += 1
            stats['written-out (flat_inline) verdict: ' + v['flat_inline']] += 1
            if v['flat_inline'] != 'ok':
                stats['written-out forms refused'] += 1
                if v['flat_inline'] in RECORD_CODES or 'RECORD' in v['flat_inline'] or 'DECOD' in v['flat_inline']:
                    stats['written-out forms refused for a record reason'] += 1
            for oracle, st in row['stats'].items():
                for k in ('equal', 'loop_refused_alone', 'both_refused'):
                    if st[k]:
                        stats['%s: %s' % (oracle, k)] += 1
                if st['loose']:
                    stats['%s: loop figures above' % oracle] += 1
            s = row['sweep']
            if row.get('below_switch'):
                stats['switch: loop figure below the switched-off figure (not a violation)'] += 1
            if s.get('vm_flat_below_sweep'):
                stats['VM written-out form BELOW the independent sweep'] += 1
                print('SWEEP', i, case.name, row['config'], s['vm_flat_below_sweep'])
            if s.get('vm_flat_equals_sweep'):
                stats['VM written-out form equals the independent sweep'] += 1
            if s.get('vm_flat_validates_sweep_objects'):
                stats['VM validates a written-out form the sweep objects to'] += 1
            if s['unsupported']:
                stats['sweep could not read every statement'] += 1
            if row['violations']:
                bad += 1
                stats['VIOLATIONS'] += 1
                print('VIOLATION', i, case.name, case.meta, row['config'], v)
                for x in row['violations']:
                    print('   ', x)
                d = out / ('case%04d_%s' % (i, case.name))
                d.mkdir(exist_ok=True)
                (d / 'loop.sysprog').write_text(case.loop(), encoding='utf-8', newline='')
                (d / 'flat_calls.sysprog').write_text(case.flat_calls(), encoding='utf-8', newline='')
                (d / 'flat_inline.sysprog').write_text(case.flat_inline(), encoding='utf-8', newline='')
                (d / 'verdicts.json').write_text(json.dumps({'meta': case.meta, 'config': row['config'], 'verdicts': v, 'violations': row['violations']}, indent=1), encoding='utf-8')
    (out / 'report.json').write_text(json.dumps(report), encoding='utf-8')
    for k in sorted(stats):
        print('%7d  %s' % (stats[k], k))
    print('cases %d, configurations %d, violating runs %d' % (len(cases), len(configs), bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
