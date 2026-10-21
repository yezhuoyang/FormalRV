#!/usr/bin/env python3
"""One-at-a-time machine-parameter sweep of the Gidney 2025 reconstruction with the staged
(admission-controlled) compiler; the 2026-10-15 campaign ran FormalRV 815f6832.

Each point copies the q1054k machine of the listing of record, changes ONE input (a machine
field, a coefficient of the decoder-latency function, or a consistent pair of inputs), sets the
authored service ceilings of gadgets.sysspec to the tested machine capacity (the rule of the
2026-10-13 screen), recompiles the fixed cold .qec with the 31 options of the listing of record,
and judges the listing with the resource VM (--bounds-only, then --validate-resources, both with
--memory-tails, as the listing of record is judged). Notes: ../../Reports/Sensitivity_2026_10_15/README.md.

Usage (from anywhere; the work directory is $G25_SENSITIVITY_DIR, default
compiler/_scratch/g25-sensitivity, which .gitignore excludes):
  sweep.py prepare                     join the cold .qec of the point folder
  sweep.py baseline                    compile and judge the unchanged machine
  sweep.py run [--workers N] [--only AXIS[,AXIS]] [--priority P] [--mode bounds|validate]
  sweep.py headroom [--until-done LOG] VM capacity refusal -> <service>-headroom, recompile
  sweep.py validate [--workers N] [--only AXES] [--first AXES] [--until-done LOG]
  sweep.py status | list | point AXIS VALUE [MODE]
Memory: a compile peaks near 3.7 GB and a full validation near 5.8 GB; on 24 GB run at most three
at once, or the OS compresses memory and the compiler's heap-budget collections slow sharply.
"""
import hashlib, json, os, re, subprocess, sys, threading, time, signal
from pathlib import Path

W = next(q for q in Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())
R = Path(os.environ.get('G25_SENSITIVITY_DIR', W / 'compiler' / '_scratch' / 'g25-sensitivity')).resolve()
POINT = W / 'FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows'
COLD = R / 'cold.qec'
INPUTS = W / 'FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs'
BASE_MACHINE = POINT / 'local_q1054k.machine'
BASE_SPEC = W / 'FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws/gadgets.sysspec'
COMPILER = W / 'compiler/_build/default/bin/qec_sys_staged.exe'
VM = W / 'ftq_vm/ocaml/_build/default/resource_vm.exe'
OPTS = ('pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,'
        'trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,'
        'dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,'
        'stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode,memory-tails,late-prep,wide-loops,'
        'guard-windows')
COMPILE_ENV = {'FORMALRV_HEAP_BUDGET_MB': '1600', 'OCAMLRUNPARAM': 's=8M,o=60',
               'SYSC_PROFILE': '1', 'SYSC_CLEAN_MEMO': '1'}
VM_ENV = {'OCAMLRUNPARAM': 's=8M,o=60', 'FORMALRV_VM_ACTUAL_SERVICES': '1',
          'FORMALRV_VM_STRUCTURE_LIMIT': '4000000000', 'FORMALRV_VM_ABSTRACT_TABLE_ARGS': '1'}
RSS_CAP_KB = {'compile': 9 * 1024 * 1024, 'vm': 12 * 1024 * 1024}

# Service ceilings authored in gadgets.sysspec that echo a machine capacity.
SPEC_CEILING = {'max_parallel_gates': 'gates', 'factories': 'factories', 'decoders': 'decoders',
                'classical_data_bandwidth': 'classical_data_bandwidth',
                'qubit_routing_bandwidth': 'qubit_routing_bandwidth', 'ancilla_bandwidth': 'ancilla_bandwidth'}

# axis id -> (machine field or model coefficient, baseline, grid of tested values, priority per value)
# Priority 0: the +/-10% endpoints of the 2026-10-13 screen; 1: the next pair; 2: the extremes.
AXES = {
    'qubits':                 ('qubits', 1054000, [1011840, 1022380, 1032920, 1036000, 1040000, 1043460, 1048000, 1064000, 1075080, 1106700, 1159400, 1317500]),
    'max_parallel_gates':     ('max_parallel_gates', 461136, [230568, 276682, 322795, 368909, 415022, 507250, 576420, 691704]),
    'factories':              ('factories', 6, [2, 3, 4, 5, 7, 8, 10, 12]),
    'decoders':               ('decoders', 1550, [930, 1085, 1240, 1395, 1705, 1938, 2325, 3100]),
    'decoder_bandwidth':      ('decoder_bandwidth', 624, [500, 562, 593, 655, 686, 780, 936]),
    'decoder_window_rounds':  ('decoder_window_rounds', 10, [6, 7, 8, 9, 11, 12, 14, 16]),
    'classical_data_bandwidth': ('classical_data_bandwidth', 922272, [783931, 806988, 830044, 876158, 968385, 1014499, 1152840, 1383408, 1844544]),
    'qubit_routing_bandwidth': ('qubit_routing_bandwidth', 121680, [85176, 97344, 109512, 115596, 127764, 133848, 152100, 182520]),
    'ancilla_bandwidth':      ('ancilla_bandwidth', 1844544, [1106726, 1291181, 1475635, 1660090, 2028998, 2305680, 2766816]),
    'gate1q_ns':              ('gate1q_ns', 25, [15, 20, 23, 28, 30, 35]),
    'gate2q_ns':              ('gate2q_ns', 50, [30, 40, 45, 55, 60, 70]),
    'measure_ns':             ('measure_ns', 550, [400, 450, 495, 525, 575, 605, 650, 750]),
    'reset_ns':               ('reset_ns', 250, [150, 200, 225, 275, 300, 350]),
    'route_latency_ns':       ('route_latency_ns', 100, [50, 75, 90, 110, 125, 150, 200]),
    'decoder_latency_ns':     ('decoder_latency_ns', 10000, [2000, 5000, 7000, 8000, 9000, 11000, 12000, 15000]),
    'magic_state_latency_ns': ('magic_state_latency_ns', 150000, [100000, 120000, 135000, 165000, 180000, 200000, 225000, 300000]),
    'pauli_frame_update_ns':  ('pauli_frame_update_ns', 40, [20, 30, 36, 44, 50, 60]),
    'decoder_model_overhead': ('model_overhead', 10000, [5000, 8000, 9000, 11000, 12000, 15000]),
    'decoder_model_slope':    ('model_slope', 1000, [800, 900, 950, 1050, 1100, 1250]),
    # Consistent decoder machines: the declared latency function F(n) = L + 1000*n/B is the VM's
    # maintenance job time L + ceil(1000*n/B) only when L = decoder_latency_ns and B = decoder_bandwidth.
    'decoder_bandwidth_coupled': ('coupled_bandwidth', 624, [400, 500, 530, 545, 562, 593, 655, 686, 780, 936, 1248]),
    'decoder_latency_coupled':   ('coupled_latency', 10000, [2000, 5000, 8000, 9000, 11000, 12000, 15000, 20000]),
    # Faster or slower CCZ-type factories: the machine's magic-state hold and the CCZ/AutoCCZ contract
    # latency change together (the hold must cover the contract latency; |Y+>/T `spec factory` unchanged).
    # Optional capacity: the baseline machine declares none; the reference is the baseline listing's
    # reported live-bit peak (945,390,764,857,915 bits), as in the 2026-10-13 study.
    'classical_memory':       ('classical_memory', 945390764857915, [472695382428958, 850851688372124, 935936857209336, 954844672506494, 1039929841343707, 1418086147286872, 1890781529715830]),
    'magic_state_latency_coupled': ('coupled_magic', 150000, [75000, 100000, 120000, 135000, 165000, 180000, 225000, 300000]),
}


def priority(base, x):
    r = x / base
    d = abs(r - 1)
    if 0.07 <= d <= 0.13 or (isinstance(base, int) and base <= 16 and abs(x - base) == 1):
        return 0
    if d < 0.3:
        return 1
    return 2


def md5(path):
    h = hashlib.md5()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


MODEL_RE = re.compile(r'decoder_latency_model:\s*(\d+)\s*\+\s*(\d+)\*n/(\d+)\s*ns')


def set_field(text, field, value):
    pat = re.compile(r'(\b' + re.escape(field) + r':\s*)(\d+)(\s)')
    out, n = pat.subn(lambda m: m.group(1) + str(value) + m.group(3), text, count=1)
    assert n == 1, field
    return out


def make_machine(field, value):
    text = BASE_MACHINE.read_text()
    if field == 'coupled_bandwidth':
        text = set_field(text, 'decoder_bandwidth', value)
        m = MODEL_RE.search(text)
        return text[:m.start()] + f'decoder_latency_model: {m.group(1)} + {m.group(2)}*n/{value} ns' + text[m.end():]
    if field == 'classical_memory':
        i = text.index('}')
        return text[:i].rstrip() + f', classical_memory: {value} bits ' + text[i:]
    if field == 'coupled_magic':
        text = set_field(text, 'magic_state_latency_ns', value)
        out = []
        for block in re.split(r'(?=\nspec )', text):
            if block.startswith('\nspec factory_ccz:') or block.startswith('\nspec factory_autoccz:'):
                block, n = re.subn(r'(\blatency:\s*)(\d+)(\s)', lambda m: m.group(1) + str(value) + m.group(3), block, count=1)
                assert n == 1
            out.append(block)
        return ''.join(out)
    if field == 'coupled_latency':
        text = set_field(text, 'decoder_latency_ns', value)
        m = MODEL_RE.search(text)
        return text[:m.start()] + f'decoder_latency_model: {value} + {m.group(2)}*n/{m.group(3)} ns' + text[m.end():]
    if field in ('model_overhead', 'model_slope'):
        m = MODEL_RE.search(text)
        a, b, c = m.group(1), m.group(2), m.group(3)
        if field == 'model_overhead':
            a = str(value)
        else:
            b = str(value)
        new = f'decoder_latency_model: {a} + {b}*n/{c} ns'
        out = text[:m.start()] + new + text[m.end():]
    else:
        pat = re.compile(r'(\b' + re.escape(field) + r':\s*)(\d+)(\s)')
        out, n = pat.subn(lambda m: m.group(1) + str(value) + m.group(3), text, count=1)
        assert n == 1, field
    return out


def make_spec(field, value):
    text = BASE_SPEC.read_text()
    if field not in SPEC_CEILING:
        return text
    key = SPEC_CEILING[field]
    pat = re.compile(r'(\b' + re.escape(key) + r':\s*)(\d+)(\s)')
    out, n = pat.subn(lambda m: m.group(1) + str(value) + m.group(3), text)
    assert n > 0, key
    return out


def point_dir(axis, value):
    return R / 'points' / axis / str(value)


def run_proc(argv, env_extra, cwd, out_path, err_path, cap_kb):
    env = dict(os.environ)
    env.update(env_extra)
    t0 = time.time()
    with open(out_path, 'wb') as fo, open(err_path, 'wb') as fe:
        p = subprocess.Popen(argv, cwd=cwd, env=env, stdout=fo, stderr=fe)
        peak = [0]
        killed = [None]

        def watch():
            while p.poll() is None:
                try:
                    rss = int(subprocess.run(['ps', '-o', 'rss=', '-p', str(p.pid)], capture_output=True,
                                             text=True).stdout.strip() or 0)
                except ValueError:
                    rss = 0
                peak[0] = max(peak[0], rss)
                if rss > cap_kb:
                    killed[0] = f'rss {rss} kB above cap {cap_kb} kB'
                    p.send_signal(signal.SIGKILL)
                    return
                time.sleep(3)
        th = threading.Thread(target=watch, daemon=True)
        th.start()
        _, status, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    return {'argv': [str(a) for a in argv], 'env': env_extra, 'exit': p.returncode,
            'elapsed_s': round(time.time() - t0, 2), 'cpu_s': round(ru.ru_utime + ru.ru_stime, 2),
            'maxrss_bytes': ru.ru_maxrss, 'sampled_peak_rss_kb': peak[0], 'killed': killed[0]}


def tail(path, n=12):
    try:
        lines = Path(path).read_text(errors='replace').splitlines()
    except FileNotFoundError:
        return []
    return lines[-n:]


def now():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def stage_compile(axis, value, d):
    """Compile one point; returns the compile record (cached in compile.json)."""
    cpath = d / 'compile.json'
    if cpath.exists():
        return json.loads(cpath.read_text())
    field, base, _ = AXES[axis]
    d.mkdir(parents=True, exist_ok=True)
    (d / 'point.machine').write_text(make_machine(field, value))
    (d / 'point.sysspec').write_text(make_spec(field, value))
    rec = {'axis': axis, 'field': field, 'baseline_value': base, 'value': value,
           'multiplier': value / base, 'machine_md5': md5(d / 'point.machine'),
           'sysspec_md5': md5(d / 'point.sysspec'), 'inputs_md5': md5(INPUTS), 'cold_qec_md5': md5(COLD),
           'compiler_commit': '815f6832', 'options': OPTS, 'started_utc': now()}
    listing = d / 'point.sysprog'
    argv = [COMPILER, COLD, '--machine', d / 'point.machine', '--system-spec', d / 'point.sysspec',
            '--maintenance', 'background', '--point', INPUTS, '-o', listing, '--opt', OPTS]
    c = run_proc(argv, COMPILE_ENV, W, d / 'compile.stdout.log', d / 'compile.stderr.log', RSS_CAP_KB['compile'])
    rec['run'] = c
    rec['ok'] = c['exit'] == 0 and listing.exists()
    if rec['ok']:
        rec['listing_md5'] = md5(listing)
        rec['listing_bytes'] = listing.stat().st_size
    else:
        rec['outcome'] = 'compiler_refusal' if not c['killed'] else 'infrastructure_stop'
        rec['reason'] = '\n'.join(l for l in tail(d / 'compile.stderr.log', 40) if not l.startswith('[sysc]')
                                  and 'real' not in l)[-2000:] or '\n'.join(tail(d / 'compile.stderr.log', 4))
    # the compiler's own summary lines (C6 capacity/qubits) and admission-control re-plans
    rec['compiler_summary'] = [l for l in (d / 'compile.stdout.log').read_text(errors='replace').splitlines()
                               if l.startswith(('C6 capacity', 'C6 qubits'))]
    rec['admission_control'] = [l for l in (d / 'compile.stderr.log').read_text(errors='replace').splitlines()
                                if 'admission control' in l][:20]
    rec['finished_utc'] = now()
    cpath.write_text(json.dumps(rec, indent=1))
    return rec


def stage_vm(d, mode):
    """Judge the point's listing; mode 'bounds' (RESOURCE_BOUND) or 'validate' (RESOURCE_VALIDATED)."""
    vpath = d / f'vm_{mode}.result.json'
    if vpath.exists():
        return json.loads(vpath.read_text())
    listing = d / 'point.sysprog'
    flag = '--bounds-only' if mode == 'bounds' else '--validate-resources'
    vargv = [VM, listing, '--json', flag, '--memory-tails', '--provenance',
             '--machine', d / 'point.machine', '--inputs', INPUTS]
    v = run_proc(vargv, VM_ENV, W, d / f'vm_{mode}.json', d / f'vm_{mode}.stderr.log', RSS_CAP_KB['vm'])
    rec = {'mode': mode, 'run': v, 'started_utc': now()}
    try:
        vj = json.loads((d / f'vm_{mode}.json').read_text())
    except Exception as e:
        vj = None
        rec['parse_error'] = str(e)
    if vj is None:
        rec['outcome'] = 'infrastructure_stop' if v['killed'] else 'vm_error'
        rec['reason'] = '\n'.join(tail(d / f'vm_{mode}.stderr.log', 6))
    else:
        rec['status'] = vj.get('status')
        rec['code'] = vj.get('code') or vj.get('error_code')
        rec['runtime_ns'] = vj.get('runtime_upper_bound_ns')
        rec['peak_qubits'] = vj.get('peak_qubits_upper_bound')
        rec['service_reservations'] = vj.get('service_reservations')
        rec['classical_memory_peak_bits'] = vj.get('classical_memory_peak_bits')
        rec['full_resource_validation'] = vj.get('full_resource_validation')
        rec['record_rewritten_before_read'] = ((vj.get('protocol_findings') or {})
                                               .get('record_rewritten_before_read') or {}).get('count')
        rec['vm_cpu_seconds'] = vj.get('cpu_seconds')
        rec['listing_md5'] = (vj.get('provenance') or {}).get('listing_md5')
        rec['maintenance_decode'] = vj.get('maintenance_decode')
        if vj.get('status') == 'RESOURCE_VALIDATED':
            rec['outcome'] = 'vm_resource_validated'
        elif vj.get('status') == 'RESOURCE_BOUND':
            rec['outcome'] = 'vm_conditional_bound'
        else:
            rec['outcome'] = 'vm_refusal'
            rec['reason'] = vj.get('reason') or vj.get('message') or vj.get('detail') or json.dumps(vj)[:800]
    rec['finished_utc'] = now()
    vpath.write_text(json.dumps(rec, indent=1))
    return rec


def run_point(axis, value, mode='bounds'):
    d = point_dir(axis, value)
    c = stage_compile(axis, value, d)
    if not c['ok']:
        return {'outcome': c['outcome']}
    return stage_vm(d, mode)


def all_points(only=None, max_priority=9):
    pts = []
    for axis, (field, base, grid) in AXES.items():
        if only and axis not in only:
            continue
        for x in grid:
            p = priority(base, x)
            if p <= max_priority:
                pts.append((p, abs(x / base - 1), axis, x))
    pts.sort()
    return [(a, x) for _, _, a, x in pts]


def cmd_run(args):
    workers = 3
    only = None
    maxp = 9
    mode = 'bounds'
    i = 0
    while i < len(args):
        if args[i] == '--workers':
            workers = int(args[i + 1]); i += 2
        elif args[i] == '--only':
            only = set(args[i + 1].split(',')); i += 2
        elif args[i] == '--priority':
            maxp = int(args[i + 1]); i += 2
        elif args[i] == '--mode':
            mode = args[i + 1]; i += 2
        else:
            raise SystemExit('unknown arg ' + args[i])

    def pending(p):
        d = point_dir(*p)
        if (d / f'vm_{mode}.result.json').exists():
            return False
        c = d / 'compile.json'
        return not (c.exists() and not json.loads(c.read_text())['ok'])
    queue = [p for p in all_points(only, maxp) if pending(p)]
    lock = threading.Lock()
    print(f'{len(queue)} points queued, {workers} workers, vm mode {mode}', flush=True)

    def worker(k):
        while True:
            with lock:
                if not queue:
                    return
                axis, x = queue.pop(0)
            t0 = time.time()
            try:
                r = run_point(axis, x, mode)
                msg = f"{r.get('outcome')} runtime={r.get('runtime_ns')} peak={r.get('peak_qubits')}"
            except Exception as e:
                msg = f'driver error {e!r}'
            print(f'[w{k}] {axis}={x}: {msg} ({time.time() - t0:.0f} s)', flush=True)
            time.sleep(5)

    ths = [threading.Thread(target=worker, args=(k,)) for k in range(workers)]
    for k, t in enumerate(ths):
        t.start()
        time.sleep(20)  # stagger the memory peaks
    for t in ths:
        t.join()
    print('done', flush=True)


def headroom_last(d):
    """The last attempt of the headroom loop (its directory and record), if any."""
    hdir = d / 'headroom'
    if not hdir.exists():
        return None, None
    ks = sorted((int(p.name) for p in hdir.iterdir() if p.name.isdigit() and (p / 'compile.json').exists()))
    if not ks:
        return None, None
    hd = hdir / str(ks[-1])
    c = json.loads((hd / 'compile.json').read_text())
    if not c['ok']:
        return hd, c
    for mode in ('validate', 'bounds'):
        p = hd / f'vm_{mode}.result.json'
        if p.exists():
            r = json.loads(p.read_text())
            r['headroom'] = c['headroom']
            r['headroom_dir'] = str(hd)
            return hd, r
    return hd, None


def best(d):
    """The strongest VM evidence recorded for a point, else its compile refusal."""
    vb = d / 'vm_bounds.result.json'
    if vb.exists() and json.loads(vb.read_text()).get('outcome') == 'vm_refusal':
        hd, hr = headroom_last(d)
        if hr is not None and hr.get('runtime_ns'):
            return hr
    for mode in ('validate', 'bounds'):
        p = d / f'vm_{mode}.result.json'
        if p.exists():
            r = json.loads(p.read_text())
            if mode == 'validate' and r['outcome'] in ('infrastructure_stop', 'vm_error') and (d / 'vm_bounds.result.json').exists():
                continue
            return r
    c = d / 'compile.json'
    if c.exists():
        cr = json.loads(c.read_text())
        if not cr['ok']:
            return cr
    return None


def cmd_status():
    b = best(R / 'baseline')
    b = b and b.get('runtime_ns')
    for axis, (field, bv, grid) in AXES.items():
        row = []
        for x in grid:
            r = best(point_dir(axis, x))
            if r is None:
                row.append(f'{x}:-')
            elif r.get('runtime_ns') and b:
                tag = {'vm_resource_validated': 'V', 'vm_conditional_bound': 'B'}.get(r['outcome'], r['outcome'])
                row.append(f"{x}:{(r['runtime_ns'] / b - 1) * 100:+.2f}%{tag}")
            else:
                row.append(f"{x}:{r.get('outcome')}")
        print(axis, ' '.join(row))


HEADROOM_OPT = {'classical_data_bandwidth': 'classical-headroom', 'decoders': 'decoder-headroom',
                'max_parallel_gates': 'gate-headroom', 'qubit_routing_bandwidth': 'routing-headroom',
                'ancilla_bandwidth': 'ancilla-headroom'}
CAP_RE = re.compile(r'^(\w+): reservation (\d+) exceeds limit (\d+)')


def headroom_retry(axis, value, max_rounds=3):
    """The admission-control workflow of FormalRV f4926a7f: a VM capacity refusal sets the
    `<service>-headroom=K` planning input; the same machine is compiled again with K held back.
    Attempts live in <point>/headroom/<k>/ with their own records; returns the last record."""
    d = point_dir(axis, value)
    vb = d / 'vm_bounds.result.json'
    if not vb.exists():
        return None
    r = json.loads(vb.read_text())
    held = {}
    for k in range(1, max_rounds + 1):
        if r.get('outcome') != 'vm_refusal' or r.get('code') != 'CAPACITY_NOT_ADMITTED':
            return r
        m = CAP_RE.match(r.get('reason') or '')
        if not m or m.group(1) not in HEADROOM_OPT:
            return r
        svc, res, lim = m.group(1), int(m.group(2)), int(m.group(3))
        held[svc] = held.get(svc, 0) + (res - lim)
        extra = ','.join(f'{HEADROOM_OPT[s]}={v}' for s, v in sorted(held.items()))
        hd = d / 'headroom' / str(k)
        if not (hd / 'compile.json').exists():
            field, base, _ = AXES[axis]
            hd.mkdir(parents=True, exist_ok=True)
            (hd / 'point.machine').write_text(make_machine(field, value))
            (hd / 'point.sysspec').write_text(make_spec(field, value))
            listing = hd / 'point.sysprog'
            argv = [COMPILER, COLD, '--machine', hd / 'point.machine', '--system-spec', hd / 'point.sysspec',
                    '--maintenance', 'background', '--point', INPUTS, '-o', listing, '--opt', OPTS + ',' + extra]
            c = run_proc(argv, COMPILE_ENV, W, hd / 'compile.stdout.log', hd / 'compile.stderr.log',
                         RSS_CAP_KB['compile'])
            rec = {'axis': axis, 'value': value, 'headroom': held.copy(), 'extra_options': extra,
                   'machine_md5': md5(hd / 'point.machine'), 'sysspec_md5': md5(hd / 'point.sysspec'),
                   'run': c, 'ok': c['exit'] == 0 and listing.exists(), 'finished_utc': now(),
                   'admission_control': [l for l in (hd / 'compile.stderr.log').read_text(errors='replace')
                                         .splitlines() if 'admission control' in l][:20]}
            if rec['ok']:
                rec['listing_md5'] = md5(listing)
            else:
                rec['outcome'] = 'compiler_refusal'
                rec['reason'] = '\n'.join(l for l in tail(hd / 'compile.stderr.log', 40)
                                          if not l.startswith(('[sysc]', '[c2]')))[-1500:]
            (hd / 'compile.json').write_text(json.dumps(rec, indent=1))
        c = json.loads((hd / 'compile.json').read_text())
        if not c['ok']:
            return c
        r = stage_vm(hd, 'bounds')
        r['headroom'] = held.copy()
    return r


def cmd_headroom(args):
    """Run the headroom loop on every point whose bounds verdict is a capacity refusal of a
    service with a headroom option; rescans until the pass-1 log says done."""
    stop_file = Path(args[args.index('--until-done') + 1]) if '--until-done' in args else None
    seen = set()
    while True:
        todo = []
        for axis, x in all_points():
            vb = point_dir(axis, x) / 'vm_bounds.result.json'
            if (axis, x) in seen or not vb.exists():
                continue
            r = json.loads(vb.read_text())
            m = CAP_RE.match(r.get('reason') or '')
            if r.get('code') == 'CAPACITY_NOT_ADMITTED' and m and m.group(1) in HEADROOM_OPT:
                todo.append((axis, x))
        for axis, x in todo:
            seen.add((axis, x))
            t0 = time.time()
            r = headroom_retry(axis, x)
            print(f"[h] {axis}={x}: {r.get('outcome')} runtime={r.get('runtime_ns')} headroom={r.get('headroom')} "
                  f"({time.time() - t0:.0f} s)", flush=True)
        if not todo:
            if stop_file is None or (stop_file.exists() and stop_file.read_text().rstrip().endswith('done')):
                break
            time.sleep(120)
    print('headroom done', flush=True)


def cmd_validate(args):
    """Upgrade finished points: full validation of every listing whose bounds-only verdict is a bound.
    Picks only points already compiled and judged, so it never races the compile workers; it keeps
    rescanning until no candidate is left and `--until-file` (the pass-1 log's 'done') is reached."""
    workers = int(args[args.index('--workers') + 1]) if '--workers' in args else 1
    first = args[args.index('--first') + 1].split(',') if '--first' in args else []
    stop_file = Path(args[args.index('--until-done') + 1]) if '--until-done' in args else None
    lock = threading.Lock()
    taken = set()

    only = set(args[args.index('--only') + 1].split(',')) if '--only' in args else None

    def candidates():
        """(axis, value, directory) whose best evidence is a conditional bound: the point's own
        listing, or the admitted listing of its headroom loop."""
        out = []
        for axis, x in all_points(only):
            if (axis, x) in taken:
                continue
            r = best(point_dir(axis, x))
            if r is None or r.get('outcome') != 'vm_conditional_bound':
                continue
            dd = Path(r['headroom_dir']) if r.get('headroom_dir') else point_dir(axis, x)
            # skip finished points and points another validator is writing (its verdict file exists)
            if not (dd / 'vm_validate.result.json').exists() and not (dd / 'vm_validate.json').exists():
                out.append((0 if axis in first else 1, axis, x, str(dd)))
        return [(a, x, Path(dd)) for _, a, x, dd in sorted(out)]

    def worker(k):
        while True:
            with lock:
                c = candidates()
                if not c:
                    done = stop_file is None or (stop_file.exists() and stop_file.read_text().rstrip().endswith('done'))
                    nxt = None
                else:
                    nxt = c[0]
                    taken.add(nxt[:2])
            if nxt is None:
                if done:
                    return
                time.sleep(60)
                continue
            t0 = time.time()
            r = stage_vm(nxt[2], 'validate')
            print(f"[v{k}] {nxt[0]}={nxt[1]}: {r.get('outcome')} runtime={r.get('runtime_ns')} "
                  f"({time.time() - t0:.0f} s, {r['run']['maxrss_bytes'] / 2**30:.1f} GiB)", flush=True)

    ths = [threading.Thread(target=worker, args=(k,)) for k in range(workers)]
    for t in ths:
        t.start()
        time.sleep(30)
    for t in ths:
        t.join()
    print('validate done', flush=True)


def cmd_prepare():
    """Join the point folder's cold .qec through the shared stage reader (docs/design/PROGRAM_STAGE_FOLDERS.md)."""
    R.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(W / 'scripts'))
    from program_sources import read_program
    COLD.write_text(read_program(POINT / 'Gidney2025.qec'), encoding='utf-8', newline='')
    print(COLD, md5(COLD), '(the listing of record was compiled from c537e62f2cab560addf8e6f943775b7a)')


def cmd_baseline():
    """Compile and judge the unchanged machine (both VM modes) into <work dir>/baseline."""
    d = R / 'baseline'
    d.mkdir(parents=True, exist_ok=True)
    (d / 'point.machine').write_text(BASE_MACHINE.read_text())
    (d / 'point.sysspec').write_text(BASE_SPEC.read_text())
    listing = d / 'point.sysprog'
    if not (d / 'compile.json').exists():
        argv = [COMPILER, COLD, '--machine', d / 'point.machine', '--system-spec', d / 'point.sysspec',
                '--maintenance', 'background', '--point', INPUTS, '-o', listing, '--opt', OPTS]
        c = run_proc(argv, COMPILE_ENV, W, d / 'compile.stdout.log', d / 'compile.stderr.log', RSS_CAP_KB['compile'])
        rec = {'axis': 'baseline', 'field': None, 'value': None, 'machine_md5': md5(d / 'point.machine'),
               'sysspec_md5': md5(d / 'point.sysspec'), 'inputs_md5': md5(INPUTS), 'cold_qec_md5': md5(COLD),
               'options': OPTS, 'run': c, 'ok': c['exit'] == 0 and listing.exists(), 'finished_utc': now(),
               'compiler_summary': [l for l in (d / 'compile.stdout.log').read_text(errors='replace').splitlines()
                                    if l.startswith(('C6 capacity', 'C6 qubits'))],
               'admission_control': [l for l in (d / 'compile.stderr.log').read_text(errors='replace').splitlines()
                                     if 'admission control' in l]}
        if rec['ok']:
            rec['listing_md5'] = md5(listing)
        (d / 'compile.json').write_text(json.dumps(rec, indent=1))
    c = json.loads((d / 'compile.json').read_text())
    print('baseline listing', c.get('listing_md5'), '(listing of record: 435ce8a55ae9537720dda18fdfa7cb87)')
    for mode in ('bounds', 'validate'):
        r = stage_vm(d, mode)
        print(mode, r.get('outcome'), r.get('runtime_ns'), r.get('peak_qubits'))


if __name__ == '__main__':
    if sys.argv[1] == 'prepare':
        cmd_prepare()
        sys.exit(0)
    if sys.argv[1] == 'baseline':
        cmd_baseline()
        sys.exit(0)
    if sys.argv[1] == 'validate':
        cmd_validate(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1] == 'headroom':
        cmd_headroom(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1] == 'run':
        cmd_run(sys.argv[2:])
    elif sys.argv[1] == 'status':
        cmd_status()
    elif sys.argv[1] == 'point':
        print(json.dumps(run_point(sys.argv[2], int(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else 'bounds'), indent=1)[:3000])
    elif sys.argv[1] == 'list':
        for a, x in all_points():
            print(a, x, priority(AXES[a][1], x))
