"""Collect the GE2021 baseline, the machine sweep and the VM verdicts; compute the report's tables and values.

usage: python make_tables.py [--json OUT.json]      prints the table of section 6.2 and the pending points

As a module: `build()` returns (values, rows): `values` maps every placeholder of report_template.md to its
text, or to None when the result it needs is not there yet (fill_report.py prints those as "pending").

Inputs (all read-only; G = the folder above this one):
  baseline     G/g3/out.sysprog (listing), G/g3/span.txt (fast_span: program end and top-level calls),
               G/g3/report.json (the compiler's --report), G/g3/compile.stdout (its check lines),
               G/g3/vm.json (the VM's verdict; last JSON line; may be empty or missing)
  sweep        G/points_v2.json (47 points + "base"); G/sweep3/<point>/done.json (name, point, machine, rc,
               runtime_ns, days, md5, log_tail), span.txt, out.sysprog
  VM verdicts  G/sweep3_vm/<point>.json (as the VM prints it); missing = compiler-checked only
  section 2    G/sweep3/section2/ (same layout), verdict G/sweep3_vm/section2.json
  admission    HERE/admission3/<point>.json, written by fill_report.py (scripts/machine_admission/admission.py
               through admission_shim.py)
  terms        HERE/terms/<point>.txt, written by fill_report.py (limits/fast_span.py --terms gLaRwAtLoaded)
  previous     G/sweep_v2/<point>/done.json: the sweep of the 16.30 d listing of 2026-10-04 on the section-2
               machine, for the "previous listing" comparison only

Per lookup addition (unchanged definition): the span of the top-level call of gModExpIdealLoaded, read from
fast_span's per-call lines (span.txt), divided by 506,616 lookup additions.
Paper column (unchanged mapping, ours): the paper's script at its RSA-2048 design (d = 27, windows 5/5),
hours per run = 0.298379 * reaction[us] + 2.062381 * cycle[us], with cycle := the compiled round and
reaction := decoder_latency_ns.
"""
import json, math, os, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
G = HERE.parent
ROOT = next(q for q in HERE.parents if (q / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program

RUNTIME = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap'
BASE_MACHINE = RUNTIME / 'paper_title.machine'
SECTION2_MACHINE = RUNTIME / 'paper_route100.machine'
G3 = G / 'g3'
SWEEP = G / os.environ.get('TABLE_SWEEP', 'sweep3')
SWEEP_VM = G / os.environ.get('TABLE_VM', 'sweep3_vm')
PREV = G / 'sweep_v2'
PREV_BASE_NS = 1408696391683647                     # the 16.30 d listing of 2026-10-04 (section-2 machine)
ADM = HERE / 'admission3'
try:   # the idle verdicts of the previous sweep (G/mem_admission/admission_v2.json): its points that could not run
    PREV_IDLE_NO = {k for k, a in json.loads((G / 'mem_admission/admission_v2.json').read_text(encoding='utf-8'))['points'].items()
                    if (a.get('idle') or {}).get('fails_necessary')}
except (OSError, ValueError, KeyError):
    PREV_IDLE_NO = set()
TERMS = HERE / 'terms'

LA = 506_616                                         # lookup additions in our program
LA_PAPER = 505_965                                   # the script's count (one global ceiling, T12)
PAPER_H = 5.0461576                                  # the script's hours per run
PAPER_LA_S = 0.03590                                 # the script's seconds per lookup addition
NOT_PAPER_H = 7.0                                    # the section-2 walk-through's "approximately 7 hours"

ORDER = ["route_1", "route_10", "route_30", "base", "route_300", "route_1000", "route10_bw_x10",
         "routebw_x0.1", "routebw_x0.25", "routebw_x0.5", "routebw_x2", "routebw_x10",
         "declat_1000", "declat_100000", "decbw_x0.5", "decbw_2000", "decbw_x10",
         "decoders_2000", "decoders_x0.1", "decoders_x0.02",
         "magic_13500", "magic_67500", "magic_270000", "factories_1", "factories_14",
         "gates_x0.5", "gates_x2", "frame_10", "frame_400",
         "pargates_x0.1", "pargates_x0.02", "pargates_x0.001", "pargates_125000", "pargates_500000",
         "classbw_x0.1", "classbw_x0.02", "classbw_100GBps", "classbw_10GBps", "classbw_1GBps",
         "ancbw_x0.5", "ancbw_x0.1", "ancbw_x0.02", "board_half", "all_caps_x0.1",
         "paper_literal", "joint_x2", "optimistic", "pessimistic", "section2"]
SHORT = {"route_latency_ns": "route", "decoder_latency_ns": "decoder latency", "decoder_bandwidth": "decoder bandwidth",
         "magic_state_latency_ns": "magic latency", "qubit_routing_bandwidth": "routing bandwidth", "factories": "factories",
         "decoders": "decoders", "pauli_frame_update_ns": "frame update", "gate1q_ns": "1q gate", "gate2q_ns": "2q gate",
         "measure_ns": "measure", "reset_ns": "reset", "max_parallel_gates": "parallel gates",
         "classical_data_bandwidth": "classical bandwidth", "ancilla_bandwidth": "ancilla bandwidth", "qubits": "qubits",
         "decoder_window_rounds": "decoder window"}
SHORTSVC = {"max_parallel_gates": "gates", "decoders": "decoders", "classical_data_bandwidth": "classical",
            "ancilla_bandwidth": "ancilla", "qubit_routing_bandwidth": "routing", "qubits": "qubits",
            "decoder_throughput": "decoder throughput"}
PREV_LISTING = "the 16.30 d listing of 2026-10-04 on the section-2 machine"


# ------------------------------------------------------------------------------------- small readers

def jload(p):
    """A JSON file, or the last JSON line of a file the VM wrote; None when missing, empty or unreadable."""
    try:
        text = pathlib.Path(p).read_text(encoding='utf-8', errors='replace').strip()
    except OSError:
        return None
    if not text:
        return None
    try:
        return json.loads(text)
    except ValueError:
        for line in reversed(text.splitlines()):
            try:
                return json.loads(line)
            except ValueError:
                continue
    return None


def machine_fields(path):
    """{field: int} of a machine file's `machine { ... }` line, and its factory contracts {name: {field: int}}."""
    m, specs, name = {}, {}, None
    for line in pathlib.Path(path).read_text(encoding='utf-8').splitlines():
        s = line.strip()
        if s.startswith('machine {'):
            for e in s[s.index('{') + 1:s.rindex('}')].split(','):
                k, v = e.split(':', 1)
                m[k.strip()] = int(v.split()[0])
        elif s.startswith('spec '):
            name = s[5:].rstrip(':').strip()
        elif s.startswith('resource {') and name:
            specs[name] = {k.strip(): int(v.split()[0]) for k, v in (e.split(':', 1) for e in s[s.index('{') + 1:s.rindex('}')].split(','))}
            name = None
    return m, specs


def parse_span(path):
    """(program end ns, {callee: summed span ns}) from fast_span's output, or (None, {})."""
    try:
        t = pathlib.Path(path).read_text(encoding='utf-8', errors='replace')
    except OSError:
        return None, {}
    m = re.search(r'program end:\s*([\d,]+) ns', t)
    calls = {}
    for mm in re.finditer(r'\+\s*([\d,]+) ns\s+call (\w+)', t):
        calls[mm.group(2)] = calls.get(mm.group(2), 0) + int(mm.group(1).replace(',', ''))
    return (int(m.group(1).replace(',', '')) if m else None), calls


def listing_round(path):
    """The compiled round: `spec surfaceRound`'s runtime, else the maintenance contract's `round`; (ns, source)."""
    try:
        text = read_program(path)
    except OSError:
        return None, None
    m = re.search(r'^spec surfaceRound:\s*\n\s*resource \{ qubits: \d+ total, runtime: (\d+) ns', text, re.M)
    if m:
        return int(m.group(1)), 'spec surfaceRound'
    m = re.search(r'^spec maintenance:\s*\n\s*resource \{[^}]*\bround: (\d+) ns', text, re.M)
    if m:
        return int(m.group(1)), 'spec maintenance'
    return None, None


def printed_runtime(path, gadget):
    """The runtime a listing's `spec GADGET` prints (derive-contracts prints it at the point)."""
    try:
        text = read_program(path)
    except OSError:
        return None
    m = re.search(r'^spec ' + re.escape(gadget) + r':\s*\n\s*resource \{[^}]*\bruntime: (\d+) ns', text, re.M)
    return int(m.group(1)) if m else None


def point_machine(point):
    """The machine fields of a sweep point by the sweep's own rule (sweep3.py `machine`)."""
    if str(G / 'sweep3') not in sys.path:
        sys.path.insert(0, str(G / 'sweep3'))
    sys.dont_write_bytecode = True
    import sweep3
    return sweep3.machine(point)[1]


def find_key(d, key):
    """The first value of `key` anywhere in a nested JSON object."""
    if isinstance(d, dict):
        if key in d:
            return d[key]
        for v in d.values():
            r = find_key(v, key)
            if r is not None:
                return r
    elif isinstance(d, list):
        for v in d:
            r = find_key(v, key)
            if r is not None:
                return r
    return None


# ------------------------------------------------------------------------------------- formatting

def n(v):
    return f"{v:,}"


def fmt_change(k, v, base):
    if k.endswith('_ns'):
        return f"{SHORT[k]} {v:,} ns"
    if k in ('factories', 'decoders', 'decoder_bandwidth', 'decoder_window_rounds'):
        return f"{SHORT[k]} {v:,}"
    return f"{SHORT[k]} × {float(f'{v / base[k]:.3g}'):g}"


def describe(m, base):
    ch = [fmt_change(k, v, base) for k, v in m.items() if k in SHORT and base.get(k) != v]
    return "; ".join(ch) if ch else "none"


def share(v):
    s = 100 * v['program_plus_maintenance'] / v['capacity']
    return f"{s:.3f}%" if 99.95 <= s < 100 else f"{s:.1f}%"


def pct(a, b):
    return f"{100 * (a / b - 1):+.1f}%"


# ------------------------------------------------------------------------------------- terms of one lookup addition

_T = r'\(qecParam46 \+ wMul\)'
TERM_CLASSES = [   # (component, regex on fast_span's printed term); first match wins; the rest is "other"
    ('nodes', rf'^\((\d+) \* \(\(2 \^ {_T}\) - 1\)\)$'),
    ('leaf_main', rf'^\((\d+) \* \(2 \^ {_T}\)\)$'),
    ('leaf_frames', rf'^\((\d+) \* \(W \* \(2 \^ {_T}\)\)\)$'),
    ('leaf_decode', rf'^\(\(\(\(\d+ \* W\) \+ \d+\) / \d+\) \* \(2 \^ {_T}\)\)$'),
    ('leaf_cat', rf'^\((\d+) \* \(\(2 \^ {_T}\) \* rvCatLayers'),
    ('unlookup_grid', rf'^\((\d+) \* \(\(2 \^ \({_T} - \({_T} / 2\)\)\) \* \(2 \^ \({_T} / 2\)\)\)\)$'),
    ('adder_maj', r'^\((\d+) \* \(pieceLen - 2\)\)$'),
    ('adder_uma', r'^\((\d+) \* \(pieceLen - 3\)\)$'),
    ('power_products', rf'{_T} / 2\)'),
]
COMPONENTS = {   # component -> classes
    'nodes': ['nodes'], 'leaves': ['leaf_main', 'leaf_frames', 'leaf_decode', 'leaf_cat'],
    'adder': ['adder_maj', 'adder_uma'], 'unlookup': ['unlookup_grid', 'power_products'], 'other': ['other'],
}


def parse_terms(path):
    """{class: ns, '_coef': {class: first coefficient}, '_total': declared span} or None."""
    try:
        t = pathlib.Path(path).read_text(encoding='utf-8', errors='replace')
    except OSError:
        return None
    mt = re.search(r'declared span ([\d,]+) ns', t)
    if not mt:
        return None
    out = {c: 0 for c, _ in TERM_CLASSES} | {'other': 0, '_coef': {}, '_total': int(mt.group(1).replace(',', ''))}
    for line in t.splitlines():
        mm = re.match(r'^\s*([\d,]+) ns\s+[\d.]+%\s+(.*)$', line)
        if not mm:
            continue
        ns, expr = int(mm.group(1).replace(',', '')), mm.group(2).strip()
        if ns == 0:
            continue
        for c, rx in TERM_CLASSES:
            r = re.search(rx, expr)
            if r:
                out[c] += ns
                if r.groups() and c not in out['_coef']:
                    out['_coef'][c] = int(r.group(1))
                break
        else:
            out['other'] += ns
    return out


def comp(tr, name):
    return sum(tr[c] for c in COMPONENTS[name])


# ------------------------------------------------------------------------------------- VM verdict cells

def vm_label(v, compiled_ns):
    """(short cell text, kind) for a verdict; kind in admitted/refused/none."""
    if not v or not v.get('status'):
        return None, 'none'
    strict = find_key(v, 'require_specs')
    exact = find_key(v, 'exact_footprints')
    services = find_key(v, 'mode')
    mode = ('strict mode' if strict in (True, 'true') else
            'measured-services mode' if services == 'measured-services' else 'mode not recorded')
    if exact in (True, 'true'):
        mode += ', exact footprints'
    if v['status'] != 'RESOURCE_VALIDATED':
        return f"**VM refused** ({mode}): {v.get('code') or v['status']}", 'refused'
    b = v.get('runtime_upper_bound_ns')
    same = 'bound equal' if b == compiled_ns else (f'bound {b:,} ns' if b else 'no bound printed')
    pk = v.get('peak_qubits_upper_bound')
    return f"VM-admitted ({mode}), {same}" + (f"; peak {pk / 1e6:.2f} M qubits" if pk else ''), 'admitted'


# ------------------------------------------------------------------------------------- idle (static admission) cells

def idle_cell(a):
    if not a or 'idle' not in a:
        return None
    i = a['idle']
    nec, con = i.get('fails_necessary') or [], i.get('fails_contract_only') or []
    on_base = ' (on the baseline listing)' if a.get('_listing_kind') == 'baseline' else ''
    if nec:
        return "**NO**: " + ", ".join(SHORTSVC.get(s, s) for s in nec) + on_base
    if con:
        return "reservation only: " + ", ".join(SHORTSVC.get(s, s) for s in con) + on_base
    return "OK" + on_base


# ------------------------------------------------------------------------------------- build

def build():
    V = {}
    base_m, base_specs = machine_fields(BASE_MACHINE)
    s2_m, s2_specs = machine_fields(SECTION2_MACHINE)
    points = json.loads((G / 'points_v2.json').read_text(encoding='utf-8'))
    names = [p for p in points if p != 'base']
    V['N_POINTS'] = str(len(names))

    # ---- the machine
    V['M_QUBITS'] = n(base_m['qubits'])
    for k in ('decoders', 'max_parallel_gates', 'classical_data_bandwidth', 'ancilla_bandwidth', 'qubit_routing_bandwidth',
              'route_latency_ns', 'decoder_window_rounds', 'factories', 'decoder_bandwidth', 'decoder_latency_ns',
              'magic_state_latency_ns', 'pauli_frame_update_ns', 'gate1q_ns', 'gate2q_ns', 'measure_ns', 'reset_ns'):
        V['M_' + k.upper()] = n(base_m[k])
    V['S2_M_QUBITS'] = n(s2_m['qubits'])
    rows = []
    for nm, label in (('factory_ccz', 'CCZ state'), ('factory_autoccz', 'AutoCCZ state'), ('factory', 'T state (ours: the CCZ footprint)')):
        f, f2 = base_specs.get(nm), s2_specs.get(nm)
        if f:
            rows.append(f"| {label} | {f['workspace_qubits']:,} | {f['output_qubits']:,} | {f['latency']:,} ns | {f['gates']:,} | "
                        f"{f['decoders']:,} | {f['classical_data_bandwidth']:,} | {f['qubit_routing_bandwidth']:,} | "
                        f"{(f2 or {}).get('workspace_qubits', 0):,} |")
    V['FACTORY_TABLE'] = ("| Service request | Workspace qubits | Output qubits | Latency | Gates in flight | Decoders | "
                          "Classical bits/µs | Routing qubits/µs | Section-2 machine: workspace |\n|---|---|---|---|---|---|---|---|---|\n"
                          + "\n".join(rows))

    # ---- the baseline
    base_end, base_calls = parse_span(G3 / 'span.txt')
    rep = jload(G3 / 'report.json') or {}
    base_round, round_src = listing_round(G3 / 'out.sysprog') if (G3 / 'out.sysprog').exists() else (None, None)
    base = {'name': 'base', 'machine': base_m, 'runtime_ns': base_end, 'calls_ns': base_calls, 'round_ns': base_round,
            'md5': rep.get('listing_md5'), 'state': 'compiled' if base_end else 'pending'}
    vb = jload(G3 / 'vm.json')
    res = {'base': base}

    # ---- the sweep and the section-2 point
    for nm in names + ['section2']:
        d = SWEEP / nm
        dj = jload(d / 'done.json')
        r = {'name': nm, 'point': points.get(nm, {}), 'state': 'pending'}
        if dj:
            r.update({k: dj.get(k) for k in ('machine', 'rc', 'runtime_ns', 'md5', 'log_tail', 'wall_s')})
            if not r.get('machine') and (d / 'm.machine').exists():   # section2.py records the machine file only
                r['machine'] = machine_fields(d / 'm.machine')[0]
            if dj.get('rc') == 0 and dj.get('runtime_ns'):
                r['state'] = 'compiled'
                r['round_ns'], _ = listing_round(d / 'out.sysprog')
                _, r['calls_ns'] = parse_span(d / 'span.txt')
            else:
                r['state'] = 'refused'
        res[nm] = r

    for nm, r in res.items():
        if r['state'] != 'compiled':
            continue
        m = r['machine']
        rn = r.get('round_ns')
        if rn is None:      # not printed: the primitive times of an unrouted round (local-rounds)
            rn = r['round_ns'] = m['reset_ns'] + m['gate1q_ns'] + 5 * m['gate2q_ns'] + m['measure_ns']
            r['round_from'] = 'formula'
        r['paper_hours'] = 0.298379 * m['decoder_latency_ns'] / 1000 + 2.062381 * rn / 1000
        r['hours'] = r['runtime_ns'] / 3.6e12
        r['days'] = r['runtime_ns'] / 8.64e13
        r['gap_mapped'] = r['hours'] / r['paper_hours']
        r['gap_fixed'] = r['hours'] / PAPER_H
        me = (r.get('calls_ns') or {}).get('gModExpIdealLoaded')
        if me is None:
            me = printed_runtime((G3 if nm == 'base' else SWEEP / nm) / 'out.sysprog', 'gModExpIdealLoaded')
        r['la_seconds'] = me / LA / 1e9 if me else None

    # ---- admission, terms, VM, previous listing
    for nm, r in res.items():
        r['adm'] = jload(ADM / f'{nm}.json')
        r['terms'] = parse_terms(TERMS / f'{nm}.txt')
        r['vm'] = vb if nm == 'base' else jload(SWEEP_VM / f'{nm}.json')
        pj = jload(PREV / nm / 'done.json') if nm != 'section2' else None
        if nm == 'base':
            r['prev_ns'] = PREV_BASE_NS
        elif pj and pj.get('runtime_ns'):
            r['prev_ns'] = pj['runtime_ns']

    B = res['base']
    have_base = B['state'] == 'compiled'

    # ---- per-point values P:<point>:<field>
    for nm, r in res.items():
        key = lambda f: f'P:{nm}:{f}'
        for f in ('days', 'ns', 'pct', 'dd', 'la', 'dla', 'round', 'paper_h', 'paper_pct', 'gap', 'gapf', 'vm', 'idle',
                  'prev_pct', 'state', 'refusal', 'change', 'runway'):
            V[key(f)] = None
        so = (G3 / 'compile.stdout') if nm == 'base' else (SWEEP / nm / 'stdout')
        if r['state'] == 'compiled' and so.exists():
            mm = re.search(r'side condition: gRunwayAdd:.*?up to (\d+) at once', so.read_text(errors='replace'))
            V[key('runway')] = f"up to {mm.group(1)} at once" if mm else 'no side condition'
        V[key('state')] = r['state'] if r['state'] != 'pending' else None
        V[key('change')] = describe(r['machine'] if r.get('machine') else point_machine(r['point']), base_m)
        if nm == 'section2':
            V[key('change')] = "the paper's section-2 example machine"
        V[key('idle')] = idle_cell(r['adm'])
        if r['state'] == 'refused':
            V[key('refusal')] = (r.get('log_tail') or ['?'])[-1].replace('staged compilation refused: ', '')
        if 'prev_ns' in r:
            V[key('prev_pct')] = pct(r['prev_ns'], PREV_BASE_NS) + (' (active schedule only)' if nm in PREV_IDLE_NO else '')
        if r['state'] == 'compiled':
            runs = not (V[key('idle')] or '').startswith('**NO')
            V[key('days')] = f"{r['days']:.2f} d" + ('' if runs else ' (active schedule only)')
            V[key('ns')] = f"{r['runtime_ns']:,} ns"
            V[key('round')] = f"{r['round_ns']:,} ns"
            V[key('paper_h')] = f"{r['paper_hours']:.2f} h"
            if have_base:
                V[key('paper_pct')] = pct(r['paper_hours'], B['paper_hours'])
            V[key('gap')] = f"{r['gap_mapped']:.0f}" if runs else 'n/a'
            V[key('gapf')] = f"{r['gap_fixed']:.0f}" if runs else 'n/a'
            if r['la_seconds'] is not None:
                V[key('la')] = f"{r['la_seconds']:.3f} s"
            if have_base and nm != 'base':
                V[key('pct')] = pct(r['runtime_ns'], B['runtime_ns'])
                V[key('dd')] = f"{(r['runtime_ns'] - B['runtime_ns']) / 8.64e13:+.2f} d"
                if r['la_seconds'] is not None and B.get('la_seconds') is not None:
                    V[key('dla')] = f"{r['la_seconds'] - B['la_seconds']:+.3f} s"
            elif nm == 'base':
                V[key('pct')] = "+0.0%"
            cell, kind = vm_label(r['vm'], r['runtime_ns'])
            V[key('vm')] = cell or 'compiler-checked only'
        tr, tb = r['terms'], B['terms']
        for c in COMPONENTS:
            V[f'TD:{nm}:{c}'] = (f"{(comp(tr, c) - comp(tb, c)) / 1e9:+.3f} s" if tr and tb and nm != 'base' else None)

    # ---- the baseline's own values
    if have_base:
        e = B['runtime_ns']
        me, iq, pr = (B['calls_ns'].get(k, 0) for k in ('gModExpIdealLoaded', 'gIdealIQFT', 'gePrepareRunways'))
        rest = e - me - iq - pr
        V.update({
            'BASE_NS': f"{e:,} ns", 'BASE_DAYS': f"{e / 8.64e13:.2f} d", 'BASE_HOURS': f"{e / 3.6e12:.1f} h",
            'BASE_RATIO': f"{B['gap_fixed']:.0f}", 'BASE_RATIO_7H': f"{e / 3.6e12 / NOT_PAPER_H:.0f}",
            'BASE_ROUND': f"{B['round_ns']:,} ns", 'BASE_ROUND_SRC': round_src or 'the primitive times',
            'BASE_LA': f"{B['la_seconds']:.3f} s", 'BASE_LA_NS': f"{round(me / LA):,} ns",
            'BASE_LA_RATIO': f"{B['la_seconds'] / PAPER_LA_S:.1f}",
            'BASE_MODEXP_NS': f"{me:,} ns", 'BASE_MODEXP_SHARE': f"{100 * me / e:.2f}%",
            'BASE_IQFT_NS': f"{iq:,} ns", 'BASE_IQFT_H': f"{iq / 3.6e12:.2f} h", 'BASE_IQFT_SHARE': f"{100 * iq / e:.2f}%",
            'BASE_PREP_NS': f"{pr:,} ns", 'BASE_PREP_H': f"{pr / 3.6e12:.2f} h", 'BASE_PREP_SHARE': f"{100 * pr / e:.3f}%",
            'BASE_REST_NS': f"{rest:,} ns", 'BASE_REST_SHARE': (f"{100 * rest / e:.4f}%" if 100 * rest / e >= 1e-4 else "< 0.0001%"),
            'BASE_QFTPREP_FACTOR': f"{e / me:.3f}", 'BASE_COUNT_FACTOR': f"{LA / LA_PAPER:.4f}",
            'BASE_PAPER_H': f"{B['paper_hours']:.2f} h", 'BASE_GAP_MAPPED': f"{B['gap_mapped']:.0f}",
            'BASE_VS_PREV': pct(e, PREV_BASE_NS),
        })
    V['BASE_LISTING_MD5'] = rep.get('listing_md5')
    V['BASE_QEC_MD5'] = rep.get('qec_md5')
    V['BASE_MACHINE_MD5'] = rep.get('machine_md5')
    V['BASE_OPTIONS'] = ",".join(rep['options']) if rep.get('options') else None
    V['BASE_N_OPTIONS'] = str(len(rep['options'])) if rep.get('options') else None
    V['BASE_PROGRAM_QUBITS'] = n(rep['program']['qubits']) if rep.get('program') else None
    V['BASE_ROUND_ROOM'] = n(rep['round_room']) if rep.get('round_room') is not None else None
    V['BASE_UNREACHED'] = ", ".join(f"`{u}`" for u in rep.get('unreached', [])) or None
    V['BASE_N_CONTRACTS'] = str(len(rep.get('contracts', {}))) if rep.get('contracts') else None
    if (G3 / 'out.sysprog').exists():
        txt = read_program(G3 / 'out.sysprog')
        V['BASE_LISTING_LINES'] = n(txt.count('\n'))
        V['BASE_LISTING_BYTES'] = n(len(txt.encode('utf-8')))
        V['BASE_N_GADGETS'] = str(len(re.findall(r'^gadget ', txt, re.M)))
        mm = re.search(r'side condition: gRunwayAdd:.*?up to (\d+) at once', (G3 / 'compile.stdout').read_text(errors='replace'))
        V['RUNWAY_AT_ONCE'] = mm.group(1) if mm else None
    pre = rep.get('root_precheck') or {}
    if pre:
        lines = ["| Service | Program + maintenance (printed contracts) | Capacity | Share | Of which maintenance |", "|---|---|---|---|---|"]
        for k, v in pre.items():
            mt = re.search(r'(\d+) of the background maintenance', v.get('made_of', ''))
            lines.append(f"| {SHORT.get(k, k)} | {v['program_plus_maintenance']:,} | {v['capacity']:,} | "
                         f"{share(v)} | {int(mt.group(1)):,} |" if mt else
                         f"| {SHORT.get(k, k)} | {v['program_plus_maintenance']:,} | {v['capacity']:,} | "
                         f"{share(v)} | 0 |")
        V['ROOT_PRECHECK_TABLE'] = "\n".join(lines)
    else:
        V['ROOT_PRECHECK_TABLE'] = None
    V['CHECKS_LIST'] = checks_list(G3 / 'compile.stdout')

    # ---- the baseline's VM verdict
    V.update(vm_values(vb, B, base_m))

    # ---- the baseline's admission
    a = B['adm']
    if a and 'idle' in a:
        i = a['idle']
        rows = {(r['service'], r['kind']): r for r in i.get('rows', [])}
        V['ADM_BASE_VERDICT'] = i.get('verdict')
        V['ADM_BLOCKS'] = n(i['blocks'])
        V['ADM_DATA_QUBITS'] = n(i.get('data_qubits')) if i.get('data_qubits') else None
        V['ADM_STREAM'] = f"{i['stream_bits_per_us'] / 1e6:.2f} × 10⁶ bits/µs ({i['stream_bits_per_us'] * 1e6 / 8e12:.2f} TB/s)"
        V['ADM_FACTORIES_FIT'] = str(i.get('factories_that_fit_beside_the_data'))
        r1 = rows.get(('qubits (factories declared)', 'declared'))
        V['ADM_DECLARED_QUBITS'] = n(r1['demand']) if r1 else None
        r2 = rows.get(('qubits (one factory)', "necessary at the listing's round cadence"))
        V['ADM_ONE_FACTORY_QUBITS'] = n(r2['demand']) if r2 else None
        mem = a.get('memory') or {}
        V['ADM_STATIC_MEMORY'] = (f"{mem['static_bits_min'] / 8e6:.1f} MB" if mem.get('static_bits_min') else None)
        fl = a.get('floors') or {}
        V['ADM_FLOOR'] = f"{fl['floor_s'] / 3600:.2f} h" if fl.get('floor_s') else None
        V['ADM_FLOOR_BINDING'] = fl.get('floor_binding')
    else:
        for k in ('ADM_BASE_VERDICT', 'ADM_BLOCKS', 'ADM_DATA_QUBITS', 'ADM_STREAM', 'ADM_FACTORIES_FIT', 'ADM_DECLARED_QUBITS',
                  'ADM_ONE_FACTORY_QUBITS', 'ADM_STATIC_MEMORY', 'ADM_FLOOR', 'ADM_FLOOR_BINDING'):
            V[k] = None

    # ---- the baseline's lookup-addition terms (section 5)
    V.update(terms_values(B['terms']))

    # ---- the paper's model at our round (design held fixed)
    V['PAPER_AT_ROUND_H'], V['PAPER_AT_ROUND_MQ'] = paper_at_round(B.get('round_ns'))

    # ---- counts
    sweep_names = names
    comp_ = [x for x in sweep_names if res[x]['state'] == 'compiled']
    ref_ = [x for x in sweep_names if res[x]['state'] == 'refused']
    pend = [x for x in sweep_names if res[x]['state'] == 'pending']
    idle_no = [x for x in sweep_names if (V[f'P:{x}:idle'] or '').startswith('**NO')]
    idle_res = [x for x in sweep_names if (V[f'P:{x}:idle'] or '').startswith('reservation only')]
    idle_unk = [x for x in sweep_names if V[f'P:{x}:idle'] is None]
    vm_ok = [x for x in ['base'] + sweep_names if res[x]['state'] == 'compiled' and vm_label(res[x]['vm'], 0)[1] == 'admitted']
    vm_ref = [x for x in ['base'] + sweep_names if res[x]['state'] == 'compiled' and vm_label(res[x]['vm'], 0)[1] == 'refused']
    V['N_COMPILED'], V['N_REFUSED'], V['N_PENDING'] = str(len(comp_)), str(len(ref_)), str(len(pend))
    V['N_IDLE_NO'], V['N_IDLE_RESERVATION'], V['N_IDLE_UNKNOWN'] = str(len(idle_no)), str(len(idle_res)), str(len(idle_unk))
    V['IDLE_NO_LIST'] = ", ".join(f"`{x}`" for x in idle_no) or "none"
    V['REFUSED_LIST'] = ", ".join(f"`{x}`" for x in ref_) or "none"
    tot = len(sweep_names) + 1
    V['VM_COUNT'] = (f"{len(vm_ok)} of the {tot} points (the baseline included) are VM-admitted in strict mode, "
                     f"{len(vm_ref)} refused by the VM, {len(comp_) + (1 if have_base else 0) - len(vm_ok) - len(vm_ref)} compiled "
                     f"and not walked by the VM yet (compiler-checked only), {len(ref_)} refused by the compiler, "
                     f"{len(pend) + (0 if have_base else 1)} not compiled yet.")
    V['SWEEP_PENDING'] = ", ".join(pend) or "none"
    V['SWEEP_TABLE'] = sweep_table(res, ['base'] + [x for x in ORDER if x in res and x != 'base'] +
                                   [x for x in res if x not in ORDER])
    V['BOUNDS_TABLE'] = bounds_table(res, ['base'] + [x for x in ORDER if x in res and x != 'base'] + [x for x in res if x not in ORDER])
    V['PARAM_TABLE'] = param_table(V)
    V['CLASSBW_TABLE'] = classbw_table(res, V)
    V['TERMS_DELTA_TABLE'] = terms_delta_table(res)

    # ---- derived figures for the narrative
    if have_base and B.get('la_seconds') is not None:
        fl = (1024 * 27 * B['round_ns'] + 2 * 1061 * 10_000 + 1_000_000) / 1e9
        V['FLOOR_S'], V['FLOOR_RATIO'] = f"{fl:.3f} s", f"{fl / PAPER_LA_S:.2f}"
        V['FLOOR_DOUBLED'] = f"{(1024 * 27 * B['round_ns'] / 2 + 2 * 1061 * 10_000 + 1_000_000) / 1e6:.1f} ms"
        V['FLOOR_ROUND_FACTOR'] = f"{B['round_ns'] / 1000:.3f}"
        # syndrome data of the script's board (12,276 tiles x 728 outcomes per 1 us cycle) over our run, in exabytes
        V['BASE_SYNDROME_EB'] = f"{12276 * 728 * (B['runtime_ns'] / 1000) / 8e18:.1f} EB"
        mg = res.get('magic_13500', {})
        cm = (B['la_seconds'] - mg['la_seconds']) if mg.get('state') == 'compiled' and mg.get('la_seconds') else None
        V['CAUSE_MAGIC'] = f"{cm:.3f} s" if cm is not None else None
        tb = B['terms']
        if cm is not None and tb:
            rem = B['la_seconds'] - fl - cm - tb['leaf_frames'] / 1e9 - 0.05 - tb['leaf_decode'] / 1e9
            V['REMAINDER'], V['REMAINDER_X_FLOOR'] = f"{rem:.2f} s", f"{rem / fl:.0f}"
            V['REMAINDER_X_PAPER'] = f"{rem / PAPER_LA_S:.0f}"
        else:
            V['REMAINDER'] = V['REMAINDER_X_FLOOR'] = V['REMAINDER_X_PAPER'] = None
    else:
        for k in ('FLOOR_S', 'FLOOR_RATIO', 'FLOOR_DOUBLED', 'FLOOR_ROUND_FACTOR', 'BASE_SYNDROME_EB', 'CAUSE_MAGIC', 'REMAINDER',
                  'REMAINDER_X_FLOOR', 'REMAINDER_X_PAPER'):
            V[k] = None
    ok = [x for x in ['base'] + names if res[x]['state'] == 'compiled' and not (V[f'P:{x}:idle'] or '').startswith('**NO')]
    if len(ok) > 1 and len(comp_) + len(ref_) == len(names):
        b = min(ok, key=lambda x: res[x]['gap_fixed'])
        V['BEST_POINT'], V['BEST_DAYS'], V['BEST_GAPF'] = b, f"{res[b]['days']:.2f} d", f"{res[b]['gap_fixed']:.0f}"
        V['BEST_LA'] = f"{res[b]['la_seconds']:.3f} s" if res[b].get('la_seconds') else None
    else:                                      # only once every point has a result
        V['BEST_POINT'] = V['BEST_DAYS'] = V['BEST_GAPF'] = V['BEST_LA'] = None
    seq = [x for x in names if V.get(f'P:{x}:runway') == 'no side condition']
    V['SEQ_LIST'] = (", ".join(f"`{x}`" for x in seq) or "none") if not pend else None
    V['N_SEQ'] = str(len(seq)) if not pend else None

    V.update(noise_values(B, vb))

    # ---- the section-2 point
    S = res.get('section2', {})
    if S.get('state') == 'compiled':
        V['S2_DAYS'], V['S2_RATIO'] = f"{S['days']:.2f} d", f"{S['gap_fixed']:.0f}"
        V['S2_ROUND'], V['S2_LA'] = f"{S['round_ns']:,} ns", (f"{S['la_seconds']:.3f} s" if S['la_seconds'] else None)
    else:
        V['S2_DAYS'] = V['S2_RATIO'] = V['S2_ROUND'] = V['S2_LA'] = None
    return V, res


def vm_values(vb, B, base_m):
    V = {}
    cell, kind = vm_label(vb, B.get('runtime_ns'))
    V['BASE_VM_CELL'] = cell
    V['BASE_LABEL'] = 'VM-admitted, strict mode' if kind == 'admitted' and 'strict' in cell else 'compiler-checked'
    if kind == 'none':
        V['BASE_VM_PARAGRAPH'] = ("**The baseline listing's VM verdict is pending.** The walk in strict mode "
                                  "(`--require-specs`, without `--exact-footprints`) had not returned when this report was "
                                  "filled; until it does, every figure of the baseline is compiler-checked only.")
        V['BASE_VM_SHA1'] = None
        V['BASE_VM_SERVICES'] = None
        return V
    sha = find_key(vb, 'vm_source_sha1')
    V['BASE_VM_SHA1'] = sha[:8] if isinstance(sha, str) else None
    md5ok = find_key(vb, 'listing_md5')
    md5note = ('' if not md5ok else
               ' The verdict names the listing by md5 ' + (f'`{md5ok}`, the compiled listing\'s.' if md5ok == B.get('md5')
                                                          else f'`{md5ok}`, **not** the compiled listing\'s `{B.get("md5")}`.'))
    shanote = f" The verdict names its VM build by source sha1 `{sha[:8]}`." if isinstance(sha, str) else ''
    if kind == 'refused':
        V['BASE_VM_PARAGRAPH'] = (f"**The VM refused the baseline listing** in strict mode (`{vb.get('code') or vb.get('status')}`): "
                                  f"{(vb.get('message') or '')[:400]}. "
                                  f"Every figure of the baseline is therefore compiler-checked only, and the refusal is under "
                                  f"triage (a violation in the listing, or an over-count of the VM).{md5note}{shanote}")
        V['BASE_VM_SERVICES'] = None
        return V
    b = vb.get('runtime_upper_bound_ns')
    sr = vb.get('service_reservations') or {}
    pk = vb.get('peak_qubits_upper_bound')
    parts = [f"{pk:,} of {base_m['qubits']:,} qubits ({100 * pk / base_m['qubits']:.1f}%)"] if pk else []
    for k in ('decoders', 'classical_data_bandwidth', 'max_parallel_gates', 'ancilla_bandwidth', 'qubit_routing_bandwidth', 'factories'):
        if k in sr and base_m.get(k):
            parts.append(f"{SHORT[k]} {100 * sr[k] / base_m[k]:.1f}%")
    V['BASE_VM_SERVICES'] = "; ".join(parts) or None
    eq = ('equal to the compiler\'s figure to the nanosecond' if b == B.get('runtime_ns') else f'{b:,} ns against the compiler\'s {B.get("runtime_ns"):,} ns')
    V['BASE_VM_PARAGRAPH'] = (f"**The baseline listing is VM-admitted in strict mode.** The VM's runtime upper bound is "
                              f"{b:,} ns, {eq}. Its peaks, with the background maintenance of the data blocks included: "
                              f"{V['BASE_VM_SERVICES']}.{md5note}{shanote}")
    return V


# ------------------------------------------------------------------------------------- logical error (section 4.3)

PAPER_CELLS = 12_276 - 2_548          # the script's non-factory cells (logical qubits - distillation area), py:315-318
PAPER_EPS = 1e-15                     # the paper's law 0.1 * (100 p)^((d+1)/2) at p = 1e-3, d = 27, per cell and cycle
PAPER_MU = 0.1465800477207189 / 2698295529.7316575   # the paper's magic-state figure: 14.66% over its 2.698e9 CCZ states
TARGET = 0.01


def sci(x):
    if x == 0:
        return "0"
    m, e = f"{x:.2e}".split('e')
    return f"{float(m):.3g} × 10{sup(int(e))}"


def sup(e):
    return ''.join('⁰¹²³⁴⁵⁶⁷⁸⁹'[int(c)] if c.isdigit() else '⁻' for c in str(e))


def noise_values(B, vb):
    """E1 (the paper's own law at our duration) and E7 (the located sum L at the baseline)."""
    keys = ['E1_ROUNDS', 'E1_FAILURES', 'E1_PSUCC', 'E1_SHOTS', 'E1_TOTAL_YEARS', 'LOC_VDATA', 'LOC_QCCZ', 'LOC_QT', 'LOC_VDATA_EPS', 'LOC_QMU', 'LOC_LOWER',
            'LOC_V', 'LOC_M', 'LOC_V_EPS', 'LOC_L_PAPER', 'LOC_EPS_BE', 'LOC_Q_BE', 'LOC_MU_BE', 'LOC_VERDICT', 'LOC_SOURCE']
    V = {k: None for k in keys}
    V['PAPER_MU'] = sci(PAPER_MU)
    if B.get('state') != 'compiled' or not B.get('round_ns'):
        return V
    rounds = B['runtime_ns'] / B['round_ns']
    V['E1_ROUNDS'] = sci(rounds)
    V['E1_FAILURES'] = f"{PAPER_CELLS * rounds * PAPER_EPS:.1f}"
    # shot gap: the paper's own law, read as independent failures (the independence the script's probability_union
    # assumes); the paper's other factors (magic-state service, deviation, post-processing) taken as the paper's
    # 0.69 / (1 - 0.177) = 0.838 per run.
    import math
    lam = PAPER_CELLS * rounds * PAPER_EPS
    psucc = 0.838 * math.exp(-lam)
    V['E1_PSUCC'] = sci(psucc)
    V['E1_SHOTS'] = f"{1 / psucc:,.0f}"
    V['E1_TOTAL_YEARS'] = f"{B['runtime_ns'] / psucc / 3.15576e16:,.0f}"
    a = B.get('adm') or {}
    blocks = (a.get('idle') or {}).get('blocks')
    mc = (a.get('floors') or {}).get('magic_counts') or {}
    qccz = sum(v['max'] for k, v in mc.items() if k in ('CCZ', 'AutoCCZ')) if mc else None
    qt = mc.get('T', {}).get('max') if mc else None
    vdata = blocks * rounds if blocks else None
    if vdata:
        V['LOC_VDATA'] = sci(vdata)
        V['LOC_VDATA_EPS'] = f"{vdata * PAPER_EPS:.1f}"
    if qccz is not None:
        V['LOC_QCCZ'], V['LOC_QT'] = f"{qccz:,}", f"{(qt or 0):,}"
        V['LOC_QMU'] = f"{(qccz + (qt or 0)) * PAPER_MU:.2f}"
        V['LOC_MU_BE'] = sci(TARGET / (qccz + (qt or 0)))
    if vdata and qccz is not None:
        low = vdata * PAPER_EPS + (qccz + (qt or 0)) * PAPER_MU
        V['LOC_LOWER'] = f"{low:.1f}"
        V['LOC_EPS_BE'] = sci(TARGET / vdata)
    loc = (vb or {}).get('location') if isinstance(vb, dict) else None
    if loc and loc.get('qubit_ns_block_allocations'):
        oc = loc['opcode_counts']
        oc = json.loads(oc) if isinstance(oc, str) else oc
        v = int(loc['qubit_ns_block_allocations']) / (729 * B['round_ns'])
        m = int(oc.get('decode_syndrome', 0))
        qc = int(oc.get('magic |CCZ>', 0)) + int(oc.get('magic |AutoCCZ>', 0))
        qtt = int(oc.get('magic |T>', 0))
        lp = v * PAPER_EPS + (qc + qtt) * PAPER_MU
        V.update({'LOC_V': sci(v), 'LOC_M': sci(m), 'LOC_QCCZ': f"{qc:,}", 'LOC_QT': f"{qtt:,}",
                  'LOC_V_EPS': f"{v * PAPER_EPS:.1f}", 'LOC_L_PAPER': f"{lp:.1f}",
                  'LOC_EPS_BE': sci(TARGET / v), 'LOC_Q_BE': sci(TARGET / m) if m else None,
                  'LOC_MU_BE': sci(TARGET / (qc + qtt)) if qc + qtt else None,
                  'LOC_SOURCE': "the VM's location counters on the baseline listing"})
        lval = lp
    else:
        V['LOC_SOURCE'] = ("a lower bound until the VM's location counters exist: V at least the data register's "
                           "carrier-rounds, magic states from the listing's loop structure (static calculator)")
        lval = None if V['LOC_LOWER'] is None else float(V['LOC_LOWER'])
    if lval is not None:
        V['LOC_VERDICT'] = ("**vacuous at the paper's rates**: L ≥ 1, so the bound `Pr ≥ q − E − L` certifies nothing"
                            if lval >= 1 else f"non-vacuous at the paper's rates: L = {lval:.2f}")
    return V


def checks_list(path):
    try:
        t = path.read_text(encoding='utf-8', errors='replace')
    except OSError:
        return None
    pick = [r'^C1 contracts:', r'^C2 templates:', r'^C4 system calls:', r'^C5 allocation:', r'^C6 capacity:', r'^C6 qubits:',
            r'^C6 trips:', r'^C6 spans:', r'^L1 listing routes:', r'^L3 record discipline:']
    out = []
    for p in pick:
        m = re.search(p + r'.*$', t, re.M)
        if m:
            s = re.sub(r'\s+', ' ', m.group(0)).replace('|', '/')
            out.append(f"- {s[:330]}{'…' if len(s) > 330 else ''}")
    return "\n".join(out) or None


def terms_values(tr):
    keys = ['T_TOTAL', 'T_NODES', 'T_NODE_US', 'T_LEAVES', 'T_LEAF_US', 'T_LEAF_MAIN_US', 'T_LEAF_FRAMES', 'T_LEAF_FRAME_NS',
            'T_LEAF_DECODE', 'T_LEAF_DECODE_US', 'T_LEAF_CAT', 'T_ADDER', 'T_MAJ_US', 'T_UMA_US', 'T_UNLOOKUP', 'T_UNLOOK_CELL_US',
            'T_POWER', 'T_OTHER', 'T_NODES_SHARE', 'TERMS_TABLE']
    V = {k: None for k in keys}
    if not tr:
        return V
    s = lambda ns: f"{ns / 1e9:.3f} s"
    co = tr['_coef']
    V['T_TOTAL'] = s(tr['_total'])
    V['T_NODES'] = s(comp(tr, 'nodes'))
    V['T_NODE_US'] = f"{co['nodes'] / 1000:,.1f} µs" if 'nodes' in co else None
    V['T_LEAVES'] = s(comp(tr, 'leaves'))
    V['T_LEAF_US'] = f"{comp(tr, 'leaves') / 1024 / 1000:,.1f} µs"
    V['T_LEAF_MAIN_US'] = f"{co['leaf_main'] / 1000:,.1f} µs" if 'leaf_main' in co else None
    V['T_LEAF_FRAMES'] = s(tr['leaf_frames'])
    V['T_LEAF_FRAME_NS'] = f"{co['leaf_frames']} ns" if 'leaf_frames' in co else None
    V['T_LEAF_DECODE'] = s(tr['leaf_decode'])
    V['T_LEAF_DECODE_US'] = f"{tr['leaf_decode'] / 1024 / 1000:,.1f} µs"
    V['T_LEAF_CAT'] = s(tr['leaf_cat'])
    V['T_ADDER'] = s(comp(tr, 'adder'))
    V['T_MAJ_US'] = f"{co['adder_maj'] / 1000:g} µs" if 'adder_maj' in co else None
    V['T_UMA_US'] = f"{co['adder_uma'] / 1000:g} µs" if 'adder_uma' in co else None
    V['T_UNLOOKUP'] = s(comp(tr, 'unlookup'))
    V['T_UNLOOK_CELL_US'] = f"{co['unlookup_grid'] / 1000:,.1f} µs" if 'unlookup_grid' in co else None
    V['T_POWER'] = s(tr['power_products'])
    V['T_OTHER'] = s(tr['other'])
    V['T_NODES_SHARE'] = f"{100 * comp(tr, 'nodes') / tr['_total']:.0f}%"
    rows = [
        ("Lookup, 1,023 unary-iteration nodes", comp(tr, 'nodes'), "0.975 s", "13.8 ms for the whole lookup",
         f"per node {V['T_NODE_US']}: the magic-state wait, three merges of d rounds, decodes, then the uncomputation"),
        ("Lookup, 1,024 leaves", comp(tr, 'leaves'), "1.089 s", "",
         f"per leaf {V['T_LEAF_US']}: main part {V['T_LEAF_MAIN_US']} (fixed parts and member extraction), frame updates "
         f"{V['T_LEAF_FRAME_NS']} × 2,048 targets, decode input {V['T_LEAF_DECODE_US']}, the cat rounds"),
        ("Addition, two pieces in parallel", comp(tr, 'adder'), "0.384 s", "21.2 ms",
         f"MAJ chain pitch {V['T_MAJ_US']}, UMA chain pitch {V['T_UMA_US']}, one step per Toffoli of a piece"),
        ("Unlookup", comp(tr, 'unlookup'), "0.291 s", "0.86 ms",
         f"1,024 parity cells × {V['T_UNLOOK_CELL_US']}; power products {V['T_POWER']}"),
        ("Other terms", tr['other'], "0.003 s", "0", "window copies, set-up and every term the classification does not name"),
    ]
    lines = ["| Component | This listing | Listing of 2026-10-04 (section-2 machine) | Paper | What sets the compiled time |",
             "|---|---|---|---|---|"]
    for name, ns, prev, paper, what in rows:
        lines.append(f"| {name} | {s(ns)} | {prev} | {paper} | {what} |")
    lines.append(f"| **One lookup addition** (declared span of `gLaRwAtLoaded`) | **{s(tr['_total'])}** | 2.742 s | 35.9 ms | |")
    V['TERMS_TABLE'] = "\n".join(lines)
    return V


def terms_delta_table(res):
    B = res['base']['terms']
    if not B:
        return None
    lines = ["| Point | Nodes | Leaves | Addition | Unlookup | Other |", "|---|---|---|---|---|---|"]
    k = 0
    for nm in ORDER:
        r = res.get(nm)
        if not r or nm == 'base' or not r.get('terms'):
            continue
        lines.append(f"| {nm} | " + " | ".join(f"{(comp(r['terms'], c) - comp(B, c)) / 1e9:+.3f} s" for c in COMPONENTS) + " |")
        k += 1
    return "\n".join(lines) if k else None


def paper_at_round(round_ns):
    if not round_ns:
        return None, None
    try:
        sys.path.insert(0, str(G / 'papermodel'))
        import run_paper_model_sweep as R
        b = R.breakdown(R.paper_fixed_params(1e-3, 10e-6, round_ns * 1e-9))
        return f"{b['hours']:.2f}", f"{b['megaqubits']:.1f}"
    except Exception:
        return f"{0.298379 * 10 + 2.062381 * round_ns / 1000:.2f}", None


def expected_runs(r):
    """1 / Pr[success] under the paper's own law at this point's runtime and round (as E1), and the total time."""
    lam = PAPER_CELLS * (r['runtime_ns'] / r['round_ns']) * PAPER_EPS
    runs = math.exp(lam) / 0.838
    return f"{runs:,.0f} ({r['runtime_ns'] * runs / 3.15576e16:,.0f} years)" if runs >= 10 else f"{runs:.2f}"


def bounds_table(res, order):
    """Lower bound (static calculator floor: every schedule of our model, the data at any round cadence) beside the
    upper bound (the compiled listing, or the compiler's refusal) at every point."""
    def dur(sec):
        if sec is None: return "n/a"
        h = sec / 3600
        return f"{h:,.2f} h" if h < 48 else f"{h / 24:,.1f} d"
    out = ["| Point | Change from the baseline | Lower bound (any schedule of our model) | Bound by | Upper bound (compiled) | Upper ÷ lower |",
           "|---|---|---|---|---|---|"]
    base_m = res['base']['machine']
    for nm in order:
        r = res.get(nm)
        if not r: continue
        fl = ((r.get('adm') or {}).get('floors') or {})
        lo = fl.get('floor_s')
        ch = "none" if nm == 'base' else ("the paper's section-2 machine" if nm == 'section2' else
              describe(r['machine'] if r.get('machine') else point_machine(r['point']), base_m))
        if r['state'] == 'compiled':
            up = dur(r['runtime_ns'] / 1e9); ratio = f"{r['runtime_ns'] / 1e9 / lo:,.1f}" if lo else ""
        elif r['state'] == 'refused':
            up, ratio = "refused (the compiler keeps the round fixed)", ""
        else:
            up, ratio = "pending", ""
        lab = "**baseline**" if nm == 'base' else nm
        out.append(f"| {lab} | {ch} | {dur(lo)} | {fl.get('floor_binding') or ''} | {up} | {ratio} |")
    return "\n".join(out)


def sweep_table(res, order):
    out = ["| Point | Change from the baseline | Idle data kept alive at the listing's round? | Round | Program end | "
           "vs baseline | Per lookup addition | Paper at this machine | Gap | Gap vs 5.05 h | Expected runs (paper's law) | Evidence |",
           "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    base_m = res['base']['machine']
    for nm in order:
        r = res[nm]
        lab = "**baseline**" if nm == 'base' else ("section2 (the paper's section-2 example machine)" if nm == 'section2' else nm)
        ch = ("none" if nm == 'base' else "see section 3" if nm == 'section2' else
              describe(r['machine'] if r.get('machine') else point_machine(r['point']), base_m))
        ic = idle_cell(r['adm']) or "pending"
        if r['state'] == 'pending':
            out.append(f"| {lab} | {ch} | {ic} | pending | pending | | | | | | | pending |")
            continue
        if r['state'] == 'refused':
            msg = (r.get('log_tail') or ['?'])[-1].replace('staged compilation refused: ', '').replace('|', '/')
            out.append(f"| {lab} | {ch} | {ic} | | refused by the compiler: {msg[:170]} | | | | | | | compiler refusal |")
            continue
        runs = not ic.startswith('**NO')
        flag = '' if runs else ' (active schedule only)'
        la = f"{r['la_seconds']:.3f} s" if r.get('la_seconds') is not None else ''
        vs = pct(r['runtime_ns'], res['base']['runtime_ns']) if res['base']['state'] == 'compiled' else ''
        cell, _ = vm_label(r['vm'], r['runtime_ns'])
        gap = f"{r['gap_mapped']:.0f}" if runs else 'n/a'
        gapf = f"{r['gap_fixed']:.0f}" if runs else 'n/a'
        out.append(f"| {lab} | {ch} | {ic} | {r['round_ns']:,} ns | {r['days']:.2f} d{flag} | {vs} | {la} | "
                   f"{r['paper_hours']:.2f} h | {gap} | {gapf} | {expected_runs(r)} | {cell or 'compiler-checked only'} |")
    return "\n".join(out)


PARAMS = [  # (parameter, paper's runtime, [(label, point)])
    ("Reaction time (decoder latency)", "linear, 59% share", [("× 0.1", "declat_1000"), ("× 10", "declat_100000")]),
    ("Route latency", "none beyond the round", [("1 ns", "route_1"), ("10 ns", "route_10"), ("30 ns", "route_30"),
                                                 ("300 ns", "route_300"), ("1,000 ns", "route_1000")]),
    ("Routing bandwidth", "none", [("× 10", "routebw_x10"), ("× 2", "routebw_x2"), ("× 0.5", "routebw_x0.5"),
                                   ("× 0.25", "routebw_x0.25"), ("× 0.1", "routebw_x0.1")]),
    ("Magic-state latency", "none in time (it sets the factory count)", [("× 0.1", "magic_13500"), ("× 0.5", "magic_67500"),
                                                                          ("× 2", "magic_270000")]),
    ("Decoder bandwidth", "none", [("× 0.5", "decbw_x0.5"), ("2,000 bits/µs", "decbw_2000"), ("× 10", "decbw_x10")]),
    ("Factory count", "none in time", [("14", "factories_14"), ("1", "factories_1")]),
    ("Cycle time (all primitive times)", "linear, 41% share", [("× 0.5", "gates_x0.5"), ("× 2", "gates_x2")]),
    ("Frame-update time", "none", [("10 ns", "frame_10"), ("400 ns", "frame_400")]),
    ("Decoder count", "none", [("2,000", "decoders_2000"), ("× 0.1", "decoders_x0.1"), ("× 0.02", "decoders_x0.02")]),
    ("Parallel gates", "none", [("× 0.1", "pargates_x0.1"), ("500,000", "pargates_500000"), ("125,000", "pargates_125000"),
                                ("× 0.02", "pargates_x0.02"), ("× 0.001", "pargates_x0.001")]),
    ("Classical bandwidth", "none", [("× 0.1", "classbw_x0.1"), ("× 0.02", "classbw_x0.02"), ("100 GB/s", "classbw_100GBps"),
                                     ("10 GB/s", "classbw_10GBps"), ("1 GB/s", "classbw_1GBps")]),
    ("Ancilla bandwidth", "none", [("× 0.5", "ancbw_x0.5"), ("× 0.1", "ancbw_x0.1"), ("× 0.02", "ancbw_x0.02")]),
]


def param_table(V):
    lines = ["| Parameter | Paper's runtime | Compiled runtime against the baseline (this listing) | Previous listing, against its baseline | Gap at this machine |",
             "|---|---|---|---|---|"]
    for name, paper, pts in PARAMS:
        now, prev, gaps = [], [], []
        for lab, p in pts:
            st = V.get(f'P:{p}:state')
            if st == 'compiled':
                now.append(f"{V[f'P:{p}:pct']} at {lab}")
                if V.get(f'P:{p}:idle', '') and V[f'P:{p}:idle'].startswith('**NO'):
                    now[-1] += " (idle check fails)"
                gaps.append(V[f'P:{p}:gap'])
            elif st == 'refused':
                now.append(f"refused at {lab}")
            else:
                now.append(f"pending at {lab}")
            if V.get(f'P:{p}:prev_pct'):
                prev.append(f"{V[f'P:{p}:prev_pct']} at {lab}")
        g = f"{min(gaps, key=int)} to {max(gaps, key=int)}" if len(gaps) > 1 else (gaps[0] if gaps else "pending")
        lines.append(f"| {name} | {paper} | {', '.join(now)} | {', '.join(prev) or 'not run'} | {g} |")
    lines.append("| Gate error rate / distance | sets d, then the cycle-bound terms | not a machine field: d = 27 is an input of "
                 "the paper's design | | not swept |")
    return "\n".join(lines)


def classbw_table(res, V):
    lines = ["| Classical bandwidth | Result |", "|---|---|"]
    for lab, p in (("1 GB/s (8,000 bits/µs)", "classbw_1GBps"), ("10 GB/s (80,000 bits/µs)", "classbw_10GBps"),
                   ("100 GB/s (800,000 bits/µs)", "classbw_100GBps")):
        r = res.get(p, {})
        if r.get('state') == 'refused':
            lines.append(f"| {lab} | refused by the compiler: \"{V[f'P:{p}:refusal']}\" |")
        elif r.get('state') == 'compiled':
            lines.append(f"| {lab} | compiles: {V[f'P:{p}:days']}, {V[f'P:{p}:pct']} against the baseline; idle check: "
                         f"{V[f'P:{p}:idle'] or 'pending'} |")
        else:
            lines.append(f"| {lab} | pending |")
    return "\n".join(lines)


if __name__ == '__main__':
    V, res = build()
    print(V['SWEEP_TABLE'])
    if '--json' in sys.argv:
        slim = {k: {kk: vv for kk, vv in r.items() if kk not in ('adm', 'terms', 'vm')} |
                   {'vm': ({x: r['vm'].get(x) for x in ('status', 'code', 'runtime_upper_bound_ns', 'peak_qubits_upper_bound',
                                                          'service_reservations')} if r.get('vm') else None),
                    'idle': V.get(f'P:{k}:idle')} for k, r in res.items()}
        pathlib.Path(sys.argv[sys.argv.index('--json') + 1]).write_text(json.dumps(slim, indent=1), encoding='utf-8')
    print("\npending:", V['SWEEP_PENDING'])
