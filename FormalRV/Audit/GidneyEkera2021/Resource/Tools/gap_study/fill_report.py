"""Fill report_template.md with the GE2021 baseline, the sweep, the VM verdicts and the idle-admission verdicts.

usage: python fill_report.py [--out FILE] [--json FILE] [--no-admission] [--no-terms] [--install]

Default output: preview.md and sweep3_table.json beside this file.  Nothing under FormalRV/ is written unless
--install is given; it writes Reports/GAP_AND_SENSITIVITY_2026_10_02.md and
Reports/GAP_AND_SENSITIVITY_SWEEP_2026_10_07.json (run it only when the owner has approved the text).

Steps:
 1. Idle admission (static, seconds per point): scripts/machine_admission/admission.py, through
    admission_shim.py (it reads the `service_window` field the installed calculator does not know), for the
    baseline, every sweep point and the section-2 point.  A point's machine is its sweep3/<point>/m.machine,
    else the sweep's own rule applied here (sweep3.py `machine`), written to admission3/machines/.  Its
    listing is its own out.sysprog when its compile finished, else the baseline listing (the calculator
    rebuilds the round contract when the primitive times differ; the cell then says "on the baseline
    listing").  Cached in admission3/<point>.json, recomputed when the machine or the listing changes.
 2. Terms of one lookup addition: limits/fast_span.py LISTING execution.inputs --terms gLaRwAtLoaded
    qecParam46=5 qecParam47=2048 (about 8 s per listing), for every compiled listing; cached in terms/.
 3. make_tables.build(): every placeholder's value; `{{KEY}}` with no value yet prints as "pending";
    `{{NOTE: text}}` prints as an editor's note to settle when the runs are complete.
"""
import argparse, concurrent.futures as cf, hashlib, json, os, pathlib, re, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
G = HERE.parent
ROOT = next(q for q in HERE.parents if (q / 'lakefile.toml').is_file())
RUNTIME = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap'
INPUTS = RUNTIME / 'execution.inputs'
QEC = ROOT / 'FormalRV/Audit/GidneyEkera2021/GE2021.qec'
REPORTS = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Reports'
RETAINED = 'nA + ehL + 2*(pieceLen + 1)'     # exponent readouts and the final register (limits/classical_memory.check.md C8)
ADM = HERE / 'admission3'
TERMS = HERE / 'terms'
SWEEP = G / 'sweep3'
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))


def sha1(*parts):
    h = hashlib.sha1()
    for p in parts:
        h.update(p if isinstance(p, bytes) else str(p).encode())
    return h.hexdigest()


def stamp(p):
    s = pathlib.Path(p).stat()
    return f"{p}|{s.st_size}|{s.st_mtime_ns}"


def compiled(name):
    d = G / 'g3' if name == 'base' else SWEEP / name
    if name == 'base':
        return (d / 'out.sysprog').exists() and (d / 'span.txt').exists()
    try:
        j = json.loads((d / 'done.json').read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return False
    return j.get('rc') == 0 and bool(j.get('runtime_ns')) and (d / 'out.sysprog').exists()


def point_names():
    pts = json.loads((G / 'points_v2.json').read_text(encoding='utf-8'))
    return ['base'] + [p for p in pts if p != 'base'] + ['section2'], pts


# ------------------------------------------------------------------------------------- step 1: idle admission

def admission_step(names, pts):
    import admission_shim                  # patches the calculator's reader; nothing else
    A = admission_shim.A
    sys.path.insert(0, str(SWEEP))
    import sweep3                          # the sweep's own machine rule (no side effects at import)
    ADM.mkdir(exist_ok=True)
    (ADM / 'machines').mkdir(exist_ok=True)
    listings, done, t0 = {}, 0, time.time()
    shim_v = sha1((HERE / 'admission_shim.py').read_bytes(), (ROOT / 'scripts/machine_admission/admission.py').read_bytes())
    for nm in names:
        d = G / 'g3' if nm == 'base' else SWEEP / nm
        if nm == 'base':
            mach = RUNTIME / 'paper_title.machine'
        elif (d / 'm.machine').exists():
            mach = d / 'm.machine'
        elif nm == 'section2':
            mach = RUNTIME / 'paper_route100.machine'
        else:
            text, _ = sweep3.machine(pts[nm])
            mach = ADM / 'machines' / f'{nm}.machine'
            if not mach.exists() or mach.read_text(encoding='utf-8') != text:
                mach.write_text(text, encoding='utf-8', newline='\n')
        own = compiled(nm)
        listing = (d if own else G / 'g3') / 'out.sysprog'
        if not listing.exists():
            continue
        cns = None
        if own:
            try:
                cns = json.loads((d / 'done.json').read_text())['runtime_ns'] if nm != 'base' else None
            except (OSError, ValueError, KeyError):
                pass
        key = sha1(mach.read_bytes(), stamp(listing), shim_v)
        out = ADM / f'{nm}.json'
        try:
            if json.loads(out.read_text(encoding='utf-8')).get('_key') == key:
                continue
        except (OSError, ValueError):
            pass
        try:
            L = listings.get(str(listing)) or listings.setdefault(str(listing), A.Listing(str(listing)))
            res = A.admit(str(mach), L, str(INPUTS), qec=str(QEC), retained=RETAINED, compiled_ns=cns)
            res = A.clean(res)
            (res.get('floors') or {}).pop('by_statement', None)
        except Exception as e:                       # the calculator refuses: keep its reason, the cell stays pending
            res = {'error': f'{type(e).__name__}: {e}'}
        res['_key'], res['_listing_kind'], res['_machine'] = key, ('own' if own else 'baseline'), str(mach)
        out.write_text(json.dumps(res, indent=1), encoding='utf-8')
        done += 1
    print(f"[fill] admission: {done} point(s) computed, the rest cached ({time.time() - t0:.0f} s)")


# ------------------------------------------------------------------------------------- step 2: terms

def terms_one(nm):
    d = G / 'g3' if nm == 'base' else SWEEP / nm
    listing = d / 'out.sysprog'
    key = stamp(listing)
    out, kf = TERMS / f'{nm}.txt', TERMS / f'{nm}.key'
    if out.exists() and kf.exists() and kf.read_text() == key:
        return False
    r = subprocess.run([sys.executable, str(G / 'limits/fast_span.py'), str(listing), str(INPUTS), '--terms', 'gLaRwAtLoaded',
                        'qecParam46=5', 'qecParam47=2048'], capture_output=True, text=True, encoding='utf-8',
                       env={**os.environ, 'PYTHONIOENCODING': 'utf-8'})
    out.write_text(r.stdout + r.stderr, encoding='utf-8')
    kf.write_text(key)
    return True


def terms_step(names):
    TERMS.mkdir(exist_ok=True)
    todo = [n for n in names if compiled(n)]
    t0 = time.time()
    with cf.ThreadPoolExecutor(3) as ex:
        k = sum(ex.map(terms_one, todo))
    print(f"[fill] terms: {k} listing(s) evaluated, {len(todo) - k} cached ({time.time() - t0:.0f} s)")


# ------------------------------------------------------------------------------------- step 3: render

KEY = re.compile(r'\{\{([^{}]+)\}\}')


def render(template, V):
    pending, unknown, notes = set(), set(), 0

    def sub(m):
        nonlocal notes
        k = m.group(1).strip()
        if k.startswith('NOTE:'):
            notes += 1
            return f"*[to settle before publication: {k[5:].strip()}]*"
        if k not in V:
            unknown.add(k)
            return f"**UNKNOWN PLACEHOLDER {k}**"
        if V[k] is None:
            pending.add(k)
            return "pending"
        return V[k]
    return KEY.sub(sub, template), pending, unknown, notes


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--out', default=str(HERE / 'preview.md'))
    ap.add_argument('--json', default=str(HERE / 'sweep3_table.json'))
    ap.add_argument('--no-admission', action='store_true')
    ap.add_argument('--no-terms', action='store_true')
    ap.add_argument('--install', action='store_true')
    a = ap.parse_args()
    names, pts = point_names()
    if not a.no_admission:
        admission_step(names, pts)
    if not a.no_terms:
        terms_step(names)
    import make_tables
    V, res = make_tables.build()
    t, pending, unknown, notes = render((HERE / 'report_template.md').read_text(encoding='utf-8'), V)
    out, js = pathlib.Path(a.out), pathlib.Path(a.json)
    if a.install:
        out, js = REPORTS / 'GAP_AND_SENSITIVITY_2026_10_02.md', REPORTS / 'GAP_AND_SENSITIVITY_SWEEP_2026_10_07.json'
    out.write_text(t, encoding='utf-8', newline='\n')
    slim = {k: {kk: vv for kk, vv in r.items() if kk not in ('adm', 'terms', 'vm')} |
               {'vm': ({x: r['vm'].get(x) for x in ('status', 'code', 'runtime_upper_bound_ns', 'peak_qubits_upper_bound',
                                                      'service_reservations')} if r.get('vm') else None),
                'idle': V.get(f'P:{k}:idle')} for k, r in res.items()}
    js.write_text(json.dumps(slim, indent=1), encoding='utf-8')
    print(f"[fill] wrote {out} and {js}")
    print(f"[fill] points: {V['N_COMPILED']} compiled, {V['N_REFUSED']} refused by the compiler, {V['N_PENDING']} pending "
          f"(of {V['N_POINTS']}); baseline: {res['base']['state']}; section2: {res['section2']['state']}")
    print(f"[fill] placeholders pending: {len(pending)}; editor's notes: {notes}")
    if pending:
        print("       " + ", ".join(sorted(pending)[:60]) + (" ..." if len(pending) > 60 else ""))
    if unknown:
        print(f"[fill] UNKNOWN placeholders (template typos): {', '.join(sorted(unknown))}")
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
