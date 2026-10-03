"""Tests of admission.py with hand-computed expected values.

usage: python tests/test_admission.py          (plain python; also collectable by pytest)

Self-contained: every test except the baseline tests reads only the toy fixtures under
tests/fixtures/, small enough to compute by hand; the arithmetic is written next to each expectation.

The baseline tests (named test_baseline_* and test_sweep_*) need a compiled listing that is not shipped.
They read a JSON manifest from $ADMISSION_BASELINE, or from tests/baseline.json when that file exists,
with the keys machine, inputs, listing, qec, sweep, retained and round_helper (paths absolute or
relative to the repository root).  Without a manifest each of them prints SKIP with the reason, and
the run ends "N passed, M skipped, K failed".
"""
import json, math, os, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
TOOL = HERE.parent
sys.path.insert(0, str(TOOL))
import admission as A

FX = HERE / 'fixtures'
SKIP = 'SKIP: '


def close(a, b, rel=1e-9):
    return abs(a - b) <= rel * max(abs(a), abs(b), 1e-300)


def toy(**kw):
    kw.setdefault('distance', 3)
    return A.admit(FX / 'toy.machine', FX / 'toy.sysprog', FX / 'toy.inputs', **kw)


def rows(res):
    return {(r['service'], r['kind']): r for r in res['idle']['rows']}


def machine_text(**fields):
    """The toy machine with machine-line fields replaced, added, or (value None) removed."""
    text = (FX / 'toy.machine').read_text(encoding='utf-8')
    head, rest = text.split(' }', 1)
    for k, v in fields.items():
        if v is None:
            head = re.sub(rf',\s*{k}: \d+ [^,]*', '', head)
        elif re.search(rf'\b{k}: \d+', head):
            head = re.sub(rf'\b{k}: \d+', f'{k}: {v}', head)
        else:
            head += f', {k}: {v} ' + ('bits' if k == 'classical_memory' else 'total')
    return head + ' }' + rest


def machine_with(tmp, **fields):
    p = tmp / ('toy_' + '_'.join(f'{k}{v}' for k, v in fields.items()) + '.machine')
    p.write_text(machine_text(**fields), encoding='utf-8', newline='\n')
    return p


def toy_variant(tmp, name, *pairs):
    """A copy of the toy listing with text replacements; returns its path."""
    text = (FX / 'toy.sysprog').read_text(encoding='utf-8')
    for old, new in pairs:
        assert old in text, old
        text = text.replace(old, new)
    p = tmp / name
    p.write_text(text, encoding='utf-8', newline='\n')
    return p


# ------------------------------------------------------------------------------------- units

def test_split_args_and_resource():
    assert A.split_args('a, f(b, c), t[d, e], (g)') == ['a', 'f(b, c)', 't[d, e]', '(g)']
    vals, units = A.parse_resource('  resource { qubits: 17 total, round: 500 ns, bw: 24 bits/us }')
    assert vals == {'qubits': 17, 'round': 500, 'bw': 24} and units['bw'] == 'bits/us'
    assert A.rate(728, 250) == 2912 and A.rate(1, 550) == 2 and A.rate(1457, 100) == 14570


def test_toy_magic_counts():
    L = A.Listing(FX / 'toy.sysprog')
    env, tables, bounds = A.read_inputs(FX / 'toy.inputs')
    w = A.MagicWalk(L, env, tables)
    # tree(d) requests 2^d - 1 CCZ; rot(e) requests steps[e] T, steps = [2, 0, 3, 1]
    assert [w.gadget('tree', (d,)).lo.get('CCZ', 0) for d in range(5)] == [0, 1, 3, 7, 15]
    assert [w.gadget('rot', (e,)).lo.get('T', 0) for e in range(4)] == [2, 0, 3, 1]
    tot, parts = w.program()
    # CCZ min: tree(3) = 7, plus guarded: the table-bit loop not taken (0) + min(tree(1), tree(3)) = 1    -> 8
    # CCZ max: 7 + (2 - 1) trips x tree(2) = 3 + max(1, 7) = 7                                         -> 17
    # T min:   triangle sum_{i<4} sum_{e<=3-i} steps[e] = 6 + 5 + 2 + 2 = 15,
    #          plus rot(2 - u) for u = 0..3 with truncation: steps[2] + steps[1] + steps[0] + steps[0] = 7 -> 22
    # T max:   22 + the guarded pair of leaves                                                           -> 24
    assert tot.as_dict() == {'CCZ': {'min': 8, 'max': 17}, 'T': {'min': 22, 'max': 24}}
    assert [p for p, _ in parts] == ['call tree', 'for', 'call guarded', 'for']
    # the formals that steer a count: tree's d, rot's e, both of guarded's (its table-bit trip count reads a and r)
    assert w.rel['tree'] == (0,) and w.rel['rot'] == (0,) and w.rel['leaf'] == () and w.rel['guarded'] == (0, 1)


def test_fast_path_equals_iteration():
    L = A.Listing(FX / 'toy.sysprog')
    env, tables, _ = A.read_inputs(FX / 'toy.inputs')
    for n in (1, 2, 4, 9):
        env2 = dict(env, n=n)
        tables2 = dict(tables)
        L.tables['steps'] = [2, 0, 3, 1, 4, 1, 5, 9, 2, 6]
        slow = A.MagicWalk(L, env2, tables2)
        slow.fast_call = lambda *a, **k: False
        fast = A.MagicWalk(L, env2, tables2)
        assert fast.program()[0].as_dict() == slow.program()[0].as_dict(), n
        assert fast.prefix, 'the prefix-sum path was not taken'
    L.tables['steps'] = [2, 0, 3, 1]


def test_toy_idle_rows():
    res = toy()
    idle = res['idle']
    assert idle['blocks'] == 5 and idle['data_qubits'] == 45            # 9*4 + 9 = 45 = 5 x 9
    assert idle['round_helper'] == 'round'                              # the helper on data, not roundAncilla
    r = rows(res)
    # stream: 5 blocks x 8 bits x 1000 / 500 ns = 80 bits/us
    assert close(idle['stream_bits_per_us'], 80)
    exp = {('parallel gates', 'contract'): (30, 40, 'OK'),              # 5 x 6
           ('parallel gates', A.NEC): (0.8, 40, 'OK'),            # 5 x (2 x 10 + 3 x 20) / 500
           ('decoders (count)', 'contract'): (5, 10, 'OK'),
           ('decoder throughput', A.NEC): (80, 200, 'OK'),        # 10 decoders x 20 bits/us
           ('classical bandwidth (physical rate)', A.NEC): (80, 100, 'OK'),
           ('classical bandwidth (contract rate)', 'contract'): (120, 100, 'NO'),      # 5 x 24
           ('ancilla bandwidth (physical rate)', A.NEC): (80, 200, 'OK'),
           ('ancilla bandwidth (contract rate)', 'contract'): (400, 200, 'NO'),        # 5 x 80
           ('routing, if rounds were routed (average)', 'not charged'): (170, 50, 'NO'),          # 5 x 17 x 2
           ('routing, if rounds were routed (contract peak)', 'not charged'): (1700, 50, 'NO'),   # 5 x 340
           ('qubits (one factory)', A.NEC): (262, 1000, 'OK'),    # 5 x 17 + max(100 + 9, 150 + 27)
           ('qubits (factories declared)', 'declared'): (385, 1000, 'OK')}             # 85 + 2 x 150
    assert set(r) == set(exp)
    for key, (dem, cap, verdict) in exp.items():
        assert close(r[key]['demand'], dem) and r[key]['capacity'] == cap and r[key]['verdict'] == verdict, key
    assert close(r[('classical bandwidth (contract rate)', 'contract')]['ratio'], 100 / 120)
    assert idle['fails_necessary'] == []
    assert idle['fails_contract_only'] == ['ancilla bandwidth', 'classical bandwidth']      # routing is not charged
    assert idle['verdict'] == 'NO (contract)'


def test_toy_memory():
    mem = toy(stored={'T'}, retained='n + 1')['memory']
    assert mem['window_rounds'] == 3
    assert mem['syndrome_buffer_bits'] == 120                # 5 blocks x 8 bits x 3 rounds
    assert mem['pauli_frame_bits_min'] == 170                # 2 x 5 x 17
    assert mem['pauli_frame_bits_cap'] == 2000               # 2 x 1000
    assert mem['retained_record_bits'] == 5
    t = {x['table']: x for x in mem['tables']}
    assert (t['T']['word_bits'], t['T']['bits'], t['T']['charged_bits']) == (8, 128, 128)     # 16 x 8
    assert (t['Tb']['word_bits'], t['Tb']['bits'], t['Tb']['charged_bits']) == (1, 4, 0)      # generated
    assert mem['static_bits_min'] == 120 + 170 + 5 + 128
    assert mem['static_bits_with_frame_cap'] == 120 + 2000 + 5 + 128
    assert mem['capacity_bits'] is None and 'backlog' not in mem
    # the code distance from the .qec declaration whose n is the block size
    assert toy(distance=None, qec=FX / 'toy.qec')['memory']['syndrome_buffer_bits'] == 120
    assert A.read_distance(FX / 'toy.qec', 17)[0] == 5
    # default: tables generated, nothing retained
    assert toy()['memory']['static_bits_min'] == 290


def test_toy_memory_capacity_and_window():
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        kw = dict(listing=A.Listing(FX / 'toy.sysprog'), inputs_path=FX / 'toy.inputs', distance=3)
        # the listing embeds the unmodified machine; the new fields are not primitive times, so the
        # listing's contract still applies
        m = A.admit(machine_with(d, classical_memory=289), **kw)
        assert m['memory']['verdict'] == 'NO' and m['idle']['contract_source'].startswith('listing compiled for')
        m = A.admit(machine_with(d, classical_memory=290), **kw)
        assert m['memory']['verdict'].startswith('static terms fit')
        m = A.admit(machine_with(d, decoder_window_rounds=2), **kw)
        assert m['memory']['syndrome_buffer_bits'] == 80 and m['memory']['window_source'].startswith('machine field')
        # decoders slower than the stream.  10 decoders x 7 bits/us = 70 < 80 bits/us
        m = A.admit(machine_with(d, decoder_bandwidth=7, classical_memory=1290), **kw)
        assert m['idle']['fails_necessary'] == ['decoders']
        assert m['idle']['verdict'] == "NO at the listing's round cadence; the data keeps up at >= 571.4 ns"
        assert m['memory']['backlog_premises'].startswith('INFERRED') and 'first-in first-out' in m['memory']['backlog_premises']
        assert rows(m)[('decoders (count)', 'contract')]['verdict'] == 'OK'
        # declared factories that do not fit: 85 + 2 x 150 = 385 > 300, one fits ((300 - 85) // 150); no refusal
        q = A.admit(machine_with(d, qubits=300), **kw)['idle']
        assert q['declared_factories_fit'] is False and q['factories_that_fit_beside_the_data'] == 1
        assert q['fails_necessary'] == [] and 'qubits' not in q['fails_contract_only']
        # overflow no later than (1290 - 290) bits / (80 - 70) bits/us = 100 us
        assert close(m['memory']['overflow_no_later_than_s'], 100e-6)


def test_toy_floors():
    fl = toy()['floors']
    assert fl['requests_min'] == 30                                           # 22 T + 8 CCZ
    assert fl['factory_spec'] == {'CCZ': 'factory_ccz', 'T': 'factory'}
    assert close(fl['factory_floor_s'], 30 * 5000e-9 / 2)                     # 75 us
    s = {e['service']: e for e in fl['services']}
    # volumes in unit x ns: sum over kinds of requests x 5000 ns x the factory contract's demand
    assert s['max_parallel_gates']['volume_unit_ns'] == 22 * 5000 * 4 + 8 * 5000 * 8          # 760,000
    assert s['decoders']['volume_unit_ns'] == 22 * 5000 * 2 + 8 * 5000 * 3                    # 340,000
    assert s['classical_data_bandwidth']['volume_unit_ns'] == 22 * 5000 * 10 + 8 * 5000 * 20  # 1,900,000
    assert s['ancilla_bandwidth']['volume_unit_ns'] == 22 * 5000 * 20 + 8 * 5000 * 30         # ceil(1000 x 100 / 5000) = 20, 30
    assert s['qubit_routing_bandwidth']['volume_unit_ns'] == 22 * 5000 * 9 + 8 * 5000 * 27    # 2,070,000
    assert close(s['max_parallel_gates']['floor_s_idle_necessary'], 760000e-9 / (40 - 0.8))
    assert close(s['max_parallel_gates']['floor_s_idle_contract'], 760000e-9 / 10)
    assert close(s['decoders']['floor_s_idle_necessary'], 340000e-9 / (10 - 80 / 20))         # 4 decoder-equivalents idle
    assert close(s['decoders']['floor_s_idle_contract'], 340000e-9 / 5)
    assert close(s['classical_data_bandwidth']['floor_s_idle_necessary'], 1900000e-9 / 20)
    assert s['classical_data_bandwidth']['floor_s_idle_contract'] == math.inf                 # 120 > 100: no room
    assert close(s['ancilla_bandwidth']['floor_s_idle_necessary'], 3400000e-9 / 120)
    assert close(s['qubit_routing_bandwidth']['floor_s_idle_necessary'], 2070000e-9 / 50)
    # qubits: workspace x latency against the qubits left beside the 5 x 17 maintained ones
    assert s['qubits']['volume_unit_ns'] == 22 * 5000 * 100 + 8 * 5000 * 150                  # 17,000,000
    assert close(s['qubits']['floor_s_idle_necessary'], 17000000e-9 / (1000 - 85))
    # at the listing's round cadence (500 ns) the classical floor binds: 1.9e-3 / (100 - 80) = 95 us
    assert close(fl['floor_s_listing_cadence'], 95e-6) and fl['floor_binding_listing_cadence'] == 'classical_data_bandwidth'
    # THE floor, split cadence: max(factories 75 us, qubits 18.6 us, routing 41.4 us, V / cap: gates 19 us,
    # decoders 34 us, classical 19 us, ancilla 17 us) = 75 us.  Attained once classical leaves 1.9e-3 / 75e-6
    # = 25.33 bits/us free: 100 - 80 / s >= 25.33, s >= 80 / 74.67 = 15 / 14, data cadence 535.7 ns
    cad = fl['cadence']
    assert cad['rule'] == 'split' and cad['s_min'] == 1.0
    assert close(fl['floor_s'], 75e-6) and fl['floor_binding'] == 'factories' and cad['attained']
    assert close(cad['s_attained'], 15 / 14) and close(cad['data_cadence_ns'], 500 * 15 / 14)
    # the common-cadence figure: the factory floor 75 us x s meets the classical term 1.9e-3 / (100 - 80 / s) at
    # s* = (V + a I) / (a cap) = (1.9e-3 + 75e-6 x 80) / (75e-6 x 100) = 7.9 / 7.5; figure = (1,900,000 + 75,000 x 80) / 100 ns
    com = fl['common_cadence']
    assert com['rule'] == 'common' and close(com['s_star'], 7.9 / 7.5) and close(com['cadence_ns'], 500 * 7.9 / 7.5)
    assert close(fl['common_cadence_figure_s'], 79e-6) and com['binding'] == 'factories = classical_data_bandwidth'
    assert fl['common_cadence_figure_s'] >= fl['floor_s']
    assert fl['floor_s_vm_rule'] == math.inf
    # --magic replaces the walk
    fl = toy(magic={'T': 4}, magic_source='hand')['floors']
    assert fl['requests_min'] == 4 and fl['magic_source'] == 'hand' and close(fl['factory_floor_s'], 4 * 5000e-9 / 2)


def test_toy_formula_contract_on_other_times():
    with tempfile.TemporaryDirectory() as d:
        m = A.admit(machine_with(pathlib.Path(d), measure_ns=300), FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    idle = m['idle']
    assert idle['contract_source'].startswith('formula (INFERRED)')
    # round = reset 100 + route 50 + gate1q 10 + 5 x gate2q 20 + measure 300 = 560 ns
    assert idle['per_block']['round_ns'] == 560
    # classical contract = 8 x ceil(1000 / 300) = 32 bits/us per block
    assert idle['per_block']['classical_contract_bits_per_us'] == 32
    assert close(idle['stream_bits_per_us'], 5 * 8 * 1000 / 560)


def test_cli_markdown_and_json():
    cmd = [sys.executable, str(TOOL / 'admission.py'), str(FX / 'toy.machine'), str(FX / 'toy.sysprog'),
           str(FX / 'toy.inputs'), '--qec', str(FX / 'toy.qec'), '--table', 'T=stored', '--retained', 'n + 1']
    out = subprocess.run(cmd + ['--json'], capture_output=True, text=True, encoding='utf-8')
    assert out.returncode == 0, out.stderr
    j = json.loads(out.stdout)
    assert j['memory']['static_bits_min'] == 423 and j['floors']['floor_s_vm_rule'] == 'inf'
    md = subprocess.run(cmd, capture_output=True, text=True, encoding='utf-8')
    assert md.returncode == 0 and '## 1. Idle feasibility' in md.stdout and 'NOT included' in md.stdout
    assert 'Floor over every data cadence' in md.stdout and 'Common-cadence figure (premise:' in md.stdout
    bad = subprocess.run(cmd[:5], capture_output=True, text=True, encoding='utf-8')
    assert bad.returncode == 2 and 'code distance' in bad.stderr


def test_cli_missing_input_exits_2():
    """Check J5: a missing input file is a one-line refusal (exit 2), not a traceback."""
    out = subprocess.run([sys.executable, str(TOOL / 'admission.py'), str(FX / 'toy.machine'), str(FX / 'toy.sysprog'),
                          str(FX / 'no_such.inputs'), '--distance', '3'], capture_output=True, text=True, encoding='utf-8')
    assert out.returncode == 2 and 'cannot read' in out.stderr and 'Traceback' not in out.stderr


# ------------------------------------------------------------------------------------- the floor rules

def test_split_rule_units():
    inf = math.inf
    # nothing exceeds the factory floor: the floor is the factory floor, attained at s = 1
    c = A.split_cadence(1000, {'link': (50, 100, 1e-3)}, {'factories': 1.0})
    assert c['floor_s'] == 1.0 and c['binding'] == 'factories' and c['attained'] and c['data_cadence_ns'] == 1000
    # a factory volume above the factory floor: floor V / cap = 2.0, approached, not attained (idle > 0)
    c = A.split_cadence(1000, {'link': (50, 100, 200.0)}, {'factories': 1.0})
    assert c['floor_s'] == 2.0 and not c['attained'] and c['data_cadence_ns'] is None
    assert c['binding'] == 'link' and 'approached as the data cadence grows' in A.split_txt(c)
    # the same with no idle load on the link: attained at once
    c = A.split_cadence(1000, {'link': (0.0, 100, 200.0)}, {'factories': 1.0})
    assert c['floor_s'] == 2.0 and c['attained'] and c['data_cadence_ns'] == 1000
    # idle above capacity sets s_min = 3; with the factory floor binding the floor is attained from
    # I / (cap - V / F) = 300 / (100 - 50) = 6
    c = A.split_cadence(1000, {'link': (300, 100, 50.0)}, {'factories': 1.0})
    assert c['s_min'] == 3.0 and c['keep_up_cadence_ns']['link'] == 3000 and c['floor_s'] == 1.0
    assert c['attained'] and close(c['s_attained'], 6.0)
    # a hard check and a zero capacity under idle load are the only "no run" for the data
    assert A.split_cadence(1000, {'link': (1, 0, 0.0)}, {'factories': 1.0})['floor_s'] == inf
    c = A.split_cadence(1000, {'link': (1, 10, 0.0)}, {'factories': 1.0}, None, {'qubits': True})
    assert c['floor_s'] == inf and c['blocked_by'] == ['qubits'] and c['binding'] == 'qubits (no cadence helps)'
    # a fixed term (routing) bounds the floor at every cadence
    assert A.split_cadence(1000, {}, {'factories': 1.0}, {'route': (0, 10, 50.0)})['floor_s'] == 5.0


def test_zero_capacity_and_zero_idle_is_guarded():
    """Check J2: idle 0, capacity 0 and a positive factory volume: no schedule completes, no exception."""
    for rule in (A.common_cadence, A.split_cadence):
        c = rule(1000, {'k': (0.0, 0.0, 5.0)}, {'factories': 1.0})
        assert c['floor_s'] == math.inf and c['blocked_by'] == ['k'], rule.__name__
        c = rule(1000, {}, {'factories': 1.0}, {'route': (0.0, 0.0, 5.0)})
        assert c['floor_s'] == math.inf and c['blocked_by'] == ['route'], rule.__name__
        # capacity 0 with nothing asked of it is not a refusal
        c = rule(1000, {'k': (0.0, 0.0, 0.0)}, {'factories': 1.0})
        assert c['floor_s'] == 1.0 and not c['blocked_by'], rule.__name__
    # through admit: max_parallel_gates 0 while the factory contracts ask for gates
    with tempfile.TemporaryDirectory() as d:
        res = A.admit(machine_with(pathlib.Path(d), max_parallel_gates=0), FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    assert res['floors']['floor_s'] == math.inf and 'max_parallel_gates' in res['floors']['cadence']['blocked_by']


def test_common_cadence_figure_closed_form_against_a_scan():
    """Decoders too slow at the listing's round: 10 decoders x 7 bits/us = 70 < 80 bits/us."""
    with tempfile.TemporaryDirectory() as d:
        res = A.admit(machine_with(pathlib.Path(d), decoder_bandwidth=7), FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    idle, fl = res['idle'], res['floors']
    com = fl['common_cadence']
    # keeps up at 500 ns x 80 / 70 = 571.43 ns; s_min = 8 / 7
    assert close(idle['keep_up_cadence_ns']['decoders'], 500 * 80 / 70) and close(com['s_min'], 8 / 7)
    assert idle['verdict'] == "NO at the listing's round cadence; the data keeps up at >= 571.4 ns"
    assert fl['floor_s_listing_cadence'] == math.inf and fl['floor_binding_listing_cadence'] == 'decoders'
    # factory a = 30 x 5,000 ns / 2 = 75 us; decoders I = 80 / 7 decoder-equivalents, cap 10, V = 340,000 ns
    # s* = (V + a I) / (a cap) = (340,000 + 75,000 x 80 / 7) / (75,000 x 10) = 1.596190
    # figure = (V + a I) / cap = (340,000 + 857,142.857) / 10 ns = 119,714.29 ns
    s_star = (340000 + 75000 * 80 / 7) / 750000
    assert close(com['s_star'], s_star) and close(com['cadence_ns'], 500 * s_star)
    assert close(fl['common_cadence_figure_s'], (340000 + 75000 * 80 / 7) / 10 * 1e-9)
    assert com['binding'] == 'factories = decoders'

    # an independent scan of the common figure F(s) = max over every term, from the toy's numbers
    def F(s):
        terms = [75e-6 * s, 17e-3 / 915 * s, 2.07e-3 / 50]
        for V, cap, I in ((3.4e-4, 10, 80 / 7), (1.9e-3, 100, 80), (3.4e-3, 200, 80), (7.6e-4, 40, 0.8)):
            free = cap - I / s
            terms.append(math.inf if free <= 0 else V / free)
        return max(terms)
    grid = [8 / 7 + i * 1e-5 for i in range(300000)]
    best = min(F(s) for s in grid)
    fig = fl['common_cadence_figure_s']
    assert best >= fig * (1 - 1e-12) and best <= fig * (1 + 1e-5)      # grid step 1e-5
    md = A.markdown(res)
    assert 'no run' not in md and '571.4 ns' in md and 'Common-cadence figure (premise:' in md
    return f"keeps up at 571.4 ns; common figure {fig * 1e6:.3f} us at {com['cadence_ns']:.1f} ns (scan min {best * 1e6:.3f} us)"


def test_split_floor_against_a_scan():
    """THE floor on the same machine: the factories keep their latency; only the data stretches."""
    with tempfile.TemporaryDirectory() as d:
        res = A.admit(machine_with(pathlib.Path(d), decoder_bandwidth=7), FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    fl = res['floors']
    cad = fl['cadence']
    # floor = max(75 us, 18.6 us, 41.4 us, V / cap) = 75 us (factories).  Attained once the decoders leave
    # 3.4e-4 / 75e-6 = 4.533 free: 10 - (80 / 7) / s >= 4.533, s >= (80 / 7) / 5.4667 = 2.0906, 1,045.3 ns
    assert close(fl['floor_s'], 75e-6) and fl['floor_binding'] == 'factories' and cad['attained']
    s_att = (80 / 7) / (10 - 3.4e-4 / 75e-6)
    assert close(cad['s_attained'], s_att) and close(cad['data_cadence_ns'], 500 * s_att)

    def F(s):                                       # factories at their latency: no term grows with s
        terms = [75e-6, 17e-3 / 915, 2.07e-3 / 50]
        for V, cap, I in ((3.4e-4, 10, 80 / 7), (1.9e-3, 100, 80), (3.4e-3, 200, 80), (7.6e-4, 40, 0.8)):
            free = cap - I / s
            terms.append(math.inf if free <= 0 else V / free)
        return max(terms)
    grid = [8 / 7 + i * 1e-4 for i in range(100000)]
    vals = [F(s) for s in grid]
    assert min(vals) >= fl['floor_s'] * (1 - 1e-12) and close(min(vals), fl['floor_s'])
    first = next(s for s, v in zip(grid, vals) if v <= fl['floor_s'] * (1 + 1e-12))
    assert abs(first - s_att) < 2e-4
    assert fl['floor_s'] <= fl['common_cadence_figure_s']
    md = A.markdown(res)
    assert 'attained from a data cadence of 1,045.3 ns' in md
    return f"floor {fl['floor_s'] * 1e6:.1f} us from a data cadence of {cad['data_cadence_ns']:,.1f} ns"


def test_dominance_faster_primitives_never_raise_the_floor():
    """Check R1: a machine faster in every primitive and equal in every capacity never gets a higher floor.
    The sweep's gate scale multiplies gate1q, gate2q, measure and reset; the toy at x0.5, x1 and x2."""
    base = {'gate1q_ns': 10, 'gate2q_ns': 20, 'measure_ns': 400, 'reset_ns': 100}
    res = {}
    with tempfile.TemporaryDirectory() as d:
        for scale in (0.5, 1, 2):
            p = pathlib.Path(d) / f'x{scale}.machine'
            p.write_text(machine_text(**{k: int(v * scale) for k, v in base.items()}), encoding='utf-8', newline='\n')
            res[scale] = A.admit(p, FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    # x0.5: round = 50 + 50 + 5 + 5 x 10 + 200 = 355 ns (INFERRED formula); stream 5 x 8 x 1000 / 355 =
    # 112.7 bits/us > 100: classical fails at the listing's round cadence and keeps up at 400 ns
    fast = res[0.5]
    assert fast['idle']['per_block']['round_ns'] == 355 and fast['idle']['fails_necessary'] == ['classical bandwidth']
    assert close(fast['idle']['keep_up_cadence_ns']['classical bandwidth'], 400)
    floors = [res[s]['floors']['floor_s'] for s in (0.5, 1, 2)]
    assert floors[0] <= floors[1] <= floors[2] and all(close(f, 75e-6) for f in floors)
    # the common-cadence figure is not monotone (why it is only a labelled figure): x0.5 gets
    # (1.9e-3 + 75e-6 x 112.68) / 100 = 103.5 us against 79 us at x1
    figs = [res[s]['floors']['common_cadence_figure_s'] for s in (0.5, 1)]
    assert close(figs[0], (1.9e-3 + 75e-6 * 40000 / 355) / 100) and figs[0] > figs[1]
    return f"floors {', '.join(f'{f * 1e6:.0f} us' for f in floors)}; common figures {figs[0] * 1e6:.1f} > {figs[1] * 1e6:.1f} us"


def test_decoder_count_without_bandwidth_never_blocks():
    """Check R2: without decoder_bandwidth the decoder count is a contract row; it never gives "no run"."""
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d) / 'nobw.machine'
        p.write_text(machine_text(decoders=4, decoder_bandwidth=None), encoding='utf-8', newline='\n')
        assert 'decoder_bandwidth' not in A.read_machine(p)[0]
        res = A.admit(p, FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    idle, fl = res['idle'], res['floors']
    r = rows(res)
    assert ('decoder throughput', A.NEC) not in r and r[('decoders (count)', 'contract')]['verdict'] == 'NO'   # 5 > 4
    assert idle['fails_necessary'] == [] and 'decoders' in idle['fails_contract_only'] and idle['verdict'] == 'NO (contract)'
    cad = fl['cadence']
    assert not cad['blocked_by'] and cad['keep_up_cadence_ns']['decoders'] == 500
    # the data's decoder load is counted as 0: the factories' 340,000 decoder ns over 4 decoders = 85 us binds
    assert close(fl['floor_s'], 340000e-9 / 4) and fl['floor_binding'] == 'decoders' and cad['attained']
    s = {e['service']: e for e in fl['services']}
    assert 'not determined' in s['decoders']['idle_necessary_note']
    md = A.markdown(res)
    assert 'no run' not in md and 'not determined' in md


def test_board_design_under_the_split_rule():
    """The comparison design's form: a board whose factory tiles stream at the design's cycle while the
    factories work, the other tiles stretched.  10 tiles, 3 of them factory tiles, 8 bits/us per tile,
    a 20 bits/us link, factory floor a = 1 s: floor = a x max(1, 3 x 8 / 20) = 1.2 s (approached);
    the whole-board common figure is a x 80 / 20 = 4 s."""
    a, u, cap = 1.0, 8.0, 20.0
    c = A.split_cadence(1000, {'link': (7 * u, cap, a * 3 * u)}, {'factories': a})
    assert close(c['floor_s'], 1.2) and not c['attained'] and close(c['s_min'], 56 / 20)
    m = A.common_cadence(1000, {'link': (10 * u, cap, 0.0)}, {'factories': a})
    assert close(m['floor_s'], 4.0) and m['floor_s'] >= c['floor_s']
    # with a link above the factory tiles' stream the factory floor binds and is attained
    c = A.split_cadence(1000, {'link': (7 * u, 30.0, a * 3 * u)}, {'factories': a})
    assert c['floor_s'] == a and c['attained'] and close(c['s_attained'], 56 / (30 - 24))


def test_cadence_no_cadence_helps_for_qubits():
    # 5 x 17 held + one factory of the larger kind (150 + 27) = 262 > 200 qubits
    with tempfile.TemporaryDirectory() as d:
        res = A.admit(machine_with(pathlib.Path(d), qubits=200), FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    idle = res['idle']
    assert idle['fails_necessary'] == ['qubits'] and idle['keep_up_cadence_ns'] == {'qubits': math.inf}
    assert idle['verdict'] == 'NO (no cadence helps: qubits)' and res['floors']['floor_s'] == math.inf
    md = A.markdown(res)
    assert '**Floor: no run.**' in md and 'keeps up at >= no cadence' not in md


def test_one_factory_need_is_per_kind():
    """Check U2: factory 200 + 1 and factory_ccz 100 + 50 on 315 qubits: the need is 85 + 201 = 286, not 85 + 250."""
    text = (FX / 'toy.machine').read_text(encoding='utf-8').replace('qubits: 1000 total', 'qubits: 315 total')
    text = text.replace('output_qubits: 9 total, workspace_qubits: 100 total', 'output_qubits: 1 total, workspace_qubits: 200 total')
    text = text.replace('output_qubits: 27 total, workspace_qubits: 150 total', 'output_qubits: 50 total, workspace_qubits: 100 total')
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d) / 'mixed.machine'
        p.write_text(text, encoding='utf-8', newline='\n')
        res = A.admit(p, FX / 'toy.sysprog', FX / 'toy.inputs', distance=3)
    r = rows(res)[('qubits (one factory)', A.NEC)]
    assert r['demand'] == 286 and r['verdict'] == 'OK' and res['idle']['fails_necessary'] == []


def test_autoccz_needs_its_own_contract():
    """Check I2: an AutoCCZ request does not fall back to `spec factory` (the compiler refuses)."""
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        lst = toy_variant(d, 'auto.sysprog', ('state=|CCZ>', 'state=|AutoCCZ>'))
        res = A.admit(FX / 'toy.machine', lst, FX / 'toy.inputs', distance=3)
        assert res['floors']['factory_spec']['AutoCCZ'] is None
        assert any('`spec factory_autoccz`' in n and 'refuses' in n for n in res['notes'])
        text = (FX / 'toy.machine').read_text(encoding='utf-8').replace('spec factory_ccz:', 'spec factory_autoccz:')
        (d / 'auto.machine').write_text(text, encoding='utf-8', newline='\n')
        res = A.admit(d / 'auto.machine', lst, FX / 'toy.inputs', distance=3)
        assert res['floors']['factory_spec']['AutoCCZ'] == 'factory_autoccz' and not res['notes']
    assert A.factory_spec('CCZ', {'factory': {}}) == 'factory' and A.factory_spec('T', {'factory_ccz': {}}) is None


def test_unread_lines_are_noted():
    """Check I1: an annotated call is read; a call or request the reader cannot parse is noted, never silent."""
    with tempfile.TemporaryDirectory() as d:
        lst = toy_variant(pathlib.Path(d), 'ann.sysprog',
                          ('@0 ns  call tree(k, 0)', '@0 ns  call tree(k, 0) under F'),
                          ('@990 ns  call round(0, 0, 0)', '@990 ns  call round(0, 0, 0)\n  @995 ns  ancilla[0] request_magic  with ancilla[1]\n'
                                                           '  @996 ns  call broken(1, 2'))
        res = A.admit(FX / 'toy.machine', lst, FX / 'toy.inputs', distance=3)
    assert res['floors']['magic_counts']['CCZ'] == {'min': 8, 'max': 17}       # the annotated call still counts
    notes = ' | '.join(res['notes'])
    assert '1 call line(s) with text after the argument list' in notes
    assert '1 `call` line(s) that could not be read' in notes
    assert '1 `request_magic` line(s) without `state=|KIND>`' in notes
    assert A.parse_call('@5 ns  call g(a, f(b, c)) under frame { X q[a] -> Z q[a] }') == ('g', 'a, f(b, c)', 'under frame { X q[a] -> Z q[a] }')


def test_symbolic_fields_exit_2():
    """Check I5: a symbolic spec field is noted (or refused for `spec maintenance`), never a crash."""
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        lst = toy_variant(d, 'sym.sysprog', ('spec roundAncilla:\n  resource { qubits: 17 total', 'spec roundAncilla:\n  resource { qubits: n total'))
        res = A.admit(FX / 'toy.machine', lst, FX / 'toy.inputs', distance=3)
        assert any('symbolic resource field' in n and 'roundAncilla' in n for n in res['notes'])
        bad = toy_variant(d, 'symm.sysprog', ('block_qubits: 9 total', 'block_qubits: (n+7)/8 total'))
        try:
            A.admit(FX / 'toy.machine', bad, FX / 'toy.inputs', distance=3)
            assert False, 'no refusal'
        except A.AdmissionError as e:
            assert 'spec maintenance' in str(e) and 'not an integer literal' in str(e)
        out = subprocess.run([sys.executable, str(TOOL / 'admission.py'), str(FX / 'toy.machine'), str(bad), str(FX / 'toy.inputs'),
                              '--distance', '3'], capture_output=True, text=True, encoding='utf-8')
        assert out.returncode == 2 and 'not an integer literal' in out.stderr and 'Traceback' not in out.stderr
        mtext = (FX / 'toy.machine').read_text(encoding='utf-8').replace('qubits: 1000 total', 'qubits: n total', 1)
        (d / 'sym.machine').write_text(mtext, encoding='utf-8', newline='\n')
        out = subprocess.run([sys.executable, str(TOOL / 'admission.py'), str(d / 'sym.machine'), str(FX / 'toy.sysprog'),
                              str(FX / 'toy.inputs'), '--distance', '3'], capture_output=True, text=True, encoding='utf-8')
        assert out.returncode == 2 and 'not an integer literal' in out.stderr and 'Traceback' not in out.stderr


def test_loop_headers_without_pitch_or_in_us():
    """Check I6: `for i < n:` and a pitch in µs read like the ns form."""
    with tempfile.TemporaryDirectory() as d:
        lst = toy_variant(pathlib.Path(d), 'pitch.sysprog', ('for 0 <= i < n every 100 ns:', 'for 0 <= i < n:'),
                          ('for i <= u < n every 10 ns:', 'for i <= u < n every 1 µs:'))
        res = A.admit(FX / 'toy.machine', lst, FX / 'toy.inputs', distance=3)
    assert res['floors']['magic_counts'] == {'CCZ': {'min': 8, 'max': 17}, 'T': {'min': 22, 'max': 24}}


# ------------------------------------------------------------------------------------- a compiled baseline (optional)

def _root():
    return next((q for q in TOOL.parents if (q / 'lakefile.toml').is_file()), None)


def _manifest():
    """The baseline manifest, or None: $ADMISSION_BASELINE, else tests/baseline.json beside this file."""
    p = os.environ.get('ADMISSION_BASELINE')
    p = pathlib.Path(p) if p else HERE / 'baseline.json'
    if not p.is_file():
        return None
    j = json.loads(p.read_text(encoding='utf-8'))
    root = _root() or p.parent
    out = dict(j)
    for k in ('machine', 'inputs', 'listing', 'qec', 'sweep'):
        if j.get(k):
            q = pathlib.Path(j[k])
            out[k] = q if q.is_absolute() else root / q
    if not all(out.get(k) and pathlib.Path(out[k]).exists() for k in ('machine', 'inputs', 'listing', 'qec')):
        return None
    return out


BASE = _manifest()
NO_BASE = SKIP + ('no baseline manifest ($ADMISSION_BASELINE or tests/baseline.json); '
                  'the compiled baseline listing is not shipped')
_base = {}


def baseline():
    if BASE is None:
        return None
    if 'res' not in _base:
        _base['L'] = A.Listing(BASE['listing'])
        _base['res'] = A.admit(BASE['machine'], _base['L'], BASE['inputs'], qec=BASE['qec'], retained=BASE['retained'])
    return _base['res']


def test_baseline_idle_against_the_checked_numbers():
    res = baseline()
    if res is None:
        return NO_BASE
    idle, pb = res['idle'], res['idle']['per_block']
    # read, not hard-coded: 9,493 blocks; 704 gates; 1,175 ns; 364 H + 2,808 CNOT + 728 measure
    assert idle['blocks'] == 9493 and idle['contract_source'] == 'listing' and idle['round_helper'] == BASE['round_helper']
    assert (pb['block_qubits'], pb['measure_qubits'], pb['gates'], pb['round_ns']) == (729, 728, 704, 1175)
    ops = pb['round_opcodes']
    assert (ops['H'], ops['CNOT'], ops['measure']) == (364, 2808, 728)
    r = rows(res)
    assert r[('parallel gates', 'contract')]['demand'] == 6683072
    assert round(r[('parallel gates', A.NEC)]['demand']) == 1207833
    assert round(r[('classical bandwidth (physical rate)', A.NEC)]['demand']) == 5881620      # 735 GB/s
    assert r[('classical bandwidth (contract rate)', 'contract')]['demand'] == 13821808
    assert r[('ancilla bandwidth (contract rate)', 'contract')]['demand'] == 27643616
    assert r[('routing, if rounds were routed (contract peak)', 'not charged')]['demand'] == 138313010
    assert round(r[('routing, if rounds were routed (average)', 'not charged')]['demand']) == 11771320
    assert abs(r[('decoder throughput', A.NEC)]['ratio'] - 1.762) < 1e-3
    assert abs(r[('decoders (count)', 'contract')]['ratio'] - 1.5) < 1e-3
    assert abs(r[('parallel gates', 'contract')]['ratio'] - 1.551) < 1e-3
    assert idle['verdict'] == 'OK'
    assert math.ceil(idle['stream_bits_per_us'] / 728) == 8080           # decoders by throughput at 728 bits/us


def test_baseline_magic_and_floors():
    res = baseline()
    if res is None:
        return NO_BASE
    fl = res['floors']
    top = max(fl['by_statement'], key=lambda p: p['counts'].get('AutoCCZ', {}).get('min', 0))['counts']
    # per lookup addition 1,023 + 2 x 2,124 + 2 x 26 = 5,323; per multiply-add 418 x 5,323 + 78 + 78
    # runway fold/unfold; 2 x 606 multiply-adds
    assert top['AutoCCZ']['min'] == 2 * 606 * (418 * 5323 + 156) == 2696906040
    assert fl['magic_counts']['AutoCCZ'] == {'min': 2714641288, 'max': 2714641288}
    assert fl['magic_counts']['T']['min'] == 25606545
    assert abs(fl['factory_floor_s'] / 3600 - 2740247833 * 135e-6 / 28 / 3600) < 1e-9
    assert abs(fl['factory_floor_s'] / 3600 - 3.67) < 0.005
    s = {e['service']: e for e in fl['services']}
    # the VM-rule decoder and classical floors: 3.56 h with the coset preparation and the T states counted
    assert abs(s['decoders']['floor_s_idle_contract'] / 3600 - 3.56) < 0.01
    assert abs(s['classical_data_bandwidth']['floor_s_idle_contract'] / 3600 - 3.56) < 0.01
    assert fl['floor_binding'] == 'factories' and fl['floor_s'] == fl['factory_floor_s']


def test_baseline_memory_against_report_6_6():
    res = baseline()
    if res is None:
        return NO_BASE
    mem = res['memory']
    assert mem['window_rounds'] == 27 and mem['syndrome_buffer_bits'] == 9493 * 19656 == 186594408   # 23.3 MB
    assert abs(mem['syndrome_buffer_bits'] / 27 / 8e6 - 0.86) < 0.005        # report 6.6: 0.86 MB per round
    assert mem['retained_record_bits'] == 5155                               # report 6.6
    assert mem['pauli_frame_bits_cap'] / 8e6 < 6                             # report 6.6: under 6 MB
    t = {x['table']: x for x in mem['tables']}
    assert t['T']['bits'] == 506616 * 1024 * 2048 and abs(t['T']['bits'] / 8e9 - 132.8) < 0.05   # report: 133 GB
    assert t['Tbar']['word_bits'] == 32 and t['Tbar']['extent'] == 33998357200896
    assert mem['stored_table_bits'] == 0 and mem['capacity_bits'] is None


def test_baseline_formula_contract_against_every_listing():
    """The INFERRED fallback (used only for a machine with other primitive times and no listing)
    reproduces the compiled `spec maintenance` and round contract of every sweep listing."""
    if BASE is None or not BASE.get('sweep'):
        return NO_BASE
    rh = BASE['round_helper']
    base = A.Listing(BASE['listing'], contracts_only=True)
    bm, br = base.specs['maintenance'], base.specs[rh]
    seen, changed = 0, 0
    for mf in sorted(pathlib.Path(BASE['sweep']).glob('*/m.machine')):
        d = mf.parent
        dj = d / 'done.json'
        if not (d / 'out.sysprog').exists() or not dj.exists() or json.loads(dj.read_text()).get('compile_rc') != 0:
            continue
        L = A.Listing(d / 'out.sysprog', contracts_only=True)
        m = A.read_machine(mf)[0]
        maint, rnd = A.formula_contract(m, bm, br)
        assert maint == L.specs['maintenance'], d.name
        want = L.specs[rh]
        for k in ('qubits', 'runtime', 'gates', 'classical_data_bandwidth', 'qubit_routing_bandwidth', 'ancilla_bandwidth'):
            assert rnd[k] == want[k], (d.name, k, rnd[k], want[k])
        seen += 1
        changed += any(m[k] != base.machine[k] for k in A.TIME_FIELDS)
    return f'{seen} listings, {changed} with other primitive times'


def test_baseline_walk_on_reduced_inputs_equals_iteration():
    """The prefix-sum path against plain iteration on the real listing, at reduced exponent sizes."""
    if baseline() is None:
        return NO_BASE
    L = _base['L']
    env, tables, _ = A.read_inputs(BASE['inputs'])
    for over in ({'nA': 150, 'ehL': 70}, {'nA': 97, 'ehL': 300}, {'nA': 1, 'ehL': 5}, {'numMults': 3, 'numWinMul': 2, 'nA': 40, 'ehL': 9}):
        e2 = dict(env, **over)
        fast = A.MagicWalk(L, e2, tables)
        slow = A.MagicWalk(L, e2, tables)
        slow.fast_call = lambda *a, **k: False
        assert fast.program()[0].as_dict() == slow.program()[0].as_dict(), over


def _sweep_point(name):
    """admit() on a sweep point: its own listing when compiled, else the baseline listing."""
    d = pathlib.Path(BASE['sweep']) / name
    if not (d / 'm.machine').exists():
        return None
    lst = d / 'out.sysprog' if (d / 'out.sysprog').exists() else _base['L']
    return A.admit(d / 'm.machine', lst, BASE['inputs'], qec=BASE['qec'], retained=BASE['retained'])


def test_sweep_point_with_shorter_gates():
    """Check U1's case: a machine faster in every primitive and equal in every capacity is not "no run"."""
    if baseline() is None or not BASE.get('sweep'):
        return NO_BASE
    res = _sweep_point('gates_x0.5')
    if res is None:
        return SKIP + 'no gates_x0.5 point in the sweep'
    idle, fl = res['idle'], res['floors']
    assert idle['per_block']['round_ns'] == 637 and idle['fails_necessary'] == ['decoders']
    # decoders keep up at 9,493 x 1000 / 14,238 = 666.7 ns
    assert close(idle['keep_up_cadence_ns']['decoders'], 9493 * 1000 / 14238)
    assert idle['verdict'] == "NO at the listing's round cadence; the data keeps up at >= 666.7 ns"
    assert fl['floor_s_listing_cadence'] == math.inf
    # THE floor: 3.67 h (factories), attained; check R1's split floor.  The common-cadence figure is 5.03 h.
    assert abs(fl['floor_s'] / 3600 - 3.67) < 0.005 and fl['floor_binding'] == 'factories' and fl['cadence']['attained']
    assert abs(fl['common_cadence_figure_s'] / 3600 - 5.03) < 0.005
    return (f"keeps up at 666.7 ns; floor {fl['floor_s'] / 3600:.2f} h from a data cadence of "
            f"{fl['cadence']['data_cadence_ns']:,.1f} ns; common figure {fl['common_cadence_figure_s'] / 3600:.2f} h")


def test_sweep_dominance_of_faster_primitives():
    """Check R1's dominance test on the sweep: gates_x0.5 <= baseline <= gates_x2 (equal capacities)."""
    if baseline() is None or not BASE.get('sweep'):
        return NO_BASE
    fast, slow = _sweep_point('gates_x0.5'), _sweep_point('gates_x2')
    if fast is None or slow is None:
        return SKIP + 'no gates_x0.5 or gates_x2 point in the sweep'
    mb = A.read_machine(BASE['machine'])
    for res in (fast, slow):
        m = A.read_machine(res['machine_file'])
        caps = [k for k in mb[0] if k not in A.TIME_FIELDS and k != 'decoder_latency_ns']
        assert all(m[0][k] == mb[0][k] for k in caps) and m[2] == mb[2]       # equal capacities and contracts
    f = [r['floors']['floor_s'] for r in (fast, baseline(), slow)]
    assert f[0] <= f[1] <= f[2]
    return 'floors ' + ', '.join(f'{x / 3600:.2f} h' for x in f)


def run_all():
    tests = [(n, f) for n, f in sorted(globals().items()) if n.startswith('test_') and callable(f)]
    failed = skipped = 0
    for name, f in tests:
        try:
            note = f()
            if isinstance(note, str) and note.startswith(SKIP):
                skipped += 1
                print(f'SKIP {name}  [{note[len(SKIP):]}]')
            else:
                print(f'PASS {name}' + (f'  [{note}]' if note else ''))
        except Exception as e:                       # report every failure, then fail the run
            failed += 1
            import traceback
            print(f'FAIL {name}: {type(e).__name__}: {e}')
            traceback.print_exc()
    print(f'{len(tests) - failed - skipped}/{len(tests)} passed, {skipped} skipped, {failed} failed')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(run_all())
