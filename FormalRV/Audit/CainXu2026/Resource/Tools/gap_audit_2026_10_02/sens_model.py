"""MODEL: machine-spec sensitivity of the Cain-Xu 2026 time-efficient RSA-2048 gap, calibrated to the compiled
kernel CainXu2026Kernel.sysprog (pk20_m1234: 186.9 s per lookup-addition = lookup 162.6 / unlookup 13.38 /
adder 10.64).  Everything printed here is MODEL-level, not a compile and not a VM run.

How the model was built (all constants below were read off the compiled listing's gadget member files):
  * round periods are written as sums of machine latencies and reproduce the listing's `every N ns` constants
    exactly at the baseline machine (1010000, 1090000, 1320000, 1340000, 1520000, 1202000, 1162000, 1122000);
  * a lookup node / leaf / adder Toffoli step / power-product-release step is the listing's own sequence of
    preparations, 24-round surgeries, decodes, readouts and frame updates, and reproduces the listing's span
    constants exactly (135408896, 64605000, 66243000, 135639000 ns);
  * what is NOT resolved structurally (d = 1 node extra 15.037 ms, root, Clifford layers of the adder, the
    rest of the unlookup, 0.27 s of glue) is a residual counted in plain-merge units; residual = 6.7 % of T.
Capacities: the compiled time does not depend on capacities (they are 1e12 / 1e6 in the audited machine and
the VM replay is count-only).  Capacity rows use the VM's reported peak demand as the binding threshold and a
SERIALISATION MODEL: the lookup/unlookup latencies are stretched by (estimated lookup demand / capacity); the
adder keeps only as many of its 1160 parallel trips as the capacity admits (one trip = VM peak / 1160).
usage: python sens_model.py            (prints every table; no file is read or written)
"""
import math

# ------------------------------------------------------------------ baseline machine (Resource/System/CainXu2026.machine)
BASE = dict(gate1q_ns=10e3, gate2q_ns=20e3, measure_ns=400e3, reset_ns=100e3, route_latency_ns=1e3,
            decoder_latency_ns=1e6, magic_state_latency_ns=1e3, pauli_frame_update_ns=1e3, frame_update_ns=1e3,
            factories=1160, qubits=1e12, max_parallel_gates=1e12, decoders=1e12, classical_data_bandwidth=1e6,
            qubit_routing_bandwidth=1e6, ancilla_bandwidth=1e6,
            factory_batch_cycles=240.0)      # 8*15*n_batch cycles (main.tex:763); compiled as FORMALRV_MAGIC_BATCH_NS=240e6
COMPILED = dict(lookup=162.6, unlookup=13.38, adder=10.64, total=186.888087444)
LOOKUP_ADDS, PAPER_DAYS = 504192, 97.0
PAPER_S = PAPER_DAYS * 86400 / LOOKUP_ADDS            # 16.62 s per lookup-addition
W, WADDR = 2048, 10
SYN_BITS_ROUND = 3822                                 # LP24 checks per round (both bases)
FAN_DECODE_BITS = 91728 * WADDR + 276184              # the node fan's decode input (listing: input_ns expression)
# VM count-only peak demands (Resource/System/CainXu2026.vm.json, service_reservations / peak_qubits_upper_bound)
VM_PEAK = dict(qubits=72582860, max_parallel_gates=38294070, decoders=6983, classical_data_bandwidth=53937426,
               qubit_routing_bandwidth=1437240, ancilla_bandwidth=53290146, factories=1160)
# MODEL estimate of the serial lookup's steady demand (23 LP24 data/patch blocks + 3 magic blocks live):
#   qubits 121394 data + 26*3822 check ancillas + 15834 magic workspace + ~13k cat; gates 26 blocks * 2730 CNOT/layer;
#   decoders 23 maintenance + ~13 surgery jobs; syndrome stream 26*3822 bits per 1.01 ms; ancilla (26*3822+15834)/100 us;
#   routing: a fan route names up to 10+10 blocks of 5278 qubits in one 1 us route.
LOOKUP_DEMAND = dict(qubits=250000, max_parallel_gates=75000, decoders=36, classical_data_bandwidth=98,
                     qubit_routing_bandwidth=105560, ancilla_bandwidth=1152)
QUBITS_FIXED = 121394 + 15834                          # data blocks + CCZ workspace: cannot be time-shared
QUBITS_ANC = 26 * 3822                                 # check ancillas of one round of every live block


def adder_levels(n=2077, lg=11):
    m = n - 1
    carry = ([m // 2 ** s - 1 for s in range(1, lg)] + [m // 2 ** s for s in range(1, lg + 1)]
             + [(m // 2 ** s + 1) // 2 - 1 for s in range(lg - 1, -1, -1)] + [m // 2 ** s - 1 for s in range(lg - 1, 0, -1)])
    return [k for k in [m] + carry + carry + [m] if k > 0]


LEVELS = adder_levels()                                # 84 levels, 20668 Toffolis, 86 steps at P = 1160


def periods(m):
    r, g1, g2, me, ro = m['reset_ns'], m['gate1q_ns'], m['gate2q_ns'], m['measure_ns'], m['route_latency_ns']
    pm = r + g1 + 25 * g2 + me                                   # memory round (surfaceRound): 1,010,000
    # syndrome stream of every live block must fit the classical bandwidth (bits/us)
    return dict(pm=pm,
                p109=pm + 4 * g2, tail109=r + g1 + 7 * g2,       # pipelined plain merge: 1,090,000 (+250,000 tail)
                p132=pm + r + g1 + 10 * g2,                      # 1,320,000
                p134=pm + r + g1 + 11 * g2,                      # non-pipelined merge under MERGE_IDLE: 1,340,000
                p152=pm + r + g1 + 20 * g2,                      # three-product mergebatch: 1,520,000
                pf1=max(2 * g1 + 2 * ro + r + 34 * g2 + me, g1 + ro + pm),   # node/leaf control fan: 1,202,000
                pf2=max(2 * g1 + 2 * ro + r + 32 * g2 + me, g1 + ro + pm),   # node exit fan: 1,162,000
                pfl=max(2 * g1 + 2 * ro + r + 30 * g2 + me, g1 + ro + pm))   # leaf target fan: 1,122,000


def parts(m):
    """seconds per lookup-addition by part, plus a field-free count ledger"""
    p = periods(m)
    r, g1, g2, me, ro = m['reset_ns'], m['gate1q_ns'], m['gate2q_ns'], m['measure_ns'], m['route_latency_ns']
    dec, mag, pf, fu = m['decoder_latency_ns'], m['magic_state_latency_ns'], m['pauli_frame_update_ns'], m['frame_update_ns']
    B = m['classical_data_bandwidth']
    pm = p['pm']
    batch = m['factory_batch_cycles'] * pm / 1.01                 # 240 ms at the baseline round (compiled constant)
    P = m['factories']
    f1 = batch / P                                                # amortised production wait per CCZ: 206,896 ns
    xfer = math.ceil(1000 * FAN_DECODE_BITS / B)                  # the fan decode's explicit input phase: 1,193 ns
    k_batch = (B * dec / 1000) // SYN_BITS_ROUND                  # maintenance rounds per decode job (R2 rule): 261,643
    if k_batch < 1:
        return None                                               # R2 refuses: a decode job cannot take one round

    def maint(span):                                              # idle maintenance alongside a group
        n = math.ceil(span / pm)
        return n * pm + math.ceil(n / k_batch) * dec

    merge109 = 2 * r + g1 + ro + 24 * p['p109'] + p['tail109'] + dec + me          # 28,021,000
    a = me + fu + r + f1 + mag                                                      # 708,896
    gspan = 2 * r + g1 + ro + 24 * p['pf1'] + xfer + 2 * dec + me                   # 31,460,193
    gm = maint(max(gspan, merge109))                                                # 33,320,000
    rr = me + dec + 10 * fu                                                         # 1,410,000
    g6 = pf + 3 * r + 2 * g1 + ro + 24 * p['p134'] + dec + me + 2 * r + g1 + 24 * p['pf2'] + dec + 2 * me + dec + 3 * fu
    g7 = 2 * r + g1 + ro + fu + 24 * p['p134'] + dec + 2 * me + dec
    n2 = a + gm + rr + 13 * fu + g6 + g7 + 2 * pf                                   # 135,408,896
    n1 = a + gm + rr + 13 * fu + me + dec + 15037000 / 28021000 * merge109          # 51,888,896 (residual 15.037 ms)
    leaf = (3 * r + 2 * g1 + fu + 24 * p['pf1'] + dec + me + 2 * r + g1 + 24 * p['pfl'] + dec + 2 * me + dec
            + 2 * fu + 2 * W * pf)                                                  # 64,605,000
    root_resid = (COMPILED['lookup'] * 1e9 - 2 * 80890585856) / 28021000 * merge109
    lookup = 1024 * leaf + 512 * n1 + 510 * n2 + root_resid

    step = (r + mag + 2 * r + g1 + ro + 24 * p['p109'] + p['tail109'] + dec + me
            + 2 * r + 3 * g1 + fu + ro + 24 * p['p152'] + dec + me + 9 * fu)        # 66,243,000
    steps = sum(math.ceil(k / P) for k in LEVELS)
    adder_struct0 = 86 * 66243000 + sum(LEVELS) * 240e6 / 1160
    adder = steps * step + sum(LEVELS) * f1 + (COMPILED['adder'] * 1e9 - adder_struct0) / 28021000 * merge109

    ppr = (48 * p['p132'] + 48 * p['p134'] + 5 * dec + 5 * me + 9 * r + 5 * g1 + 4 * ro + 5 * fu)   # 135,639,000
    pp = step + f1 + dec + 259 * fu                                                 # 67,708,896
    unl_struct0 = 50 * 135639000 + 52 * 67708896
    unlookup = 50 * ppr + 52 * pp + (COMPILED['unlookup'] * 1e9 - unl_struct0) / 28021000 * merge109
    glue0 = COMPILED['total'] * 1e9 - sum(COMPILED[k] for k in ('lookup', 'unlookup', 'adder')) * 1e9
    glue = glue0 / 28021000 * merge109
    return dict(lookup=lookup * 1e-9, unlookup=unlookup * 1e-9, adder=adder * 1e-9, glue=glue * 1e-9,
                pm=pm, n2=n2, n1=n1, leaf=leaf, step=step, ppr=ppr, pp=pp, gm=gm, gspan=gspan, merge109=merge109,
                f1=f1, steps=steps)


CAPS = ('qubits', 'max_parallel_gates', 'decoders', 'classical_data_bandwidth', 'qubit_routing_bandwidth', 'ancilla_bandwidth')
UNBOUND = {k: 1e15 for k in CAPS}                       # "as compiled": no capacity binds
# demand of ONE parallel adder trip = (VM peak - lookup-level base) / 1160 concurrent trips  (MODEL)
TRIP = {k: (VM_PEAK[k] - (LOOKUP_DEMAND[k] if k == 'qubits' else 0)) / 1160.0 for k in CAPS}


def stretch(m, demand):
    """SERIALISATION MODEL: a capacity below demand stretches the latency it serves by demand/capacity."""
    e = dict(m)
    q = m['qubits']
    if q <= QUBITS_FIXED:
        return None                                               # data blocks + one CCZ workspace do not fit
    sq = max(1.0, max(0.0, demand['qubits'] - QUBITS_FIXED) / (q - QUBITS_FIXED))    # check ancillas time-shared
    sg = max(1.0, demand['max_parallel_gates'] / m['max_parallel_gates'])
    sc = max(1.0, demand['classical_data_bandwidth'] / m['classical_data_bandwidth'])   # syndrome stream must drain
    sa = max(1.0, demand['ancilla_bandwidth'] * (BASE['reset_ns'] / m['reset_ns']) / m['ancilla_bandwidth'])
    sr = max(1.0, demand['qubit_routing_bandwidth'] * (BASE['route_latency_ns'] / m['route_latency_ns']) / m['qubit_routing_bandwidth'])
    sd = max(1.0, demand['decoders'] / m['decoders'])
    e['gate1q_ns'] = m['gate1q_ns'] * sq
    e['gate2q_ns'] = m['gate2q_ns'] * max(sq, sg)
    e['measure_ns'] = m['measure_ns'] * max(sq, sc)
    e['reset_ns'] = m['reset_ns'] * max(sq, sa)
    e['route_latency_ns'] = m['route_latency_ns'] * sr
    e['decoder_latency_ns'] = m['decoder_latency_ns'] * sd
    return e


def T(m, demand_mode='none'):
    """seconds per lookup-addition.  none: capacities not binding (as compiled).  cap: SERIALISATION MODEL --
    lookup, unlookup and glue stretched against the estimated lookup demand; the adder keeps as many of its
    1160 parallel trips as the capacities admit (steps = sum ceil(k / par)), and below one trip it is stretched."""
    p0 = parts(m)
    if p0 is None:
        return None
    if demand_mode == 'none':
        return dict(p0, t=p0['lookup'] + p0['unlookup'] + p0['adder'] + p0['glue'], par=int(m['factories']))
    lo = stretch(m, LOOKUP_DEMAND)
    if lo is None or parts(lo) is None:
        return None
    a = parts(lo)
    c = min((m['qubits'] - LOOKUP_DEMAND['qubits']) / TRIP['qubits'],
            m['max_parallel_gates'] / TRIP['max_parallel_gates'], m['decoders'] / TRIP['decoders'],
            m['classical_data_bandwidth'] / TRIP['classical_data_bandwidth'],
            m['qubit_routing_bandwidth'] / (TRIP['qubit_routing_bandwidth'] * BASE['route_latency_ns'] / m['route_latency_ns']),
            m['ancilla_bandwidth'] / (TRIP['ancilla_bandwidth'] * BASE['reset_ns'] / m['reset_ns']))
    par = max(1, min(int(m['factories']), int(c)))
    one = dict(TRIP, qubits=LOOKUP_DEMAND['qubits'] + TRIP['qubits'])
    one = {k: max(one[k], LOOKUP_DEMAND[k]) for k in CAPS}
    hi = parts(stretch(m, one))
    steps = sum(math.ceil(k / par) for k in LEVELS)
    resid = (COMPILED['adder'] * 1e9 - (86 * 66243000 + sum(LEVELS) * 240e6 / 1160)) / 28021000 * hi['merge109']
    adder = (steps * hi['step'] + sum(LEVELS) * p0['f1'] + resid) * 1e-9
    out = dict(a, adder=adder, par=par)
    out['t'] = out['lookup'] + out['unlookup'] + out['adder'] + out['glue']
    return out


def paper_T(m):
    """The paper's own claim under the same machine: 97 d assumes a 1 ms cycle and nothing else (main.tex:177,
    :226); its cycle is identified with our memory round, and its factory with P states per 240 cycles.  The P
    dependence follows its stated rule (main.tex:770): steps = sum over Toffoli layers of ceil(k/P)."""
    pm = periods(m)['pm']
    steps = sum(math.ceil(k / m['factories']) for k in LEVELS) / 86.0
    return PAPER_S * pm / periods(BASE)['pm'] * steps


def fmt(v):
    return f'{v:.4g}' if v < 1e5 else f'{v:.3g}'


def row(m, mode='none'):
    r = T(dict(m, **UNBOUND) if mode == 'none' else m, mode)
    if r is None:
        return None
    return r['t'], r['t'] / PAPER_S, r['t'] * LOOKUP_ADDS / 86400, paper_T(m) * LOOKUP_ADDS / 86400, r['t'] / paper_T(m)


def threshold(key, factor, up, mode='none', lo=None, hi=None, base_m=None):
    base_m = base_m or BASE
    base = COMPILED['total']
    x0 = base_m[key]
    a, c = (x0, x0 * 1e7) if up else (lo, hi)

    def over(v):
        r = T(dict(base_m, **{key: v}), mode)
        return r is None or r['t'] / base > factor
    if up and not over(c):
        return None
    if not up and (not over(a) or over(c)):
        return None
    for _ in range(200):
        mid = math.sqrt(a * c)
        if up:
            if over(mid): c = mid
            else: a = mid
        else:
            if over(mid): a = mid
            else: c = mid
    return math.sqrt(a * c)


if __name__ == '__main__':
    b = T(BASE)
    print('=== CALIBRATION (baseline machine) ===')
    for k, ref in [('pm', 1010000), ('merge109', 28021000), ('gspan', 31460193), ('gm', 33320000), ('n2', 135408896),
                   ('leaf', 64605000), ('step', 66243000), ('ppr', 135639000), ('pp', 67708896), ('f1', 206896.55)]:
        print(f'  {k:9s} model {b[k]:14.1f}  listing {ref:14.1f}  diff {b[k] - ref:+.1f} ns')
    pp_ = periods(BASE)
    print('  periods', {k: int(v) for k, v in pp_.items()})
    for k in ('lookup', 'unlookup', 'adder'):
        print(f'  {k:9s} model {b[k]:8.3f} s   compiled {COMPILED[k]:8.3f} s')
    print(f'  total     model {b["t"]:8.3f} s   compiled {COMPILED["total"]:.3f} s   paper {PAPER_S:.3f} s   gap {b["t"] / PAPER_S:.2f}x')
    struct = (1024 * 64605000 + 512 * 36851896 + 510 * 135408896 + 86 * 66243000 + 20668 * 240e6 / 1160
              + 50 * 135639000 + 52 * 67708896) * 1e-9
    print(f'  structurally resolved {struct:.2f} s = {struct / COMPILED["total"]:.1%}; residual in plain-merge units '
          f'{COMPILED["total"] - struct:.2f} s = {1 - struct / COMPILED["total"]:.1%}')

    print('\n=== VALIDATION against compiled sensitivity points (tb5/tz1 generation, 1338 s baseline; te/sw/base, dec10ms, route100us) ===')
    surg = 1338.0 / 28.021e-3
    print(f'  old kernel ~ {surg:.0f} plain-merge surgeries (28.021 ms each)')
    print(f'  dec 1 -> 10 ms : structural rule 1 decode per surgery -> +{surg * 9e-3:.0f} s ; compiled +{1735 - 1338} s ({(surg * 9e-3) / (1735 - 1338) - 1:+.0%})')
    print(f'  route 1 -> 100 us : structural rule 2 routes per surgery -> +{surg * 2 * 99e-6:.2f} s ; compiled +{1348 - 1338} s ({(surg * 2 * 99e-6) / 10 - 1:+.0%}; compiled delta known to 1 s only)')

    def table(key, vals, mode='none', note=''):
        print(f'\n--- {key}  (baseline {BASE[key]:g}) {note}')
        print(f'  {"value":>12s} {"s/lookup-add":>12s} {"gap vs 16.62 s":>14s} {"ours days":>10s} {"paper days*":>11s} {"gap vs paper*":>13s}')
        for v in vals:
            r = row(dict(BASE, **{key: v}), mode)
            if r is None:
                print(f'  {v:12.4g}   REFUSED (not admissible in this model)')
            else:
                print(f'  {v:12.4g} {r[0]:12.4g} {r[1]:14.2f} {r[2]:10.0f} {r[3]:11.0f} {r[4]:13.2f}')

    def elast(key, mode='none'):
        x = BASE[key]
        a, c = T(dict(BASE, **{key: x / 1.25}), mode), T(dict(BASE, **{key: x * 1.25}), mode)
        return (math.log(c['t']) - math.log(a['t'])) / (2 * math.log(1.25))

    print('\n=== LATENCY FIELDS, one at a time (capacities not binding, as compiled) ===')
    print('paper days* = 97 d x (memory round / 1.01 ms): the paper depends on a field only through its 1 ms cycle')
    LAT = [('gate2q_ns', [200, 1e3, 5e3, 20e3, 50e3, 100e3, 200e3, 500e3]),
           ('gate1q_ns', [100, 1e3, 10e3, 50e3, 100e3]),
           ('measure_ns', [1e3, 10e3, 100e3, 400e3, 1e6, 2e6, 5e6]),
           ('reset_ns', [1e3, 10e3, 100e3, 500e3, 1e6, 5e6]),
           ('route_latency_ns', [100, 1e3, 10e3, 100e3, 500e3, 1e6]),
           ('decoder_latency_ns', [1e4, 1e5, 1e6, 3e6, 1e7, 3e7, 1e8]),
           ('magic_state_latency_ns', [1e3, 1e5, 1e6, 1e7]),
           ('pauli_frame_update_ns', [10, 1e3, 1e4, 1e5]),
           ('frame_update_ns', [10, 1e3, 1e4, 1e5]),
           ('factory_batch_cycles', [60, 120, 240, 480, 960])]
    for key, vals in LAT:
        table(key, vals)
    print('\n=== SUMMARY: elasticity at baseline and thresholds (latency fields) ===')
    print(f'  {"field":26s} {"baseline":>10s} {"elasticity":>10s} {"+10% at":>10s} {"2x at":>10s} {"paper elast.":>12s}')
    for key, _ in LAT:
        x = BASE[key]
        pe = (math.log(paper_T(dict(BASE, **{key: x * 1.25}))) - math.log(paper_T(dict(BASE, **{key: x / 1.25})))) / (2 * math.log(1.25))
        t10, t2 = threshold(key, 1.1, True), threshold(key, 2.0, True)
        print(f'  {key:26s} {x:10.4g} {elast(key):10.3f} {t10 if t10 else float("nan"):10.4g} {t2 if t2 else float("nan"):10.4g} {pe:12.3f}')

    print('\n=== FACTORIES P (machine field `factories`; batch = 240 cycles) ===')
    table('factories', [1160, 580, 290, 130, 100, 50, 20])

    print('\n=== DECLARED CAPACITIES OF THE AUDITED MACHINE vs VM-REPORTED DEMAND (count-only replay) ===')
    for k in CAPS + ('factories',):
        d = VM_PEAK[k]
        print(f'  {k:26s} declared {BASE[k]:10.4g}   VM demand {d:12.6g}   {"EXCEEDED x%.1f" % (d / BASE[k]) if d > BASE[k] else "ok"}')
    print('\n=== CAPACITY FIELDS, one at a time (all other capacities unbounded): SERIALISATION MODEL ===')
    print('VM peak demand (count-only replay, capacities NOT checked):', VM_PEAK)
    print('estimated steady demand of the serial lookup (MODEL, not VM-measured):', LOOKUP_DEMAND)
    print('demand of one parallel adder trip = (VM peak - lookup base)/1160 (MODEL):', {k: round(v, 1) for k, v in TRIP.items()})
    UB = dict(BASE, **UNBOUND)

    def ctable(key, vals):
        print(f'\n--- {key}  (VM peak {VM_PEAK[key]:g}; lookup est. {LOOKUP_DEMAND[key]:g}; one adder trip {TRIP[key]:.4g})')
        print(f'  {"value":>12s} {"s/lookup-add":>12s} {"lookup":>9s} {"adder":>9s} {"adder par":>9s} {"gap vs 16.62 s":>14s} {"ours days":>10s}')
        for v in vals:
            r = T(dict(UB, **{key: v}), 'cap')
            if r is None:
                print(f'  {v:12.4g}   REFUSED (no schedule in this model)')
            else:
                print(f'  {v:12.4g} {r["t"]:12.4g} {r["lookup"]:9.4g} {r["adder"]:9.4g} {r["par"]:9d} {r["t"] / PAPER_S:14.2f} {r["t"] * LOOKUP_ADDS / 86400:10.0f}')
    CAP = [('qubits', [1e12, 72582860, 2e7, 1e7, 3e6, 1e6, 500e3, 312e3, 250e3, 200e3, 150e3, 140e3, 102e3]),
           ('max_parallel_gates', [1e12, 38294070, 1e7, 1e6, 1e5, 75e3, 51e3, 33e3, 1e4, 3e3]),
           ('decoders', [1e12, 6983, 1000, 100, 36, 16, 6, 1]),
           ('classical_data_bandwidth', [1e12, 53937426, 1e6, 1e5, 1e4, 1e3, 200, 98, 50, 10, 3]),
           ('qubit_routing_bandwidth', [1e12, 1437240, 1e6, 105560, 1e4, 1e3, 100]),
           ('ancilla_bandwidth', [1e12, 53290146, 1e6, 1e5, 1e4, 1152, 500, 100])]
    for key, vals in CAP:
        ctable(key, vals)
    print('\n=== SUMMARY: capacity thresholds (value below which T grows 10% / 2x over the compiled 186.9 s) ===')
    print(f'  {"field":26s} {"declared":>10s} {"binding (VM peak)":>18s} {"+10% below":>12s} {"2x below":>12s} {"refused below":>14s}')
    for key, _ in CAP:
        t10 = threshold(key, 1.1, False, 'cap', lo=1e-2, hi=1e11, base_m=UB)
        t2 = threshold(key, 2.0, False, 'cap', lo=1e-2, hi=1e11, base_m=UB)
        ref = QUBITS_FIXED if key == 'qubits' else (SYN_BITS_ROUND * 1000 / BASE['decoder_latency_ns'] if key == 'classical_data_bandwidth' else float('nan'))
        print(f'  {key:26s} {BASE[key]:10.4g} {VM_PEAK[key]:18.4g} {t10 if t10 else float("nan"):12.4g} {t2 if t2 else float("nan"):12.4g} {ref:14.4g}')

    print('\n=== JOINT SCENARIOS ===')
    LOOSE = dict(UNBOUND)
    SIZED = dict(max_parallel_gates=75e3, decoders=36, classical_data_bandwidth=1e3, qubit_routing_bandwidth=1e4, ancilla_bandwidth=2e3)
    SC = [('(a) paper-stated machine: 1 ms cycle, P=1160, nothing else stated; capacities unconstrained (= the compiled kernel)', LOOSE, 'none'),
          ('(a2) paper latencies, capacities as DECLARED in CainXu2026.machine (1e6 bits/us, 1e6 qubits/us routing and ancilla)', {}, 'cap'),
          ('(b) pessimistic near-term: 100 us gate layer, 1 ms readout, 500 us reset, 100 us route, 10 ms decoder; capacities unconstrained',
           dict(LOOSE, gate2q_ns=100e3, measure_ns=1e6, reset_ns=500e3, route_latency_ns=100e3, decoder_latency_ns=10e6), 'none'),
          ('(c) optimistic: 5 us gate layer, 1 us 1q, 10 us readout, 10 us reset, 1 us route, 100 us decoder; capacities unconstrained',
           dict(LOOSE, gate2q_ns=5e3, gate1q_ns=1e3, measure_ns=10e3, reset_ns=10e3, decoder_latency_ns=100e3), 'none'),
          ('(d1) capacity-faithful, 102k atoms (the paper P=1160 point), 51k parallel gates (atoms/2)', dict(LOOSE, qubits=102e3, max_parallel_gates=51e3), 'cap'),
          ('(d2) 140k atoms (just above the fixed 137,228), other capacities unbounded', dict(LOOSE, qubits=140e3), 'cap'),
          ('(d3) 250k atoms + lookup-sized services (75k gates, 36 decoders, 1e3 bits/us, 1e4 routing, 2e3 ancilla qubits/us)', dict(LOOSE, qubits=250e3, **SIZED), 'cap'),
          ('(d4) 1M atoms, 500k gates, 200 decoders, 1e5 bits/us, 1e5 routing, 1e5 ancilla qubits/us', dict(LOOSE, qubits=1e6, max_parallel_gates=5e5, decoders=200,
           classical_data_bandwidth=1e5, qubit_routing_bandwidth=1e5, ancilla_bandwidth=1e5), 'cap'),
          ('(d5) pessimistic latencies (b) on the d3 machine', dict(LOOSE, qubits=250e3, gate2q_ns=100e3, measure_ns=1e6, reset_ns=500e3,
           route_latency_ns=100e3, decoder_latency_ns=10e6, **SIZED), 'cap')]
    for name, over, mode in SC:
        m = dict(BASE, **over)
        r = T(m, mode)
        print(f'\n{name}')
        if r is None:
            print(f'   REFUSED: qubits {m["qubits"]:.0f} < {QUBITS_FIXED} (23 LP24 data/patch blocks + one CCZ workspace) -- no schedule')
            print(f'   paper under the same latencies: {paper_T(m) * LOOKUP_ADDS / 86400:.0f} d')
            continue
        print(f'   adder parallelism {r["par"]}; round {periods(m)["pm"] / 1e6:.3f} ms; ours {r["t"]:.4g} s/lookup-add = {r["t"] * LOOKUP_ADDS / 86400:.0f} d '
              f'(lookup {r["lookup"]:.4g}, unlookup {r["unlookup"]:.4g}, adder {r["adder"]:.4g})')
        print(f'   gap vs the fixed 97 d claim {r["t"] / PAPER_S:.2f}x; paper rescaled to this cycle {paper_T(m) * LOOKUP_ADDS / 86400:.0f} d '
              f'-> gap {r["t"] / paper_T(m):.2f}x')
