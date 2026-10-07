"""Case generators. Each takes a `random.Random` and yields `model.Case` objects.

known_bugs   the three holes of 2026-10-05/06 (non-affine argument, two strides, reuse by translation);
smoke        pipelined loops with and without a split region: the harness's own sanity check;
records      G1 (first version): record cells written, decoded and read at addresses and times that
             are sometimes too early, in a loop, across trips, in the caller, or inside a gadget.
"""
from .model import Call, Case, Gadget, Loop, Op


def known_bugs(rnd=None):
    # F: a non-affine call argument used in an address; trips 1 and 2 allocate ancilla[3]
    g = Gadget('g', ['m', 'q'], 1100, [Op(0, 'request_ancilla  count=1  ancilla[<<m + q>>]'),
                                       Op(1000, 'H  ancilla[<<m + q>>]'),
                                       Op(1100, 'release_ancilla  count=1  ancilla[<<m + q>>]')])
    yield Case('F_nonaffine_argument', [Loop('k', 0, 3, 1200, [Call(0, 'g', ['2^k%3', 'k'])])], [g],
               meta={'hole': 'F', 'expect': 'SSA_REALLOCATION'})
    # G: two private sites with different strides; trips 1 and 2 both hold ancilla[4]
    body = []
    for a in ('2*k', '3*k + 1'):
        body += [Op(0, 'request_ancilla  count=1  ancilla[<<%s>>]' % a), Op(1000, 'H  ancilla[<<%s>>]' % a),
                 Op(1100, 'release_ancilla  count=1  ancilla[<<%s>>]' % a)]
    yield Case('G_two_strides', [Loop('k', 0, 3, 300, body)], meta={'hole': 'G', 'expect': 'DOUBLE_ALLOCATION'})
    # I: a fixed qubit inside the formal's region at the first call; the program meets it at the second
    g = Gadget('g', ['p', 'u'], 4000, [Op(0, 'request_ancilla  count=1  ancilla[<<u>>]'), Op(300, 'H  data[<<p>>]'),
                                       Op(330, 'H  data[<<p + 1>>]'), Op(1000, 'H  data[1]'),
                                       Op(3700, 'release_ancilla  count=1  ancilla[<<u>>]')])
    yield Case('I_reuse_fixed_site', [Call(0, 'g', [0, 0]), Call(4000, 'g', [10, 2]), Op(5000, 'H  data[1]')], [g],
               meta={'hole': 'I', 'expect': 'QUBIT_BUSY'})


def smoke(rnd):
    while True:
        n = rnd.randint(2, 20)
        pitch = rnd.choice([300, 550, 1100, 1300])
        b = rnd.randint(1, 8)
        s = rnd.randint(2, 9)
        addr = rnd.choice(['%d*k' % b, '%d*k + 500*(k / %d)' % (b, s), '%d*k + 500*(k - %d)' % (b, s)])
        hi = '%s + %d' % (addr, b - 1)
        body = [Op(0, 'request_ancilla  count=%d  ancilla[<<%s>>:<<%s>>]' % (b, addr, hi)), Op(1000, 'H  ancilla[<<%s>>]' % addr),
                Op(1100, 'release_ancilla  count=%d  ancilla[<<%s>>:<<%s>>]' % (b, addr, hi))]
        if rnd.random() < 0.5:
            g = Gadget('band', ['k'], 1100, body)
            yield Case('smoke', [Loop('k', 0, n, pitch, [Call(0, 'band', ['k'])])], [g], ancilla=20000, meta={'kind': 'call'})
        else:
            yield Case('smoke', [Loop('k', 0, n, pitch, body)], ancilla=20000, meta={'kind': 'program'})


def records(rnd):
    """G1: one record cell per trip (address affine or split in the index), measured, decoded, read.

    Times are drawn around the completion times (measure 300 ns, decode 2,000 ns after it), so that
    a good share of the written-out forms must be refused for a record reason."""
    while True:
        n = rnd.randint(2, 6)
        period = rnd.choice([300, 1000, 2400, 5000, 5000])
        a = rnd.choice([1, 1, 2, 3])
        s = rnd.randint(2, 4)
        cell = rnd.choice(['%d*k' % a, '%d*k + 1' % a, '%d*(k %% %d) + 10*(k / %d)' % (a, s, s), '%d*k + 20*(k - %d)' % (a, s)])
        kind = rnd.choice(['good', 'early_decode', 'early_read', 'no_decode', 'no_measure', 'previous_trip', 'caller_read', 'other_cell'])
        t_meas = 0
        t_dec = 300 if kind != 'early_decode' else rnd.choice([0, 100, 299])
        t_read = 2300 if kind != 'early_read' else rnd.choice([300, 1000, 2299])
        body = []
        if kind != 'no_measure':
            body.append(Op(t_meas, 'measure  basis=Z  data[<<k>>]  -> c[<<%s>>]' % cell))
        if kind != 'no_decode':
            body.append(Op(t_dec, 'c[<<%s>>] -> decode_syndrome  rounds=1' % cell))
        if kind == 'previous_trip':
            # trip k reads what trip k - 1 wrote (trip 0 reads its own cell): ready only if the period is long enough
            prev = cell.replace('k', '(k - 1)')
            body.append(Op(rnd.choice([0, 2300]), 'c[<<%s>>] -> pauli_frame_update  X data[<<40 + k>>]' % prev))
        elif kind == 'other_cell':
            other = cell.replace('k', '(k + %d)' % rnd.randint(1, 2))
            body.append(Op(t_read, 'c[<<%s>>] -> pauli_frame_update  X data[<<40 + k>>]' % other))
        elif kind != 'caller_read':
            body.append(Op(t_read, 'c[<<%s>>] -> pauli_frame_update  X data[<<40 + k>>]' % cell))
        where = rnd.choice(['program', 'program', 'call'])
        tail = []
        if kind == 'caller_read':
            # the program reads one trip's cell at a time around that trip's decode completion
            j = rnd.randrange(n)
            from .expr import evaluate
            at = period * j + 2300 + rnd.choice([-1, 0, 0, 500, -1500])
            tail = [Op(at, 'c[%d] -> pauli_frame_update  X data[60]' % evaluate(cell, {'k': j}))]
        span = 2400
        if where == 'call':
            g = Gadget('rec', ['k'], span, body)
            prog = [Loop('k', 0, n, period, [Call(0, 'rec', ['k'])])] + tail
            yield Case('records', prog, [g], records=200, meta={'kind': kind, 'where': where, 'period': period, 'cell': cell})
        else:
            yield Case('records', [Loop('k', 0, n, period, body)] + tail, records=200,
                       meta={'kind': kind, 'where': where, 'period': period, 'cell': cell})


def record_siblings(rnd):
    """G1, second shape (finding R2): a loop (or a call in a loop) reads one cell per trip, and a
    sibling statement of the same frame produces some of those cells: one measurement and decode, or
    a second loop of them. The sibling is issued before, inside or after the reader's time window."""
    while True:
        n = rnd.randint(2, 8)
        period = rnd.choice([300, 1000, 2400])
        a = rnd.choice([1, 1, 2])
        t_read = rnd.choice([0, 500, 2300])
        read = [Op(t_read, 'c[<<%d*k>>] -> pauli_frame_update  X data[<<40 + k>>]' % a)]
        if rnd.random() < 0.3:
            g = [Gadget('rd', ['k'], t_read + 40, read)]
            reader = Loop('k', 0, n, period, [Call(0, 'rd', ['k'])])
        else:
            g = []
            reader = Loop('k', 0, n, period, read)
        kind = rnd.choice(['one', 'one', 'loop'])
        if kind == 'one':
            m = rnd.randrange(n)
            # around the time trip m reads: in time (2,300 ns before), late, or after the read
            at = max(0, period * m + t_read + rnd.choice([-2300, -2300, -2299, -1000, -300, 0, 500]))
            writer = [Op(at, 'measure  basis=Z  data[0]  -> c[%d]' % (a * m)), Op(at + 300, 'c[%d] -> decode_syndrome  rounds=1' % (a * m))]
        else:
            lead = rnd.choice([2300, 2300, 2400, 2000, 300, 0])
            start = rnd.choice([0, 0, 700])
            body = [Op(start, 'measure  basis=Z  data[<<j>>]  -> c[<<%d*j>>]' % a), Op(start + 300, 'c[<<%d*j>>] -> decode_syndrome  rounds=1' % a)]
            writer = [Loop('j', 0, n, period, body)]
            # the reader is delayed by `lead` behind the writer loop
            for op in read:
                op.t += lead
            if g:
                g[0].span += lead
        prog = [reader] + writer if rnd.random() < 0.5 else writer + [reader]
        yield Case('record_siblings', prog, g, records=64, data=64, meta={'kind': kind, 'period': period, 'read_at': read[0].t})


GENERATORS = {'known_bugs': known_bugs, 'smoke': smoke, 'records': records, 'record_siblings': record_siblings}
