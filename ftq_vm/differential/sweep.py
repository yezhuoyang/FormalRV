"""Oracle (d): a time sweep of written-out statements. Shares no code with the OCaml VM or ftq_vm/sysprog.py.

Input: the (time, statement) list of `Case.events(inline=True)` and the machine. Rules, from
ftq_vm/TEXT_SYSPROG.md ("Machine, time, and bandwidth", "Runtime checks"):
  - windows are half-open: what ends at t is over before what starts at t;
  - a request of N ancillas holds them from its start until their release, and reserves
    ceil(1000*N/reset_ns) qubits/us of ancilla bandwidth while it prepares them;
  - a one- or two-qubit gate holds one gate slot for its duration; a route of N qubits reserves
    ceil(1000*N/route_latency_ns) qubits/us; an operation that moves N record bits reserves
    ceil(1000*N/duration) bits/us; a decode holds one decoder for its duration;
  - a record cell is written when its measurement ends and decoded when a decode of it ends;
    a decode needs its cells written by its start; a frame update or parity that reads a cell
    needs it decoded by its start.
Output: peaks (qubits, each service), the last completion time, and the record findings.
Statements it cannot read are listed under `unsupported`; its figures then cover the rest only.
"""
import re

_REG = re.compile(r'(source\s+)?([a-z]+)\[([^\]]*)\]')
_GATES1 = ('H', 'S', 'X', 'Z', 'Sdg')
_GATES2 = ('CNOT', 'CZ', 'CY')
SERVICES = ('max_parallel_gates', 'decoders', 'classical_data_bandwidth', 'qubit_routing_bandwidth', 'ancilla_bandwidth')


def _cells(text):
    """[(register, lo, hi)] of every operand in `text`, hi exclusive; numbers only."""
    out = []
    for m in _REG.finditer(text):
        reg = ('source ' if m.group(1) else '') + {'d': 'data', 'a': 'ancilla', 's': 'syndrome'}.get(m.group(2), m.group(2))
        parts = m.group(3).split(':')
        lo = int(parts[0])
        hi = int(parts[1]) + 1 if len(parts) == 2 else lo + 1
        out.append((reg, lo, hi))
    return out


def _rate(n, duration):
    return -(-1000 * n // duration)


def sweep(events, machine, data=0):
    changes = []            # (time, order, kind, amount): order 0 = an end, 1 = a start
    unsupported, record_findings, conflicts = [], [], []
    written, decoded = {}, {}       # cell -> completion time of the first write / decode
    uses = []                       # (start, end, register, index) of every qubit an operation holds
    live = {}                       # ancilla index -> request time, while allocated
    last = 0
    reads = []                      # (time, kind, cell, statement) checked after all writes are known

    def hold(kind, start, end, amount):
        changes.append((start, 1, kind, amount))
        changes.append((end, 0, kind, -amount))

    for t, text in events:
        head = text.split('->')[0].strip() if '->' in text else text.strip()
        op = text.strip().split()[0]
        try:
            if op == 'request_ancilla' or op == 'release_ancilla':
                cells = [c for c in _cells(text) if c[0] == 'ancilla']
                n = sum(hi - lo for _, lo, hi in cells)
                if op == 'request_ancilla':
                    d = machine['reset_ns']
                    hold('ancilla_bandwidth', t, t + d, _rate(n, d))
                    changes.append((t, 1, 'qubits', n))
                    for _, lo, hi in cells:
                        for q in range(lo, hi):
                            if q in live:
                                conflicts.append('ancilla[%d] requested at %d while allocated since %d' % (q, t, live[q]))
                            live[q] = t
                    last = max(last, t + d)
                else:
                    changes.append((t, 0, 'qubits', -n))
                    for _, lo, hi in cells:
                        for q in range(lo, hi):
                            live.pop(q, None)
                    last = max(last, t)
            elif op in _GATES1 or op in _GATES2:
                d = machine['gate1q_ns' if op in _GATES1 else 'gate2q_ns']
                hold('max_parallel_gates', t, t + d, 1)
                for reg, lo, hi in _cells(text):
                    for q in range(lo, hi):
                        uses.append((t, t + d, reg, q))
                last = max(last, t + d)
            elif op == 'route':
                d = machine['route_latency_ns']
                cells = _cells(text)
                hold('qubit_routing_bandwidth', t, t + d, _rate(sum(hi - lo for _, lo, hi in cells), d))
                for reg, lo, hi in cells:
                    for q in range(lo, hi):
                        uses.append((t, t + d, reg, q))
                last = max(last, t + d)
            elif op == 'measure':
                d = machine['measure_ns']
                left, right = text.split('->')
                outs = _cells(right)
                n = sum(hi - lo for _, lo, hi in outs)
                hold('classical_data_bandwidth', t, t + d, _rate(n, d))
                for reg, lo, hi in _cells(left):
                    for q in range(lo, hi):
                        uses.append((t, t + d, reg, q))
                for reg, lo, hi in outs:
                    for c in range(lo, hi):
                        written.setdefault((reg, c), []).append(t + d)
                last = max(last, t + d)
            elif '->' in text and 'decode_syndrome' in text and 'input_ns' not in text and 'streamed' not in text:
                d = machine['decoder_latency_ns']
                ins = _cells(head)
                n = sum(hi - lo for _, lo, hi in ins)
                hold('decoders', t, t + d, 1)
                hold('classical_data_bandwidth', t, t + d, _rate(n, d))
                for reg, lo, hi in ins:
                    for c in range(lo, hi):
                        reads.append((t, 'decode', (reg, c), text))
                        decoded.setdefault((reg, c), []).append(t + d)
                last = max(last, t + d)
            elif 'pauli_frame_update' in text:
                d = machine['pauli_frame_update_ns']
                ins = _cells(head) if '->' in text else []
                n = sum(hi - lo for _, lo, hi in ins)
                if n:
                    hold('classical_data_bandwidth', t, t + d, _rate(n, d))
                for reg, lo, hi in ins:
                    for c in range(lo, hi):
                        reads.append((t, 'frame', (reg, c), text))
                last = max(last, t + d)
            else:
                unsupported.append(text)
        except (ValueError, IndexError):
            unsupported.append(text)

    # record states at every read
    for t, kind, cell, text in reads:
        w = [x for x in written.get(cell, [])]
        if kind == 'decode':
            if not w:
                record_findings.append(('decode of a cell never written', t, cell))
            elif min(w) > t:
                record_findings.append(('decode before the write completes', t, cell))
        else:
            dts = decoded.get(cell, [])
            if not w and not dts:
                record_findings.append(('read of a cell never written', t, cell))
            elif not dts:
                record_findings.append(('read of a cell never decoded', t, cell))
            elif min(dts) > t:
                record_findings.append(('read before the decode completes', t, cell))

    # exclusive use of a qubit by operations
    uses.sort()
    busy = {}
    for start, end, reg, q in uses:
        if (reg, q) in busy and busy[(reg, q)] > start:
            conflicts.append('%s[%d] used at %d while busy until %d' % (reg, q, start, busy[(reg, q)]))
        busy[(reg, q)] = max(end, busy.get((reg, q), 0))

    # the sweep proper: ends before starts at one instant
    level = {k: 0 for k in SERVICES + ('qubits',)}
    peak = dict(level)
    level['qubits'] = peak['qubits'] = data
    for t, order, kind, amount in sorted(changes, key=lambda c: (c[0], c[1])):
        level[kind] += amount
        peak[kind] = max(peak[kind], level[kind])
    return {'peak_qubits': peak['qubits'], 'runtime_ns': last, 'services': {k: peak[k] for k in SERVICES},
            'cells_written': len(written), 'cells_decoded': len(decoded), 'record_findings': record_findings,
            'qubit_conflicts': conflicts, 'unsupported': unsupported}
