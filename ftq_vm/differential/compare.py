"""P1, P2 and P3 for a looped report against an oracle report."""
from .runner import validated, verdict

# figures that are upper bounds in the VM's report: (path, label)
FIGURES = (('runtime_upper_bound_ns',), ('peak_qubits_upper_bound',), ('dynamic_instruction_count',), ('dynamic_call_count',),
           ('classical_memory_peak_bits',), ('syndrome_register_peak_bits',),
           ('location', 'qubit_ns_all'), ('location', 'qubit_ns_block_allocations'))
SERVICES = ('max_parallel_gates', 'factories', 'decoders', 'classical_data_bandwidth', 'qubit_routing_bandwidth', 'ancilla_bandwidth')


def _get(report, path):
    v = report
    for k in path:
        if not isinstance(v, dict) or k not in v:
            return None
        v = v[k]
    try:
        return int(v)
    except (TypeError, ValueError):
        return None


def figures(report):
    """Every numeric upper-bound figure of a report, by name."""
    out = {'.'.join(p): _get(report, p) for p in FIGURES}
    for s in SERVICES:
        out['service.' + s] = _get(report, ('service_reservations', s))
    for k, v in (report.get('location', {}).get('opcode_counts', {}) or {}).items():
        try:
            out['count.' + k] = int(v)
        except (TypeError, ValueError):
            pass
    return {k: v for k, v in out.items() if v is not None}


def check(loop, oracle, calls_kept=True):
    """Compare the looped report with a written-out (or switch-off) report.

    Returns a dict: `violations` (P1 and P2, each a string), and the P3 facts `equal` (every shared
    figure equal), `loose` (figures above the oracle), `loop_refused_alone`, `both_refused`.
    With calls_kept=False (a fully inlined oracle) the call count is not compared."""
    out = {'violations': [], 'equal': False, 'loose': [], 'loop_refused_alone': False, 'both_refused': False,
           'loop': verdict(loop), 'oracle': verdict(oracle)}
    lv, ov = validated(loop), validated(oracle)
    if lv and not ov:
        out['violations'].append('P1 wrong admission: the loop form validates, the oracle gives %s (%s)'
                                 % (verdict(oracle), str(oracle.get('message'))[:120]))
    elif ov and not lv:
        out['loop_refused_alone'] = True
    elif not lv and not ov:
        out['both_refused'] = True
    else:
        fl, fo = figures(loop), figures(oracle)
        equal = True
        for k in sorted(set(fl) & set(fo)):
            if not calls_kept and (k == 'dynamic_call_count'):
                continue
            if fl[k] < fo[k]:
                out['violations'].append('P2 under-count: %s is %d, the oracle has %d' % (k, fl[k], fo[k]))
            if fl[k] != fo[k]:
                equal = False
                if fl[k] > fo[k]:
                    out['loose'].append(k)
        out['equal'] = equal
    return out
