"""Per-trip routing profile of one gadget's outer pipelined loop, from a .sysprog listing.

usage: python route_profile.py LISTING GADGET ROUTE_LATENCY_NS OUT.json

Walks the gadget body under its first `for ... every P ns:` loop (one trip, i = 0), expands the nested
`for 0 <= v < N every Q ns:` loops, and records every `route` statement as (start ns, qubits). Each route
occupies route_latency ns. Writes the events, the per-microsecond route qubit-ns of one trip, the peak
rate one trip demands, and the summed rate of the overlapping trips at the listing's pitch, compared with
the compiler's charge (depth x one trip's peak).
"""
import json, re, sys
from collections import defaultdict

LOOP = re.compile(r'^(\s*)for 0 <= (\w+) < (\d+) every (.+?) ns:\s*$')
STMT = re.compile(r'^(\s*)@(\d+) ns\s+route\s+(.*)$')
RANGE = re.compile(r'\w+\[([^\]]+)\]')


def width(operands):
    q = 0
    for body in RANGE.findall(operands):
        if ':' in body:
            a, b = body.split(':')
            env = defaultdict(int)
            q += eval(b, {}, env) - eval(a, {}, env) + 1   # widths are constant: every symbol at 0
        else:
            q += 1
    return q


def main(listing, gadget, lat, out):
    lines, on = [], False
    for ln in open(listing, encoding='utf-8'):
        if ln.startswith(f'gadget {gadget}['):
            on = True; continue
        if on and ln.startswith('gadget '):
            break
        if on:
            lines.append(ln.rstrip('\n'))
    OUTER = re.compile(r'^\s*for 0 <= \w+ < \w+ every (.+?) ns:\s*$')
    first = next(k for k, ln in enumerate(lines) if OUTER.match(ln))
    pitch_expr = OUTER.match(lines[first]).group(1)
    lines = lines[first:]
    nums = [int(x) for x in re.findall(r'\d+', pitch_expr)]
    pitch, depth = nums[0], nums[1]             # `P*(n - (n - D + D-1))`: P per trip, D overlapping trips
    events, stack = [], []                      # stack of (indent, var, count, step)
    for ln in lines[1:]:
        ind = len(ln) - len(ln.lstrip())
        while stack and ind <= stack[-1][0]:
            stack.pop()
        lm = LOOP.match(ln)
        if lm:
            stack.append((len(lm.group(1)), lm.group(2), int(lm.group(3)), int(lm.group(4))))
            continue
        sm = STMT.match(ln)
        if not sm:
            continue
        t0, q = int(sm.group(2)), width(sm.group(3))
        starts = [t0]
        for _, _, cnt, step in stack:
            starts = [s + k * step for s in starts for k in range(cnt)]
        events += [(s, q) for s in starts]
    events.sort()
    per_us = defaultdict(int)                   # qubit-ns per microsecond bucket of one trip
    for s, q in events:
        for t in range(s, s + lat):
            per_us[t // 1000] += q
    trip_end = max(s for s, _ in events) + lat
    peak_one = max(q for _, q in events) * 1000 // lat          # qubits/us while one route is in flight
    # exact summed instantaneous rate over the overlapping trips at the listing's pitch (ns grid)
    edges = []                                  # sweep line over [start, start + lat) of every route of every trip
    for k in range(depth + int(trip_end // pitch) + 1):
        for s, q in events:
            edges += [(s + k * pitch, q), (s + k * pitch + lat, -q)]
    edges.sort(key=lambda e: (e[0], e[1]))      # a route ending at t frees its qubits before one starting at t
    cur, best = 0, 0
    for _, dq in edges:
        cur += dq; best = max(best, cur)
    rate = {0: best * 1000 // lat}
    res = {
        'listing': listing, 'gadget': gadget, 'route_latency_ns': lat, 'pitch_ns': pitch, 'depth': depth,
        'routes_per_trip': len(events), 'qubits_per_route': sorted({q for _, q in events}),
        'trip_route_window_ns': [events[0][0], trip_end],
        'busy_ns_per_trip': len(events) * lat,
        'peak_rate_one_trip_qubits_per_us': peak_one,
        'compiler_charge_depth_x_peak': depth * peak_one,
        'actual_peak_summed_rate_qubits_per_us': max(rate.values()),
        'events': events,
        'per_us_qubit_ns_one_trip': {str(k): v for k, v in sorted(per_us.items())},
    }
    json.dump(res, open(out, 'w'), indent=1)
    print({k: v for k, v in res.items() if k not in ('events', 'per_us_qubit_ns_one_trip')})


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4])
