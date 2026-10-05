"""Live-ancilla profile of authored units of the CainXu2026 listing (MODEL on COMPILED text).

Reads only the authored part of the listing (authored_tail.sysprog + synth_units.sysprog, cut from
the 362.7 MB listing by line range).  Expands a unit at a parameter point: loops with `every P`
(trip v starts at v*P after the scope origin), `step` trip clocks (trip v starts after the sum of the
previous steps), `case` arms, calls of authored units (recursively, at the call's time), and the round
helpers surfaceRound / surfaceRoundLogicalAncilla as +3822 ancillas for 951000 ns (their bodies:
3822 request_ancilla at 0, 3822 release_ancilla at 951000; listing lines 2033334-2136533).
request_ancilla count=K: +K; release_ancilla count=K: -K; request_magic ... with ancilla[a:b]: +(b-a+1)
(the workspace, released by an explicit release_ancilla).  Prints the peak live ancillas and when.
usage: python live_sim.py UNIT name=value ...   (other variables from the paper-point inputs)
"""
import re, sys
sys.path.insert(0, r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\GidneyEkera2021\Resource\Tools')
import sysprog_span as S
sys.setrecursionlimit(100000)
HERE = r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\report2\space_checks_work'
INPUTS = r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\CainXu2026\Resource\System\Full\CainXu2026.paper_point.inputs'
env0, tables = S.read_inputs(INPUTS)
# listing tables (synth*) from the listing preamble, copied by grep into tables.txt
for line in open(HERE + r'\tables.txt', encoding='utf-8'):
    m = re.match(r'table (\w+) = \[(.*)\]', line.strip())
    if m: tables[m.group(1)] = [int(x) for x in m.group(2).split(',') if x.strip()]

class Const:
    def __init__(self, v): self.v = v
    def __getitem__(self, i): return self.v
    def __len__(self): return 10**9
import os
tables.setdefault('T', Const(2**int(os.environ.get('TBITS','2048')) - 1))
tables.setdefault('Tbar', Const(4294967295))
units = {}
def load(path):
    cur = None
    for line in open(path, encoding='utf-8'):
        if line.startswith('gadget '):
            name = line[7:line.index('[')]
            m = re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$', line)
            units[name] = {'formals': [f.strip() for f in m.group(1).split(',')], 'span': m.group(2), 'lines': []}
            cur = name
        elif line.startswith('program['):
            units['program'] = {'formals': [], 'span': None, 'lines': []}; cur = 'program'
        elif cur and line.strip():
            units[cur]['lines'].append(line.rstrip('\n'))
load(HERE + r'\authored_tail.sysprog'); load(HERE + r'\synth_units.sysprog')

def tree(lines):
    """nested list of (text, children) by indentation"""
    root = []; stack = [(-1, root)]
    for l in lines:
        ind = len(l) - len(l.lstrip()); node = (l.strip(), [])
        while stack[-1][0] >= ind: stack.pop()
        stack[-1][1].append(node); stack.append((ind, node[1]))
    return root
for u in units.values(): u['tree'] = tree(u['lines'])

def ev(s, env): return S.ev(S.parse(s), env, tables)
HELP = {'surfaceRound': (3822, 951000), 'surfaceRoundLogicalAncilla': (3822, 951000)}
events = []
LIMIT = 30_000_000
def run(nodes, env, t0):
    for text, kids in nodes:
        if text.startswith('@'):
            m = re.match(r'@(.*?) ns\s+(.*)$', text); t = t0 + ev(m.group(1), env); rest = m.group(2)
            if 'request_ancilla' in rest:
                events.append((t, int(re.search(r'count=(\d+)', rest).group(1))))
            elif 'release_ancilla' in rest:
                events.append((t, -int(re.search(r'count=(\d+)', rest).group(1))))
            elif 'request_magic' in rest:
                w = re.search(r'with ancilla\[(.*):(.*)\]\s*$', rest)
                if w: events.append((t, ev(w.group(2), env) - ev(w.group(1), env) + 1))
            else:
                c = re.match(r'call (\w+)\((.*)\)\s*$', rest)
                if c:
                    g = c.group(1)
                    if g in HELP:
                        k, d = HELP[g]; events.append((t, k)); events.append((t + d, -k))
                    elif g in units:
                        args = [ev(a, env) for a in S.split_args(c.group(2))]
                        e2 = dict(env0); e2.update(zip(units[g]['formals'], args))
                        for kk, vv in env.items():
                            if kk.startswith('rv_span'): pass
                        run(units[g]['tree'], e2, t)
            if len(events) > LIMIT: raise RuntimeError('too many events')
        elif text.startswith('for '):
            m = re.match(r'for (.*?) <= (\w+) < (.*?) (every|step) (.*?)( ns)?:$', text)
            lo, v, hi, kind, per = ev(m.group(1), env), m.group(2), ev(m.group(3), env), m.group(4), m.group(5)
            if kind == 'every' and kids and all(k[0].startswith('@') and ('H ' in k[0] or 'CZ' in k[0] or 'CX' in k[0] or 'route' in k[0] or 'measure' in k[0] or 'X ' in k[0]) for k in kids) and per.strip() == '0':
                continue  # a parallel gate sweep: no allocation
            tt = t0
            for x in range(lo, hi):
                e2 = dict(env); e2[v] = x
                if kind == 'every': run(kids, e2, t0 + (x - lo) * ev(per, env))
                else:
                    run(kids, e2, tt); tt += ev(per, e2)
        elif text.startswith('case '):
            val = ev(text[5:-1], env)
            for arm, akids in kids:
                if arm[:-1].isdigit() and int(arm[:-1]) == val: run(akids, env, t0)
        # other lines (frames, conditionals on records) carry no allocation in these units

def profile(unit, overrides):
    events.clear()
    env = dict(env0); env.update(overrides)
    for f in units[unit]['formals']: env.setdefault(f, 0)
    run(units[unit]['tree'], env, 0)
    events.sort(key=lambda e: (e[0], e[1]))
    live = peak = 0; tpk = 0; net = 0
    for t, d in events:
        live += d
        if live > peak: peak, tpk = live, t
    return peak, tpk, live, len(events)

if __name__ == '__main__':
    unit = sys.argv[1]
    ov = {a.split('=')[0]: int(a.split('=')[1]) for a in sys.argv[2:]}
    pk, t, end, n = profile(unit, ov)
    print(f'{unit} {ov}: peak live ancillas {pk:,} at t={t:,} ns; live at end {end:,}; {n:,} events')
