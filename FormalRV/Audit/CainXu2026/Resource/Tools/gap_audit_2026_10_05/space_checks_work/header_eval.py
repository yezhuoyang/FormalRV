"""Evaluate the gadget headers [data:, ancilla:, c:, syndrome:] of the CainXu2026 listing at the paper point
down the call chain (loop variables of callers at 0), minus the frame base the caller passes (rv_anc, rv_ic,
rv_qrec, rv_is, rv_qsyn set to 0).  The `ancilla:` total is the width of the unit's SSA ancilla address frame
(C5 checks allocations lie inside it), not a count of simultaneously live ancillas."""
import re, sys
sys.path.insert(0, r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\GidneyEkera2021\Resource\Tools')
import sysprog_span as S
HERE = r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\report2\space_checks_work'
env0, tables = S.read_inputs(r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\CainXu2026\Resource\System\Full\CainXu2026.paper_point.inputs')
for line in open(HERE + r'\tables.txt', encoding='utf-8'):
    m = re.match(r'table (\w+) = \[(.*)\]', line.strip())
    if m: tables[m.group(1)] = [int(x) for x in m.group(2).split(',') if x.strip()]
hdr, bodies, cur = {}, {}, None
def bracket(line):
    i = line.index('['); d = 0
    for j in range(i, len(line)):
        if line[j] == '[': d += 1
        elif line[j] == ']':
            d -= 1
            if d == 0: return line[i+1:j], line[j+1:]
for path in ('authored_tail.sysprog', 'synth_units.sysprog'):
    for line in open(HERE + '\\' + path, encoding='utf-8'):
        if line.startswith('gadget ') or line.startswith('program['):
            name = line[7:line.index('[')] if line.startswith('gadget') else 'program'
            inner, rest = bracket(line)
            fields = {}
            for part in S.split_args(inner):
                k, v = part.split(':', 1); fields[k.strip()] = v.strip()
            m = re.match(r'\(([^)]*)\)', rest)
            formals = [f.strip() for f in m.group(1).split(',')] if m and name != 'program' else []
            hdr[name] = (formals, fields); bodies[name] = []; cur = name
        elif cur: bodies[cur].append(line.rstrip('\n'))
ZERO = {k: 0 for k in ('rv_anc', 'rv_ic', 'rv_qrec', 'rv_is', 'rv_qsyn')}
def evals(name, env):
    e = dict(env); e.update(ZERO)
    out = {}
    for k, v in hdr[name][1].items():
        try: out[k] = S.ev(S.parse(v), e, tables)
        except Exception as ex: out[k] = f'?{type(ex).__name__}:{ex}'
    return out
def callenv(g, argstr, penv):
    args = [S.ev(S.parse(a), penv, tables) for a in S.split_args(argstr)]
    e = dict(env0); e.update(zip(hdr[g][0], args)); return e
def show(name, env, depth, maxd):
    r = evals(name, env)
    def f(x): return f'{x:,}' if isinstance(x, int) else x
    print('  ' * depth + f"{name}: data {f(r.get('data'))}, ancilla frame {f(r.get('ancilla'))}, c {f(r.get('c'))}, syndrome {f(r.get('syndrome'))}")
    if depth >= maxd: return
    penv = dict(env)
    for v in re.findall(r'for (?:\S+ <= )?(\w+) <', '\n'.join(bodies[name])): penv.setdefault(v, 0)
    penv.update(ZERO)
    seen = set()
    for l in bodies[name]:
        m = re.search(r'call (\w+)\((.*)\)\s*$', l)
        if m and m.group(1) in hdr and m.group(1) not in seen and not m.group(1).startswith(('surfaceRound', 'logical', 'encode')):
            seen.add(m.group(1))
            try: show(m.group(1), callenv(m.group(1), m.group(2), penv), depth + 1, maxd)
            except Exception as ex: print('  ' * (depth + 1) + f'{m.group(1)}: ? {type(ex).__name__} {str(ex)[:80]}')
show('program', dict(env0), 0, int(sys.argv[1]) if len(sys.argv) > 1 else 6)
