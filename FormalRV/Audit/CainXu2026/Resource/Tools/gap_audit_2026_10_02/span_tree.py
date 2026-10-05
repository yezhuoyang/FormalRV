"""Evaluate declared gadget spans down a call chain at a parameter point (loop variables of the
caller set to 0 unless given).  usage: span_tree.py LISTING INPUTS"""
import re, sys
sys.path.insert(0, r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\GidneyEkera2021\Resource\Tools')
import sysprog_span as S
listing, inputs = sys.argv[1], sys.argv[2]
env0, tables = S.read_inputs(inputs)
gad, prog = S.read_listing(listing, tables)
bodies, cur = {}, None
for line in open(listing, encoding='utf-8'):
    if line.startswith('gadget '):
        cur = line[7:line.index('[')]; bodies[cur] = []
    elif line.startswith('program['): cur = None
    elif cur and line.startswith('  '): bodies[cur].append(line.rstrip('\n'))
def span(g, env): return S.ev(S.parse(gad[g][1]), env, tables)
def env_of_call(g, argstr, penv):
    args = [S.ev(S.parse(a), penv, tables) for a in S.split_args(argstr)]
    return dict(zip(gad[g][0], args))
def calls(g):
    out = []
    for l in bodies.get(g, []):
        m = re.search(r'call (\w+)\((.*)\)\s*$', l)
        if m and m.group(1) in gad: out.append((m.group(1), m.group(2), l))
    return out
def loopvars(g):
    return set(re.findall(r'for (?:\S+ <= )?(\w+) <', '\n'.join(bodies.get(g, []))))
def show(g, env, depth, maxd, seen):
    sp = span(g, env)
    print('  '*depth + f'{g}: {sp:,} ns = {sp/1e9:,.3f} s = {sp/8.64e13:,.4f} d')
    if depth >= maxd: return
    penv = dict(env)
    for v in loopvars(g): penv.setdefault(v, 0)
    done = set()
    for c, a, l in calls(g):
        if c in done or c.startswith(('surfaceRound','logical','encode','synth')): continue
        done.add(c)
        try: show(c, env_of_call(c, a, penv), depth+1, maxd, seen)
        except Exception as e: print('  '*(depth+1) + f'{c}: (could not evaluate: {type(e).__name__} {str(e)[:80]})')
for l in prog:
    m = re.search(r'call (\w+)\((.*)\)\s*$', l)
    if m and m.group(1) in ('cxModExp', 'cosetPrepFromZero', 'cxIQFT'):
        show(m.group(1), env_of_call(m.group(1), m.group(2), env0), 0, 5 if m.group(1)=='cxModExp' else 2, set())
