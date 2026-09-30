"""Top additive terms of a called gadget's span in an R2 (`qec_sys`) listing.

R2 binds span texts through single-trip loops `for E <= rv_textN < E + 1 every 0 ns:`; those
are read as rv_textN := E, evaluated on demand.

usage: python r2_span_terms.py LISTING INPUTS GADGET
"""
import pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from sysprog_span import ev, expand_terms, parse, read_inputs, read_listing, show, split_args, terms_of

listing, inputs, target = sys.argv[1], sys.argv[2], sys.argv[3]
env, tables = read_inputs(inputs)
gadgets, prog = read_listing(listing, tables, every_line=True)
binds = {}
for l in prog:
    m = re.match(r'\s*for (.*) <= (rv_text\d+) < (.*) every 0 ns:\s*$', l)
    if m:
        binds[m.group(2)] = m.group(1)

def val(name):
    if name in env: return env[name]
    e = parse(binds[name])
    while True:
        try: v = ev(e, env, tables); break
        except KeyError as k: env[k.args[0]] = val(k.args[0])
    env[name] = v
    return v

for l in prog:
    cm = re.search(r'call (\w+)\((.*)\)\s*$', l)
    if cm and cm.group(1) == target:
        formals, sp = gadgets[target]
        args = []
        for a in split_args(cm.group(2)):
            e = parse(a)
            while True:
                try: args.append(ev(e, env, tables)); break
                except KeyError as k: env[k.args[0]] = val(k.args[0])
        loc = dict(zip(formals, args))
        spe = parse(sp)
        if spe[0] == 'var' and spe[1] in loc:
            # the declared span is a caller text: split its binding expression
            name = [a for a, f in zip(split_args(cm.group(2)), formals) if f == spe[1]][0]
            spe = parse(binds[name.strip()]) if name.strip() in binds else parse(name)
            loc = env
        def eva(e):
            while True:
                try: return ev(e, loc, tables)
                except KeyError as k: loc[k.args[0]] = val(k.args[0])
        ts = [x for t in terms_of(spe) for x in expand_terms(t)]
        vals = sorted(((eva(t), show(t)) for t in ts), reverse=True)
        tot = sum(v for v, _ in vals)
        print(f'{target}: {len(ts)} terms, total {tot:.4e} ns = {tot/8.64e13:.2f} d')
        for v, s_ in vals[:14]: print(f'  {v/tot*100:6.2f}%  {v:.3e}  {s_[:200]}')
        break
