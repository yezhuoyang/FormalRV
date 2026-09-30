"""Top additive terms of a called gadget's declared span at its program-level call.

usage: python sysprog_span_terms.py LISTING INPUTS GADGET
"""
import pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from sysprog_span import ev, expand_terms, parse, read_inputs, read_listing, show, split_args, terms_of

listing, inputs, target = sys.argv[1], sys.argv[2], sys.argv[3]
env, tables = read_inputs(inputs)
gadgets, prog = read_listing(listing, tables)
for line in prog:
    cm = re.search(r'call (\w+)\((.*)\)\s*$', line)
    if cm and cm.group(1) == target:
        formals, sp = gadgets[target]
        args = [ev(parse(a), env, tables) for a in split_args(cm.group(2))]
        loc = dict(zip(formals, args))
        ts = [x for t in terms_of(parse(sp)) for x in expand_terms(t)]
        vals = sorted(((ev(t, loc, tables), show(t)) for t in ts), reverse=True)
        tot = sum(v for v, _ in vals)
        print(f'{target}: {len(ts)} terms, total {tot:.3e} ns')
        for v, s in vals[:12]: print(f'  {v/tot*100:6.2f}%  {v:.3e}  {s[:230]}')
        print('args:', {k: v for k, v in loc.items() if not k.startswith('rv_')})
        break
