import lib,re,sys
S=lib.S
sys.stdout.reconfigure(encoding='utf-8')
env0,tables,gad,prog,bodies,hdr=lib.load()
def ev(s,env): return S.ev(S.parse(s),env,tables)
def callenv(g,argstr,penv):
    args=[S.ev(S.parse(a),penv,tables) for a in S.split_args(argstr)]
    return dict(zip(gad[g][0],args))
top={}
for i,l in prog:
    if not l.startswith("  @"): continue
    m=re.search(r'call (\w+)\((.*)\)\s*$',l)
    if m: top.setdefault(m.group(1),callenv(m.group(1),m.group(2),env0))
import json
def decompose(g,env,n=40):
    e=S.parse(gad[g][1]); tot=S.ev(e,env,tables)
    ts=S.expand_terms(e)
    vals=[(S.ev(t,env,tables),S.show(t)) for t in ts]
    vals.sort(reverse=True)
    print(f'== {g}: total {tot:,} ns = {tot/8.64e13:,.4f} d; {len(ts)} terms; check sum {sum(v for v,_ in vals)==tot}')
    for v,s in vals[:n]:
        if v==0: continue
        print(f'  {v/8.64e13:14,.4f} d  {100*v/tot:6.2f}%  {s[:230]}')
if __name__=='__main__':
    for g in sys.argv[1:]:
        print({k:v for k,v in top[g].items() if not k.startswith('rv_')})
        decompose(g,top[g])
