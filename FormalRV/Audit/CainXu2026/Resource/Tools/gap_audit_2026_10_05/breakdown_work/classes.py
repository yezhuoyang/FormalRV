import lib,sys,pickle,collections
from descend import S,gad,tables,ev
envs=pickle.load(open('envs.pkl','rb'))
def classes(g,env):
    e=S.parse(gad[g][1]); tot=S.ev(e,env,tables)
    c=collections.Counter(); ex={}
    for t in S.expand_terms(e):
        v=S.ev(t,env,tables)
        # leading coefficient
        x=t; coef=1
        while x[0]=='*' and x[1][0]=='lit': coef*=x[1][1]; x=x[2]
        if x[0]=='lit': coef=x[1]; mono=1
        else: mono=v//coef if coef else 0
        c[coef]+=mono; ex[coef]=S.show(t)[:120]
    print(f'== {g}: {tot:,} ns = {tot/1e9:,.3f} s')
    for coef,mono in sorted(c.items(), key=lambda kv:-kv[0]*kv[1]):
        print(f'   coef {coef/1e9:12.6f} s  x {mono:>14,}  = {coef*mono/1e9:14,.1f} s ({100*coef*mono/tot:5.2f}%)   e.g. {ex[coef]}')
for g in sys.argv[1:]: classes(g,envs[g])
